import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockBitsExpansion
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceSecant
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockBits

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Finish.lean -/
section

/- # Upgrading seeds in an extended tensor context

Use `Can` to run all the jobs. Nominal pricing ensures an error small enough to maintain
the birth and standalone saturation estimates. With the packet corrections this gives
a full digit jointly satisfying the tag, peel, width and pricing properties.

Here we abstract over the job theorem (one job!) and bit theorem; only their
interfaces matter. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {F : Profile} {C n : ℕ}

/- Full digit exists (in a single instance). -/
def HasDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    FullDigit Q H J C d F V lows o z

variable {s : Scale Q.q sa}

namespace Batch

variable (b : Batch Q s C n)

/- Construct the corrections in all lanes. -/
lemma can (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) :
    Can b.start (n * (1 / d.R)) fun T f (x : T.E → b.bank.W → Fin n → 𝓞 K) =>
      ∀ a j, Correct Q d b.sz.B T.view (b.lows f)
        (b.bank.w a j ∘ b.back f) (fun e => x e a j) := by
  have lane (a : b.bank.W) (j : Fin n) :
      Can b.start (∑ _k : b.bits.Bit, b.p.tol) fun T f =>
        Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) := by
    have hη : 0 ≤ b.η := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
    have hbits := Can.pi fun k => jobs _ b.η hη b.bits.eta_le b.start
      (b.job a j k) (b.held a j k) (b.small a j k)
    exact hbits.map (fun _ => b.combine d) (fun _ => b.correct d hd a j)
  refine (Can.pi fun a => Can.pi (lane a)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact b.sz.total_error _ _ d n _ _ b.valid.card_W b.bits.card_le

lemma budget (C : ℕ) (d : Digit s) (n : ℕ) :
    n * (1 / d.R) + n * (C / d.R) ≤ n * (D C / d.R) := by
  rw [← mul_add, ← add_div]
  have := d.R_pos
  gcongr
  exact_mod_cast show 1 + C ≤ D C by unfold D; omega

/- The extra destinations for reading the lows, as a view. -/
noncomputable def reads : View Plane b.start.E :=
  View.join (fun i => View.copy (b.bits.low i).dest (b.bits.low i).res)

lemma birth
    (d : Digit s)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    H.center T.view + charge (b.lows f) ≤
      J.center (T.view.withLows (b.lows f)) + n * (D C / d.R) := by
  have start : H.center b.start.view + charge (b.lows f) ≤
      J.center (b.start.view.withLows b.bits.low) + n * (C / d.R) := by
    change H.center (b.base.view.prod b.bits.fresh) + charge b.bits.low ≤ _
    rw [b.bits.withLows_eq, H.center_prod, J.center_prod, b.bits.price H J]
    linarith only [birth₀]
  obtain ⟨c, hc⟩ := hf.nominal
  have more :
      c ≤ J.center (T.view.withLows (b.lows f)) -
        J.center (b.start.view.withLows b.bits.low) :=
    (hc.interval_more b.reads J).1
  linarith only [start, more, (hc.interval H).2, budget C d n]

/- The finite upgrade from a batch, given the job theorem. -/
lemma finish [FiniteRead] (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log d.R) ^ C))
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    (sat₀ : Saturation Q J C d F b.base.view b.o) :
    HasDigit Q H J (D C) d F n := by
  obtain ⟨T, f, hf, x, hx⟩ := b.can jobs d hd
  refine ⟨T.E, inferInstance, inferInstance, _, inferInstance, T.view, b.lows f,
    fun i => b.o i ∘ b.back f, ?_⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  refine merge b.sz d hd hF (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    (hx T (.id T))
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (b.birth d birth₀ hf) ?_
  -- Standalone saturation: pass to product and then pull across the job constructions.
  -- The estimate via birth error still works in presence of the low residue copies.
  have sat : Saturation Q J C d F (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst) := by
    rw [b.bits.withLows_eq]
    exact le_trans sat₀ (J.readCost_prod_fst b.base.view b.bits.freshPlus _ _).ge
  have := Saturation.pull (f := f.more b.reads) (hf.more b.reads) sat (budget C d n)
  exact this

end Batch

lemma HasDigit.mono {C' : ℕ} {d : Digit s}
    (h : HasDigit Q H J C d F n) (le : C ≤ C') : HasDigit Q H J C' d F n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact ⟨_, inferInstance, inferInstance, _, inferInstance, _, _, _, _, hd.mono le⟩

/- Except for up to two indices per momentum, there's a high wall. This is how
we feed the bounded-overlap condition to the bit decomposition theorem. -/
lemma walls {E : Type} {bank : SeedBank K n E} {V : View Plane E} {o : Sig n E (𝓞 K)}
    {q m : ℕ} {Z : ℝ}
    (h : bank.ValidAt q m C Z V o) (P : Plane) :
    ∃ t : Finset bank.X, t.card ≤ 2 ∧ ∀ a ∉ t, Z * ‖P‖ ≤ (bank.Ux a).support P := by
  classical
  refine ⟨Finset.univ.filter (fun a => (bank.Ix a).interior P), ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h.overlap P
  · exact fun a ha => h.x_wall a P (by simpa using ha)

/- From high seeds to full digits. -/
theorem digit [FiniteRead] (bits : BitsThm) (jobs : JobThm)
    (hq : 1000000 ≤ Q.q)
    (lo : CanLowDigit Q sa H J) (seeds : CanSeed Q sa H J) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨B₁, bit⟩ := bits K Q
  obtain ⟨B₂, job⟩ := jobs K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, eventually_size Q hq sa C (max B₁ B₂)]
    with s lows highs sz0
  obtain ⟨sz, large⟩ := sz0
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  -- Choose clock parameters, instantiate the bit theorem.
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact b.finish (job p lb₂) d hd hF seed.height seed.birth seed.standalone

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Result.lean (part 1) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/- ### Angular budget -/

set_option maxRecDepth 10000 in
lemma lowOK {X Bit K E : Type} [Fintype X] [Fintype Bit] [Field K] [NumberField K]
    {Q : DigitPrime K} {V : View Plane E} {p : Params} {C u n : ℕ}
    (hu : p.B ^ 500 ≤ u) (hu' : u ≤ p.m)
    (hM : p.M ≤ (p.m : ℝ) ^ C)
    (hX : Fintype.card X ≤ p.m ^ C) (hBit : Fintype.card Bit ≤ p.B ^ 3)
    {U : X → Cell}
    (hwall : ∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
      ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P)
    (L : Idx X n Bit p → Low Q E)
    (hh : ∀ k, (L k).h ≤ (p.B : ℝ) ^ 403)
    (hv : ∀ k, (L k).v = p.V)
    (hc : ∀ k, (L k).cell = U k.1)
    (hs : ∀ k, (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u)
    (hS : ∀ k, (L k).S.card = 1)
    (hholds : ∀ k, V.center.HoldsOn (L k).cell (L k).x) :
    LowOK V n L (p.m * (u : ℝ) ^ 10) ((p.m : ℝ) ^ (100 * (C + 1))) where
  holds := hholds
  budget := by
    have hz : 2 * p.V ≤ p.Z := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 : ℝ);
                              let aux1_1 : ℝ := @Rules.L true aux1_0;
                              let aux1_2 : ℝ := (2 * ((↑p.m : ℝ) * p.M) ^ 40 : ℝ);
                              let aux1_3 : ℝ := @Rules.L true aux1_2;
                              let aux1_4 := @Asym.realNLe aux1_2 aux1_0 premise1;
                              let aux1_5 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
                              let aux1_6 := (@Rules.npowLit true aux1_5 60 rfl).2;
                              let aux1_7 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 : ℝ);
                              let aux1_8 := ((@Rules.npowLit true aux1_5 40 rfl).2).2;
                              let aux1_9 := ((((@Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M).2).2).2).2;
                              let aux1_10 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
                              let aux1_11 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
                              let aux1_12 := @Rules.Scale.linear aux1_10 (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_11;
                              let aux1_13 := ((Params.lower p).2).2;
                              let aux1_14 := @Rules.Scale.left 2 aux1_7 false 2 1 (@Rules.Scale.nat 2);
                              let aux1_15 := show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_2 from @chainWS ((0 : ℝ)) aux1_0 aux1_2
                                  ((@Rules.powEvenRules aux1_5 60 (@Rules.powEven 30)).1) aux1_4),
                                  (show (aux1_2 : ℝ) = (2 * aux1_7) from @Rules.Scale.linear aux1_2 aux1_7 false 2 0 aux1_14)];
                              let aux1_16 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                              let aux1_17 : ℝ := @Rules.L true aux1_16;
                              let aux1_18 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                              let aux1_19 : ℝ := @Rules.L true aux1_18;
                              let aux1_20 := @Rules.nat_pow p.B 500;
                              let aux1_21 : ℝ := @Rules.L true aux1_5;
                              let aux1_22 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                              let aux1_23 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
                              let aux1_24 : ℝ := @Rules.L true aux1_7;
                              let aux1_25 : ℝ := @Rules.Scale.K true 1000000 1;
                              let aux1_26 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_27 : ℝ := @Rules.L true aux1_26;
                              let aux1_28 := @Rules.Scale.nat 1000000;
                              let aux1_29 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_30 : ℝ := @Rules.Scale.K true 15625 1;
                              let aux1_31 : ℝ := @Rules.Scale.K true 125 1;
                              let aux1_32 : ℝ := @Rules.Scale.K true 1000 1;
                              let aux1_33 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_34 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                              let aux1_35 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux1_36 := show (((0 : ℝ)) : ℝ) < aux1_26 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_26 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_26 1 false 1000000 0 aux1_28)];
                              let aux1_37 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux1_38 := @chainSW ((0 : ℝ)) aux1_26 (((↑p.q : ℝ) : ℝ)) aux1_36 aux1_35;
                              let aux1_39 : ℝ := @Rules.L true aux1_10;
                              let aux1_40 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                              show False from by linarith only [(show (aux1_1 : ℝ) < aux1_3
                                  from @liftLt true aux1_0 aux1_2 aux1_4 (aux1_6.1 (@RealTerm.notLe aux1_5 ((0 : ℝ)) (@revEq
                                  (@RealTerm.le aux1_5 ((0 : ℝ))) aux1_7 ((0 : ℝ)) (aux1_8.2 (aux1_9.1 ((@Rules.nat_rules p.m).1)
                                  (@chainWW ((0 : ℝ)) aux1_10 p.M (show (((0 : ℝ)) : ℝ) ≤ aux1_10 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from (@Rules.nat_rules p.q).1),
                                  (show (aux1_10 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_12)]) aux1_13.2))) aux1_15)))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_19 : ℝ) = aux1_17 from @Rules.compareEq true aux1_18 aux1_16 aux1_20),
                                  (show (aux1_1 : ℝ) = (60 * aux1_21) from aux1_6.2.1),
                                  (show (aux1_17 : ℝ) = (500 * aux1_22) from aux1_23.2.1),
                                  (show (aux1_24 : ℝ) = (40 * aux1_21) from aux1_8.1),
                                  (show (aux1_27 : ℝ) = aux1_25 from @Rules.Scale.liftUnit true aux1_26 false 1000000 1 aux1_28),
                                  (show (aux1_25 : ℝ) = ((6 * aux1_29) + aux1_30)
                                  from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                                  (show (aux1_32 : ℝ) = ((3 * aux1_29) + aux1_31)
                                  from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
                                  (show (aux1_29 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_30 : ℝ) = (6 * aux1_33) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                                  (show (aux1_31 : ℝ) = (3 * aux1_33) from @Rules.Scale.Kpower true 125 3 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_33) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_27 : ℝ) ≤ aux1_34 from @liftLe true aux1_26 (((↑p.q : ℝ) : ℝ)) aux1_35 aux1_36),
                                  (show (aux1_34 : ℝ) ≤ aux1_22 from @liftLe true (((↑p.q : ℝ) : ℝ))
                                  (((↑p.B : ℝ) : ℝ)) aux1_37 aux1_38), (show (aux1_39 : ℝ) ≤
                                  (@Rules.L true p.M) from @liftLe true aux1_10 p.M aux1_13.2
                                  (show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_38),
                                  (show (aux1_10 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_12)])),
                                  (show (aux1_39 : ℝ) = (aux1_34 + aux1_32) from
                                  (@Rules.Scale.lift true aux1_10 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_11 rfl).1 aux1_38),
                                  (show (aux1_3 : ℝ) = (aux1_24 + aux1_29) from
                                  (@Rules.Scale.lift true aux1_2 aux1_7 false 2 1 aux1_14 rfl).1 aux1_15),
                                  (show (aux1_21 : ℝ) = (aux1_40 + (@Rules.L true p.M)) from aux1_9.2.2.2.2.2.2.1
                                  (@RealTerm.notLe aux1_5 ((0 : ℝ)) (@revEq
                                  (@RealTerm.le aux1_5 ((0 : ℝ))) aux1_7 ((0 : ℝ)) (aux1_8.2 (aux1_9.1 ((@Rules.nat_rules p.m).1)
                                  (@chainWW ((0 : ℝ)) aux1_10 p.M (show (((0 : ℝ)) : ℝ) ≤ aux1_10 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from (@Rules.nat_rules p.q).1),
                                  (show (aux1_10 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_12)]) aux1_13.2))) aux1_15))),
                                  (show (aux1_19 : ℝ) ≤ aux1_40 from @liftLe true aux1_18 (((↑p.m : ℝ) : ℝ))
                                  (@Asym.natLe (p.B ^ 500) p.m aux1_13.1) (@chainSW ((0 : ℝ)) aux1_16 aux1_18 (aux1_23.1
                                  (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_38 aux1_37))
                                  (@RealTerm.eqGe aux1_18 aux1_16 aux1_20)))]))
    -- Group the costs by (lane, bit, chunk). For fixed such indices, each
    -- direction contributes for at most two entries by overlap. Summing
    -- these bounds loses only a further ≤ n * B^4 factor.
    have bound (j) : ∑ a, (L (a, j)).budget ≤ (2 : ℕ) * ((p.m * (u : ℝ) ^ 2) * 2) := by
      refine Low.sum_budget_le _ ?_ (by positivity) (fun a => ?_)
      · intro P
        obtain ⟨t, ht, hw⟩ := hwall P
        refine ⟨t, ht, fun a ha => ?_⟩
        rw [hv, hc]
        exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (hw a ha)
      · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
            let aux1_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
            let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
            let aux1_3 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
            let aux1_4 : ℝ := @Rules.L true aux1_3;
            let aux1_5 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
            let aux1_6 : ℝ := @Rules.L true aux1_5;
            let aux1_7 := @Rules.nat_pow p.B 500;
            let aux1_8 := @Rules.compareEq true aux1_5 aux1_3 aux1_7;
            let aux1_9 : ℝ := ((↑p.B : ℝ) ^ 403 : ℝ);
            let aux1_10 : ℝ := @Rules.L true aux1_9;
            let aux1_11 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
            let aux1_12 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
            let aux1_13 : ℝ := @Rules.L true (((↑u : ℝ) : ℝ));
            let aux1_14 : ℝ := @Rules.L true (((↑u : ℝ) ^ 2 : ℝ));
            let aux1_15 := (@Rules.npowLit true (((↑u : ℝ) : ℝ)) 2 rfl).2;
            let aux1_16 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
            let aux1_17 : ℝ := @Rules.L true aux1_16;
            let aux1_18 := @Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 3 rfl;
            let aux1_19 : ℝ := @Rules.Scale.K true 1000000 1;
            let aux1_20 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
            let aux1_21 : ℝ := @Rules.L true aux1_20;
            let aux1_22 := @Rules.Scale.nat 1000000;
            let aux1_23 := @Rules.Scale.liftUnit true aux1_20 false 1000000 1 aux1_22;
            let aux1_24 : ℝ := @Rules.Scale.K true 2 1;
            let aux1_25 : ℝ := @Rules.Scale.K true 15625 1;
            let aux1_26 := @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl;
            let aux1_27 := @Rules.Scale.K2 true;
            let aux1_28 := @Rules.Scale.Kpower true 15625 6 5 rfl;
            let aux1_29 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
            let aux1_30 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
            let aux1_31 := show (((0 : ℝ)) : ℝ) < aux1_20 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show (aux1_20 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_20 1 false 1000000 0 aux1_22)];
            let aux1_32 := @liftLe true aux1_20 (((↑p.q : ℝ) : ℝ)) aux1_30 aux1_31;
            let aux1_33 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
            let aux1_34 := @chainSW ((0 : ℝ)) aux1_20 (((↑p.q : ℝ) : ℝ)) aux1_31 aux1_30;
            let aux1_35 := @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_33 aux1_34;
            let aux1_36 : ℝ := @Rules.L true ((L (a, j)).s⁻¹);
            let aux1_37 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 3 * (↑u : ℝ) : ℝ);
            let aux1_38 : ℝ := @Rules.L true aux1_37;
            let aux1_39 := ((@Rules.inv_rules true ((L (a, j)).s)).2).1 ((L (a, j)).s_pos);
            let aux1_40 := @liftLe true ((L (a, j)).s⁻¹) aux1_37 (hs (a, j)) aux1_39;
            let aux1_41 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 3 : ℝ);
            let aux1_42 : ℝ := @Rules.L true aux1_41;
            let aux1_43 := (((((@Rules.mul_rules true aux1_41 (((↑u : ℝ) : ℝ))).2).2).2).2).2;
            let aux1_44 := @chainSW ((0 : ℝ)) ((L (a, j)).s⁻¹) aux1_37 aux1_39 (hs (a, j));
            let aux1_45 := aux1_43.2.2.2.2.2.1 aux1_44;
            let aux1_46 : ℝ := (1 + (L (a, j)).h) * (L (a, j)).s⁻¹;
            let aux1_47 : ℝ := @Rules.L true aux1_46;
            let aux1_48 : ℝ := @Rules.L true (1 + (L (a, j)).h);
            let aux1_49 := ((@Rules.mul_rules true (1 + (L (a, j)).h) ((L (a, j)).s⁻¹)).2).2;
            let aux1_50 : ℝ := ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 : ℝ);
            let aux1_51 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) (((↑u : ℝ) ^ 2 : ℝ));
            let aux1_52 := (@Rules.nat_rules p.m).1;
            let aux1_53 := @Asym.realNLe ((1 + (L (a, j)).h) / (L (a, j)).s) aux1_50 premise1;
            let aux1_54 := @chainWS ((0 : ℝ)) aux1_50 aux1_46 (aux1_51.2.2.2.2.1 aux1_52 ((@Rules.powEvenRules (((↑u : ℝ) : ℝ)) 2
                (@Rules.powEven 1)).1)) aux1_53;
            let aux1_55 := aux1_49.2.2.2.2.2.2.2.2.1 aux1_54;
            let aux1_56 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
            let aux1_57 := ((((@Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) aux1_16).2).2).2).2;
            let aux1_58 := aux1_57.2.2.2.2.2.2.1 (@RealTerm.notLe aux1_41 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_41 ((0 : ℝ))) aux1_37 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_41 ((0 : ℝ)))
                (@RealTerm.le ((0 : ℝ)) (((↑u : ℝ) : ℝ))) (@RealTerm.le aux1_37 ((0 : ℝ))) aux1_43.2.1
                ((@Rules.nat_rules u).1)) aux1_44));
            let aux1_59 := @chainSW ((0 : ℝ)) aux1_3 aux1_5 (aux1_12.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ))
                (((↑p.B : ℝ) : ℝ)) aux1_34 aux1_33)) (@RealTerm.eqGe aux1_5 aux1_3 aux1_7);
            let aux1_60 := @liftLe true aux1_5 (((↑u : ℝ) : ℝ)) (@Asym.natLe (p.B ^ 500) u hu) aux1_59;
            let aux1_61 : ℝ := @Rules.L true aux1_50;
            let aux1_62 := aux1_18.1 ((@Rules.nat_rules p.B).1);
            let aux1_63 := aux1_51.1 (@RealTerm.notLe (((↑p.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_41 ((0 : ℝ)) (@skipGuard
                (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux1_16)
                (@RealTerm.le aux1_41 ((0 : ℝ))) aux1_57.2.2.1 aux1_62) (@RealTerm.notLe aux1_41 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_41 ((0 : ℝ))) aux1_37 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_41 ((0 : ℝ)))
                (@RealTerm.le ((0 : ℝ)) (((↑u : ℝ) : ℝ))) (@RealTerm.le aux1_37 ((0 : ℝ))) aux1_43.2.1
                ((@Rules.nat_rules u).1)) aux1_44)))) (aux1_15.1 (@RealTerm.notLe (((↑u : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                (@RealTerm.le (((↑u : ℝ) : ℝ)) ((0 : ℝ))) aux1_37 ((0 : ℝ)) (aux1_43.1 (aux1_57.1 aux1_52 aux1_62)) aux1_44)));
            let aux1_64 := @liftLt true aux1_50 aux1_46 aux1_53 aux1_63;
            let aux1_65 := aux1_51.2.2.2.2.2.2.2.2.2.2.1 aux1_63;
            let aux1_66 : ℝ := @Rules.L true ((L (a, j)).h);
            let aux1_67 := @Rules.add_rule 1 ((L (a, j)).h);
            let aux1_68 : ℝ := (L (a, j)).s⁻¹ * (L (a, j)).h;
            let aux1_69 : ℝ := (L (a, j)).s⁻¹ * ((1 + (L (a, j)).h) * 1);
            let aux1_70 : ℝ := (1 + (L (a, j)).h) * 1;
            let aux1_71 := @Monomial.Proof.single ((L (a, j)).s⁻¹);
            let aux1_72 := @Monomial.Proof.single (1 + (L (a, j)).h);
            show False from by
                have normalize0 := (show (aux1_48 : ℝ) ≤ (aux1_66 + ((↑(1 : ℕ) : ℝ) *
                    (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (1 + (L (a, j)).h) ((L (a, j)).h)
                    (@RealTerm.notLe (1 + (L (a, j)).h) ((0 : ℝ)) (@revLe (@RealTerm.le (1 + (L (a, j)).h) ((0 : ℝ))) aux1_46
                    ((0 : ℝ)) (@skipGuard (@RealTerm.le (1 + (L (a, j)).h) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) ((L (a, j)).s⁻¹))
                    (@RealTerm.le aux1_46 ((0 : ℝ))) aux1_49.2.2.2.2.1 (@RealTerm.weaken ((0 : ℝ)) ((L
                    (a, j)).s⁻¹) aux1_39)) aux1_54)) (show ((1 + (L (a, j)).h) : ℝ) ≤ (2 * ((L (a, j)).h)) from by linarith only [
                    (show (aux1_36 : ℝ) ≤ aux1_38 from aux1_40), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                    (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2), (show (aux1_6 : ℝ) = aux1_4 from aux1_8),
                    (show (aux1_4 : ℝ) = (500 * aux1_11) from aux1_12.2.1), (show (aux1_14 : ℝ) = (2 * aux1_13) from aux1_15.2.1),
                    (show ((1 + (L (a, j)).h) : ℝ) = (1 + ((L (a, j)).h)) from aux1_67),
                    (show (aux1_17 : ℝ) = (3 * aux1_11) from aux1_18.2.2.1), (show (aux1_21 : ℝ) = aux1_19 from aux1_23),
                    (show (aux1_19 : ℝ) = ((6 * aux1_24) + aux1_25) from aux1_26),
                    (show (aux1_24 : ℝ) = (@Rules.L true 2) from aux1_27), (show (aux1_25 : ℝ) = (6 * aux1_0) from aux1_28),
                    (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                    (show (aux1_21 : ℝ) ≤ aux1_29 from aux1_32), (show (aux1_29 : ℝ) ≤ aux1_11 from aux1_35),
                    (show (aux1_38 : ℝ) = (aux1_42 + aux1_13) from aux1_45),
                    (show (aux1_47 : ℝ) = (aux1_48 + aux1_36) from aux1_55),
                    (show (aux1_42 : ℝ) = (aux1_56 + aux1_17) from aux1_58), (show (aux1_6 : ℝ) ≤ aux1_13 from aux1_60),
                    (show ((65536 * aux1_48) : ℝ) < ((1 + (L (a, j)).h) + (1048576 * 1))
                    from ((@Rules.log_rules true (1 + (L (a, j)).h)).2).1 (@RealTerm.notLt (1 + (L (a, j)).h) ((0 : ℝ)) (@revLt
                    (@RealTerm.lt (1 + (L (a, j)).h) ((0 : ℝ))) aux1_46 ((0 : ℝ)) (@skipGuard
                    (@RealTerm.lt (1 + (L (a, j)).h) ((0 : ℝ))) (@RealTerm.lt ((0 : ℝ)) ((L (a, j)).s⁻¹))
                    (@RealTerm.lt aux1_46 ((0 : ℝ))) aux1_49.1 aux1_39) (@RealTerm.weaken ((0 : ℝ)) aux1_46 aux1_54)))),
                    (show (aux1_61 : ℝ) < aux1_47 from aux1_64), (show (aux1_61 : ℝ) = (aux1_56 + aux1_14) from aux1_65)]))
                simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                    (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                    (show (aux1_6 : ℝ) = aux1_4 from aux1_8), (show (aux1_10 : ℝ) = (403 * aux1_11)
                    from (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 403 rfl).2).2).1),
                    (show (aux1_4 : ℝ) = (500 * aux1_11) from aux1_12.2.1), (show (aux1_14 : ℝ) = (2 * aux1_13) from aux1_15.2.1),
                    (show (aux1_17 : ℝ) = (3 * aux1_11) from aux1_18.2.2.1), (show (aux1_21 : ℝ) = aux1_19 from aux1_23),
                    (show (aux1_19 : ℝ) = ((6 * aux1_24) + aux1_25) from aux1_26),
                    (show (aux1_24 : ℝ) = (@Rules.L true 2) from aux1_27), (show (aux1_25 : ℝ) = (6 * aux1_0) from aux1_28),
                    (show (aux1_21 : ℝ) ≤ aux1_29 from aux1_32), (show (aux1_29 : ℝ) ≤ aux1_11 from aux1_35),
                    (show (aux1_36 : ℝ) ≤ aux1_38 from aux1_40), (show (aux1_38 : ℝ) = (aux1_42 + aux1_13) from aux1_45),
                    (show (aux1_47 : ℝ) = (aux1_48 + aux1_36) from aux1_55),
                    (show (aux1_42 : ℝ) = (aux1_56 + aux1_17) from aux1_58), (show (aux1_6 : ℝ) ≤ aux1_13 from aux1_60),
                    (show (aux1_61 : ℝ) < aux1_47 from aux1_64), (show (aux1_61 : ℝ) = (aux1_56 + aux1_14)
                    from aux1_65), normalize0, (show (aux1_66 : ℝ) ≤ aux1_10 from @liftLe true ((L (a, j)).h) aux1_9 (hh (a, j))
                    (@RealTerm.notLe ((L (a, j)).h) ((0 : ℝ)) (@revLe (@RealTerm.le ((L (a, j)).h) ((0 : ℝ))) aux1_68 ((0 : ℝ))
                    (((((((@Rules.mul_rules true ((L (a, j)).s⁻¹) ((L (a, j)).h)).2).2).2).2).2).1
                    (@RealTerm.weaken ((0 : ℝ)) ((L (a, j)).s⁻¹) aux1_39)) (show (((0 : ℝ)) : ℝ) < aux1_68 from by linarith only [
                    (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                    (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_50 : ℝ) < aux1_46 from aux1_53),
                    (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2), (show (aux1_6 : ℝ) = aux1_4 from aux1_8),
                    (show (aux1_4 : ℝ) = (500 * aux1_11) from aux1_12.2.1), (show (aux1_14 : ℝ) = (2 * aux1_13) from aux1_15.2.1),
                    (show (aux1_46 : ℝ) = (((L (a, j)).s⁻¹) + aux1_68) from @Monomial.Proof.dist ((L (a, j)).s⁻¹) (1 + (L
                    (a, j)).h) (1 + ((L (a, j)).h)) aux1_46 (((L (a, j)).s⁻¹) + aux1_68)
                    (@Monomial.Proof.join ((L (a, j)).s⁻¹ * (1 + (L (a, j)).h)) aux1_46 aux1_69
                    (@Monomial.Proof.merge ((L (a, j)).s⁻¹) (1 + (L (a, j)).h) ((L
                    (a, j)).s⁻¹ * 1) aux1_70 aux1_69 aux1_71 aux1_72 (@Monomial.Proof.takeL ((L (a, j)).s⁻¹) 1 aux1_70 aux1_70
                    (@Monomial.Proof.left aux1_70))) (@Monomial.Proof.merge (1 + (L (a, j)).h) ((L (a, j)).s⁻¹) aux1_70 ((L
                    (a, j)).s⁻¹ * 1) aux1_69 aux1_72 aux1_71 (@Monomial.Proof.takeR ((L (a, j)).s⁻¹) aux1_70 1 aux1_70
                    (@Monomial.Proof.right aux1_70)))) (@Monomial.Proof.add ((L (a, j)).s⁻¹) 1 ((L (a, j)).h) ((L
                    (a, j)).s⁻¹) aux1_68 (@Monomial.Proof.join ((L (a, j)).s⁻¹ * 1) ((L (a, j)).s⁻¹) ((L (a, j)).s⁻¹ * 1)
                    (@Monomial.Proof.merge ((L (a, j)).s⁻¹) 1 ((L (a, j)).s⁻¹ * 1) 1 ((L (a, j)).s⁻¹ * 1) aux1_71
                    (@Monomial.Proof.rfl' 1) (@Monomial.Proof.right ((L (a, j)).s⁻¹ * 1))) aux1_71)
                    (@Monomial.Proof.rfl' aux1_68)) aux1_67), (show (aux1_21 : ℝ) = aux1_19 from aux1_23),
                    (show (aux1_19 : ℝ) = ((6 * aux1_24) + aux1_25) from aux1_26),
                    (show (aux1_24 : ℝ) = (@Rules.L true 2) from aux1_27), (show (aux1_25 : ℝ) = (6 * aux1_0) from aux1_28),
                    (show (aux1_21 : ℝ) ≤ aux1_29 from aux1_32), (show (aux1_29 : ℝ) ≤ aux1_11 from aux1_35),
                    (show ((65536 * aux1_47) : ℝ) < (aux1_46 + (1048576 * 1)) from ((@Rules.log_rules true aux1_46).2).1
                    (@RealTerm.weaken ((0 : ℝ)) aux1_46 aux1_54)), (show (aux1_6 : ℝ) ≤ aux1_56
                    from @liftLe true aux1_5 (((↑p.m : ℝ) : ℝ)) (@Asym.natLe (p.B ^ 500) p.m
                    ((((Params.lower p).2).2).1)) aux1_59), (show (aux1_6 : ℝ) ≤ aux1_13 from aux1_60),
                    (show (aux1_61 : ℝ) < aux1_47 from aux1_64), (show (aux1_61 : ℝ) = (aux1_56 + aux1_14) from aux1_65),
                    (show ((2 * ((L (a, j)).s⁻¹)) : ℝ) < aux1_50 from @RealTerm.notLe aux1_50 (2 * ((L (a, j)).s⁻¹)) (@revLe
                    (@RealTerm.le aux1_50 (2 * ((L (a, j)).s⁻¹))) aux1_61 (aux1_36 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
                    (@Rules.compareLe true false false 0 1 aux1_50 ((L (a, j)).s⁻¹) aux1_63)
                    (show ((aux1_36 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux1_61 from by
                    simp only [Nat.cast_zero, Nat.cast_one]
                    linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                        (show (aux1_6 : ℝ) = aux1_4 from aux1_8), (show (aux1_4 : ℝ) = (500 * aux1_11) from aux1_12.2.1),
                        (show (aux1_14 : ℝ) = (2 * aux1_13) from aux1_15.2.1),
                        (show (aux1_17 : ℝ) = (3 * aux1_11) from aux1_18.2.2.1), (show (aux1_21 : ℝ) = aux1_19 from aux1_23),
                        (show (aux1_19 : ℝ) = ((6 * aux1_24) + aux1_25) from aux1_26),
                        (show (aux1_24 : ℝ) = (@Rules.L true 2) from aux1_27), (show (aux1_25 : ℝ) = (6 * aux1_0) from aux1_28),
                        (show (aux1_21 : ℝ) ≤ aux1_29 from aux1_32), (show (aux1_29 : ℝ) ≤ aux1_11 from aux1_35),
                        (show (aux1_36 : ℝ) ≤ aux1_38 from aux1_40), (show (aux1_38 : ℝ) = (aux1_42 + aux1_13) from aux1_45),
                        (show (aux1_42 : ℝ) = (aux1_56 + aux1_17) from aux1_58), (show (aux1_6 : ℝ) ≤ aux1_13 from aux1_60),
                        (show (aux1_61 : ℝ) = (aux1_56 + aux1_14) from aux1_65)])))]))))]))
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (Fintype.card Bit) : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := ((Nat.cast (p.B ^ 3) : ℝ) : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 : ℝ := ((Nat.cast (Fintype.card Bit) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_5 := ((((((@Rules.mul_rules true aux1_0 (((↑p.B : ℝ) : ℝ))).2).2).2).2).2).2;
        let aux1_6 : ℝ := ((↑n : ℝ) * ((Nat.cast (Fintype.card Bit) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_7 := (@Rules.nat_rules n).1;
        let aux1_8 : ℝ := ((↑n : ℝ) * (Nat.cast (Fintype.card Bit * p.B) : ℝ) : ℝ);
        let aux1_9 : ℝ := ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2) * ((↑n : ℝ) * (Nat.cast
            (Fintype.card Bit * p.B) : ℝ)) : ℝ);
        let aux1_10 : ℝ := ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2) : ℝ);
        let aux1_11 : ℝ := ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2 : ℝ);
        let aux1_12 : ℝ := ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 : ℝ);
        let aux1_13 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) (((↑u : ℝ) ^ 2 : ℝ));
        let aux1_14 := (@Rules.nat_rules p.m).1;
        let aux1_15 := @Rules.Scale.right aux1_12 2 false 2 1 (@Rules.Scale.nat 2);
        let aux1_16 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_11 false 2 1 (@Rules.Scale.nat 2);
        let aux1_17 := @Rules.Scale.linear aux1_10 aux1_11 false 2 0 aux1_16;
        let aux1_18 : ℝ := ((Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) * ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2)) : ℝ);
        let aux1_19 : ℝ := ((↑n : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 10) : ℝ);
        let aux1_20 : ℝ := ((↑p.m : ℝ) * (↑u : ℝ) ^ 10 : ℝ);
        let aux1_21 := @Rules.mul_rules true (((↑n : ℝ) : ℝ)) aux1_20;
        let aux1_22 : ℝ := ((↑u : ℝ) ^ 10 : ℝ);
        let aux1_23 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) aux1_22;
        let aux1_24 := @Asym.realNLe aux1_18 aux1_19 premise1;
        let aux1_25 := @chainWS ((0 : ℝ)) aux1_19 aux1_18 (aux1_21.2.2.2.2.1 aux1_7 (aux1_23.2.2.2.2.1 aux1_14
            ((@Rules.powEvenRules (((↑u : ℝ) : ℝ)) 10 (@Rules.powEven 5)).1))) aux1_24;
        let aux1_26 : ℝ := ((Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) : ℝ);
        let aux1_27 : ℝ := ((Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) * ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) *
            (↑u : ℝ) ^ 2 * 2) * 1) : ℝ);
        let aux1_28 : ℝ := ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2) * 1 : ℝ);
        let aux1_29 : ℝ := ((Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) * 1 : ℝ);
        let aux1_30 := @Monomial.Proof.single aux1_10;
        let aux1_31 := @Monomial.Proof.single aux1_26;
        let aux1_32 : ℕ := Fintype.card Bit * p.B;
        let aux1_33 := @Rules.nat_mul n aux1_32;
        let aux1_34 := @chainSW ((0 : ℝ)) aux1_18 aux1_9 aux1_25 (@RealTerm.eqLe aux1_18 aux1_9
            (@Monomial.Proof.dist aux1_10 aux1_26 aux1_8 aux1_18 aux1_9 (@Monomial.Proof.join (((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) *
            (↑u : ℝ) ^ 2 * 2) * (Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) : ℝ)) aux1_18 aux1_27
            (@Monomial.Proof.merge aux1_10 aux1_26 aux1_28 aux1_29 aux1_27 aux1_30 aux1_31
            (@Monomial.Proof.takeR aux1_26 aux1_28 1 aux1_28 (@Monomial.Proof.right aux1_28)))
            (@Monomial.Proof.merge aux1_26 aux1_10 aux1_29 aux1_28 aux1_27 aux1_31 aux1_30
            (@Monomial.Proof.takeL aux1_26 1 aux1_28 aux1_28 (@Monomial.Proof.left aux1_28))))
            (@Monomial.Proof.rfl' aux1_9) aux1_33));
        let aux1_35 : ℝ := ((Nat.cast (Fintype.card Bit * p.B) : ℝ) : ℝ);
        let aux1_36 := @Rules.nat_mul (Fintype.card Bit) p.B;
        let aux1_37 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_38 : ℝ := @Rules.L true aux1_37;
        let aux1_39 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_40 : ℝ := @Rules.L true aux1_39;
        let aux1_41 := @Rules.nat_pow p.B 500;
        let aux1_42 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
        let aux1_43 : ℝ := @Rules.L true aux1_42;
        let aux1_44 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_45 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_46 : ℝ := @Rules.L true aux1_26;
        let aux1_47 : ℝ := @Rules.L true aux1_8;
        let aux1_48 : ℝ := @Rules.L true (((↑u : ℝ) : ℝ));
        let aux1_49 : ℝ := @Rules.L true aux1_22;
        let aux1_50 := (@Rules.npowLit true (((↑u : ℝ) : ℝ)) 10 rfl).2;
        let aux1_51 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_52 : ℝ := @Rules.L true aux1_35;
        let aux1_53 : ℝ := @Rules.L true aux1_4;
        let aux1_54 : ℝ := @Rules.L true (((↑u : ℝ) ^ 2 : ℝ));
        let aux1_55 := (@Rules.npowLit true (((↑u : ℝ) : ℝ)) 2 rfl).2;
        let aux1_56 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_57 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_58 : ℝ := @Rules.L true aux1_57;
        let aux1_59 := @Rules.Scale.nat 1000000;
        let aux1_60 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_61 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_62 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_63 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
        let aux1_64 := show (((0 : ℝ)) : ℝ) < aux1_57 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_57 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_57 1 false 1000000 0 aux1_59)];
        let aux1_65 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
        let aux1_66 := @chainSW ((0 : ℝ)) aux1_57 (((↑p.q : ℝ) : ℝ)) aux1_64 aux1_63;
        let aux1_67 := @Asym.natLe (p.B ^ 500) u hu;
        let aux1_68 := @chainSW ((0 : ℝ)) aux1_37 aux1_39 (aux1_45.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ))
            (((↑p.B : ℝ) : ℝ)) aux1_66 aux1_65)) (@RealTerm.eqGe aux1_39 aux1_37 aux1_41);
        let aux1_69 : ℝ := @Rules.L true aux1_18;
        let aux1_70 : ℝ := @Rules.L true aux1_10;
        let aux1_71 : ℝ := @Rules.L true aux1_11;
        let aux1_72 : ℝ := ((↑n : ℝ) * (Nat.cast (Fintype.card Bit * p.B) : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2) : ℝ);
        let aux1_73 : ℝ := ((↑n : ℝ) * ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2) * ((Nat.cast
            (Fintype.card Bit * p.B) : ℝ) * 1)) : ℝ);
        let aux1_74 : ℝ := ((↑n : ℝ) * ((Nat.cast (Fintype.card Bit * p.B) : ℝ) * 1) : ℝ);
        let aux1_75 : ℝ := ((Nat.cast (Fintype.card Bit * p.B) : ℝ) * 1 : ℝ);
        let aux1_76 := @Monomial.Proof.left aux1_75;
        let aux1_77 := @Monomial.Proof.merge (((↑n : ℝ) : ℝ)) aux1_35 (((↑n : ℝ) * 1 : ℝ)) aux1_75 aux1_74
            (@Monomial.Proof.single (((↑n : ℝ) : ℝ))) (@Monomial.Proof.single aux1_35)
            (@Monomial.Proof.takeL (((↑n : ℝ) : ℝ)) 1 aux1_75 aux1_75 aux1_76);
        let aux1_78 : ℝ := ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) * (↑u : ℝ) ^ 2 * 2) * ((Nat.cast (Fintype.card Bit * p.B) : ℝ) * 1) : ℝ);
        let aux1_79 : ℝ := @Rules.L true (((↑n : ℝ) : ℝ));
        let aux1_80 := ((((((@Rules.mul_rules true (((↑n : ℝ) : ℝ)) aux1_35).2).2).2).2).2).2;
        let aux1_81 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
        let aux1_82 : ℝ := @Rules.L true aux1_20;
        let aux1_83 := @chainSW ((0 : ℝ)) aux1_39 (((↑p.m : ℝ) : ℝ)) aux1_68
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1));
        let aux1_84 := @chainSW ((0 : ℝ)) aux1_39 (((↑u : ℝ) : ℝ)) aux1_68 aux1_67;
        let aux1_85 := aux1_23.1 aux1_83 (aux1_50.1 aux1_84);
        let aux1_86 : ℝ := @Rules.L true aux1_12;
        let aux1_87 := aux1_13.1 aux1_83 (aux1_55.1 aux1_84);
        let aux1_88 : ℝ := @Rules.L true aux1_19;
        let aux1_89 := aux1_21.1 (@RealTerm.notLe (((↑n : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
            (@RealTerm.le (((↑n : ℝ) : ℝ)) ((0 : ℝ))) aux1_8 ((0 : ℝ)) (@skipGuard (@RealTerm.le (((↑n : ℝ) : ℝ)) ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) aux1_35) (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_80.1 ((@Rules.nat_rules aux1_32).1))
            (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_9 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_10 aux1_8).2).2).2).2).2).1 (show (((0 : ℝ)) : ℝ) ≤ aux1_10 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ aux1_11 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_12
            from aux1_13.2.2.2.2.1 aux1_14 ((@Rules.powEvenRules (((↑u : ℝ) : ℝ)) 2 (@Rules.powEven 1)).1)),
            (show (aux1_11 : ℝ) = (2 * aux1_12) from @Rules.Scale.linear aux1_11 aux1_12 false 2 0 aux1_15)]),
            (show (aux1_10 : ℝ) = (2 * aux1_11) from aux1_17)])) aux1_34)))) aux1_85;
        show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_3 from @liftLe true aux1_0 aux1_2
            (@Asym.natLe (Fintype.card Bit) (p.B ^ 3) hBit) (@RealTerm.notLe aux1_0 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_0 ((0 : ℝ))) aux1_4 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_0 ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) (((↑p.B : ℝ) : ℝ))) (@RealTerm.le aux1_4 ((0 : ℝ))) aux1_5.1 ((@Rules.nat_rules p.B).1))
            (@RealTerm.notLe aux1_4 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_4 ((0 : ℝ))) aux1_6 ((0 : ℝ))
            (((((((@Rules.mul_rules true (((↑n : ℝ) : ℝ)) aux1_4).2).2).2).2).2).1 aux1_7) (@chainSW ((0 : ℝ)) aux1_8 aux1_6
            (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_9 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_10 aux1_8).2).2).2).2).2).1 (show (((0 : ℝ)) : ℝ) ≤ aux1_10 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ aux1_11 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_12
            from aux1_13.2.2.2.2.1 aux1_14 ((@Rules.powEvenRules (((↑u : ℝ) : ℝ)) 2 (@Rules.powEven 1)).1)),
            (show (aux1_11 : ℝ) = (2 * aux1_12) from @Rules.Scale.linear aux1_11 aux1_12 false 2 0 aux1_15)]),
            (show (aux1_10 : ℝ) = (2 * aux1_11) from aux1_17)])) aux1_34)) (@RealTerm.eqLe aux1_8 aux1_6
            (@Monomial.Proof.dist (((↑n : ℝ) : ℝ)) aux1_35 aux1_4 aux1_8 aux1_6 (@Monomial.Proof.rfl' aux1_8)
            (@Monomial.Proof.rfl' aux1_6) aux1_36)))))))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
            (show (aux1_40 : ℝ) = aux1_38 from @Rules.compareEq true aux1_39 aux1_37 aux1_41),
            (show (aux1_3 : ℝ) = aux1_43 from @Rules.compareEq true aux1_2 aux1_42 (@Rules.nat_pow p.B 3)),
            (show (aux1_38 : ℝ) = (500 * aux1_44) from aux1_45.2.1), (show (aux1_43 : ℝ) = (3 * aux1_44)
            from (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 3 rfl).2).2).1),
            (show (aux1_46 : ℝ) = aux1_47 from @Rules.compareEq true aux1_26 aux1_8 aux1_33),
            (show (aux1_49 : ℝ) = (10 * aux1_48) from aux1_50.2.1), (show (aux1_51 : ℝ) =
            (@Rules.L true 2) from @Rules.Scale.K2 true), (show (aux1_52 : ℝ) = aux1_53
            from @Rules.compareEq true aux1_35 aux1_4 aux1_36), (show (aux1_54 : ℝ) = (2 * aux1_48) from aux1_55.2.1),
            (show (aux1_58 : ℝ) = aux1_56 from @Rules.Scale.liftUnit true aux1_57 false 1000000 1 aux1_59),
            (show (aux1_56 : ℝ) = ((6 * aux1_51) + aux1_60) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
            (show (aux1_60 : ℝ) = (6 * aux1_61) from @Rules.Scale.Kpower true 15625 6 5 rfl),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_61) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
            (show (aux1_58 : ℝ) ≤ aux1_62 from @liftLe true aux1_57 (((↑p.q : ℝ) : ℝ)) aux1_63 aux1_64),
            (show (aux1_62 : ℝ) ≤ aux1_44 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_65 aux1_66),
            (show (aux1_40 : ℝ) ≤ aux1_48 from @liftLe true aux1_39 (((↑u : ℝ) : ℝ)) aux1_67 aux1_68),
            (show (aux1_69 : ℝ) = (aux1_46 + aux1_70) from (((((((((((@Rules.mul_rules true aux1_26
            aux1_10).2).2).2).2).2).2).2).2).2).2).1 aux1_25), (show (aux1_70 : ℝ) = (aux1_71 + aux1_51) from
            (@Rules.Scale.lift true aux1_10 aux1_11 false 2 1 aux1_16 rfl).1 (@RealTerm.notLe aux1_11 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_11 ((0 : ℝ))) aux1_72 ((0 : ℝ)) (((((((@Rules.mul_rules true aux1_8 aux1_11).2).2).2).2).2).1
            (@chainWW ((0 : ℝ)) aux1_26 aux1_8 ((@Rules.nat_rules (n * (Fintype.card Bit * p.B))).1)
            (@RealTerm.eqLe aux1_26 aux1_8 aux1_33))) (show (((0 : ℝ)) : ℝ) < aux1_72 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < aux1_9 from aux1_34), (show (aux1_9 : ℝ) = (2 * aux1_72)
            from @Monomial.Proof.dist aux1_8 aux1_10 (2 * aux1_11) aux1_9 (2 * aux1_72)
            (@Monomial.Proof.join (((↑n : ℝ) * (Nat.cast (Fintype.card Bit * p.B) : ℝ) * ((Nat.cast 2 : ℝ) * ((↑p.m : ℝ) *
            (↑u : ℝ) ^ 2 * 2)) : ℝ)) aux1_9 aux1_73 (@Monomial.Proof.merge aux1_8 aux1_10 aux1_74 aux1_28 aux1_73 aux1_77 aux1_30
            (@Monomial.Proof.takeL (((↑n : ℝ) : ℝ)) aux1_75 aux1_28 aux1_78 (@Monomial.Proof.takeR aux1_10 aux1_75 1 aux1_75
            (@Monomial.Proof.right aux1_75)))) (@Monomial.Proof.merge aux1_10 aux1_8 aux1_28 aux1_74 aux1_73 aux1_30 aux1_77
            (@Monomial.Proof.takeR (((↑n : ℝ) : ℝ)) aux1_28 aux1_75 aux1_78
            (@Monomial.Proof.takeL aux1_10 1 aux1_75 aux1_75 aux1_76)))) (@Monomial.Proof.scale aux1_8 2 aux1_11 aux1_72
            (@Monomial.Proof.rfl' aux1_72)) aux1_17)])))), (show (aux1_47 : ℝ) = (aux1_79 + aux1_52) from aux1_80.2.2.2.2.1
            (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_9 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_10 aux1_8).2).2).2).2).2).1 (show (((0 : ℝ)) : ℝ) ≤ aux1_10 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ aux1_11 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_12
            from aux1_13.2.2.2.2.1 aux1_14 ((@Rules.powEvenRules (((↑u : ℝ) : ℝ)) 2 (@Rules.powEven 1)).1)),
            (show (aux1_11 : ℝ) = (2 * aux1_12) from @Rules.Scale.linear aux1_11 aux1_12 false 2 0 aux1_15)]),
            (show (aux1_10 : ℝ) = (2 * aux1_11) from aux1_17)])) aux1_34))),
            (show (aux1_82 : ℝ) = (aux1_81 + aux1_49) from aux1_23.2.2.2.2.2.2.2.2.2.2.1 aux1_85),
            (show (aux1_71 : ℝ) = (aux1_86 + aux1_51) from (@Rules.Scale.lift true aux1_11 aux1_12 false 2 1 aux1_15 rfl).1
            aux1_87), (show (aux1_86 : ℝ) = (aux1_81 + aux1_54) from aux1_13.2.2.2.2.2.2.2.2.2.2.1 aux1_87),
            (show (aux1_88 : ℝ) < aux1_69 from @liftLt true aux1_19 aux1_18 aux1_24 aux1_89),
            (show (aux1_88 : ℝ) = (aux1_79 + aux1_82) from aux1_21.2.2.2.2.2.2.2.2.2.2.1 aux1_89),
            (show (aux1_53 : ℝ) = (aux1_1 + aux1_44) from aux1_5.2.2.2.2.1 (@RealTerm.notLe aux1_4 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_4 ((0 : ℝ))) aux1_6 ((0 : ℝ)) (((((((@Rules.mul_rules true
            (((↑n : ℝ) : ℝ)) aux1_4).2).2).2).2).2).1 aux1_7) (@chainSW ((0 : ℝ)) aux1_8 aux1_6 (@RealTerm.notLe aux1_8 ((0 : ℝ))
            (@revLe (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_9 ((0 : ℝ)) (((((((@Rules.mul_rules true aux1_10 aux1_8).2).2).2).2).2).1
            (show (((0 : ℝ)) : ℝ) ≤ aux1_10 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_11 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ aux1_12 from aux1_13.2.2.2.2.1 aux1_14 ((@Rules.powEvenRules (((↑u : ℝ) : ℝ)) 2
            (@Rules.powEven 1)).1)), (show (aux1_11 : ℝ) = (2 * aux1_12) from @Rules.Scale.linear aux1_11 aux1_12 false 2 0
            aux1_15)]), (show (aux1_10 : ℝ) = (2 * aux1_11) from aux1_17)])) aux1_34)) (@RealTerm.eqLe aux1_8 aux1_6
            (@Monomial.Proof.dist (((↑n : ℝ) : ℝ)) aux1_35 aux1_4 aux1_8 aux1_6 (@Monomial.Proof.rfl' aux1_8)
            (@Monomial.Proof.rfl' aux1_6) aux1_36))))))]))
  card := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (Fintype.card Bit) : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := ((Nat.cast (p.B ^ 3) : ℝ) : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 : ℝ := ((Nat.cast (Fintype.card Bit) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_5 := ((((((@Rules.mul_rules true aux1_0 (((↑p.B : ℝ) : ℝ))).2).2).2).2).2).2;
        let aux1_6 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * (↑n : ℝ) * ((Nat.cast (Fintype.card Bit) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_7 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * (↑n : ℝ) : ℝ);
        let aux1_8 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) : ℝ);
        let aux1_9 := (@Rules.nat_rules (Fintype.card X)).1;
        let aux1_10 := (@Rules.nat_rules n).1;
        let aux1_11 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * ((↑n : ℝ) * (Nat.cast (Fintype.card Bit * p.B) : ℝ)) : ℝ);
        let aux1_12 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * (Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) : ℝ);
        let aux1_13 : ℝ := ((Nat.cast (Fintype.card X * (n * (Fintype.card Bit * p.B))) : ℝ) : ℝ);
        let aux1_14 : ℝ := ((↑n : ℝ) * (↑p.m : ℝ) ^ (100 * (C + 1)) : ℝ);
        let aux1_15 : ℝ := ((↑p.m : ℝ) ^ (100 * (C + 1)) : ℝ);
        let aux1_16 := @Rules.mul_rules true (((↑n : ℝ) : ℝ)) aux1_15;
        let aux1_17 := @Rules.pow_rules true (((↑p.m : ℝ) : ℝ)) (100 * (C + 1));
        let aux1_18 := @Asym.realNLe aux1_13 aux1_14 premise1;
        let aux1_19 : ℕ := n * (Fintype.card Bit * p.B);
        let aux1_20 := @Rules.nat_mul (Fintype.card X) aux1_19;
        let aux1_21 := @chainSW ((0 : ℝ)) aux1_13 aux1_12 (@chainWS ((0 : ℝ)) aux1_14 aux1_13 (aux1_16.2.2.2.2.1 aux1_10
            (aux1_17.1 ((@Rules.nat_rules p.m).1))) aux1_18) (@RealTerm.eqLe aux1_13 aux1_12 aux1_20);
        let aux1_22 : ℝ := ((Nat.cast (n * (Fintype.card Bit * p.B)) : ℝ) : ℝ);
        let aux1_23 : ℝ := ((↑n : ℝ) * (Nat.cast (Fintype.card Bit * p.B) : ℝ) : ℝ);
        let aux1_24 : ℕ := Fintype.card Bit * p.B;
        let aux1_25 := @Rules.nat_mul n aux1_24;
        let aux1_26 := @chainSW ((0 : ℝ)) aux1_12 aux1_11 aux1_21 (@RealTerm.eqLe aux1_12 aux1_11
            (@Monomial.Proof.dist aux1_8 aux1_22 aux1_23 aux1_12 aux1_11 (@Monomial.Proof.rfl' aux1_12)
            (@Monomial.Proof.rfl' aux1_11) aux1_25));
        let aux1_27 : ℝ := ((Nat.cast (Fintype.card Bit * p.B) : ℝ) : ℝ);
        let aux1_28 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * ((↑n : ℝ) * ((Nat.cast (Fintype.card Bit * p.B) : ℝ) * 1)) : ℝ);
        let aux1_29 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * ((↑n : ℝ) * 1) : ℝ);
        let aux1_30 : ℝ := ((Nat.cast (Fintype.card Bit * p.B) : ℝ) * 1 : ℝ);
        let aux1_31 : ℝ := ((Nat.cast (Fintype.card X) : ℝ) * 1 : ℝ);
        let aux1_32 := @Monomial.Proof.single aux1_8;
        let aux1_33 := @Monomial.Proof.single (((↑n : ℝ) : ℝ));
        let aux1_34 := @Monomial.Proof.single aux1_27;
        let aux1_35 : ℝ := ((↑n : ℝ) * ((Nat.cast (Fintype.card Bit * p.B) : ℝ) * 1) : ℝ);
        let aux1_36 := @Monomial.Proof.takeL (((↑n : ℝ) : ℝ)) 1 aux1_30 aux1_30 (@Monomial.Proof.left aux1_30);
        let aux1_37 := @Rules.nat_mul (Fintype.card Bit) p.B;
        let aux1_38 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
        let aux1_39 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_40 : ℝ := @Rules.L true aux1_39;
        let aux1_41 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_42 : ℝ := @Rules.L true aux1_41;
        let aux1_43 := @Rules.nat_pow p.B 500;
        let aux1_44 := @Rules.compareEq true aux1_41 aux1_39 aux1_43;
        let aux1_45 : ℝ := ((Nat.cast (p.m ^ C) : ℝ) : ℝ);
        let aux1_46 : ℝ := @Rules.L true aux1_45;
        let aux1_47 : ℝ := ((↑p.m : ℝ) ^ C : ℝ);
        let aux1_48 : ℝ := @Rules.L true aux1_47;
        let aux1_49 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
        let aux1_50 : ℝ := @Rules.L true aux1_49;
        let aux1_51 : ℝ := @Rules.L true aux1_13;
        let aux1_52 : ℝ := @Rules.L true aux1_12;
        let aux1_53 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_54 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_55 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) : ℝ);
        let aux1_56 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) : ℝ);
        let aux1_57 : ℝ := @Rules.L true aux1_15;
        let aux1_58 : ℝ := @Rules.L true aux1_22;
        let aux1_59 : ℝ := @Rules.L true aux1_23;
        let aux1_60 : ℝ := @Rules.L true aux1_27;
        let aux1_61 : ℝ := @Rules.L true aux1_4;
        let aux1_62 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * ((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ)) : ℝ);
        let aux1_63 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
        let aux1_64 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) : ℝ);
        let aux1_65 : ℝ := ((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
        let aux1_66 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1) : ℝ);
        let aux1_67 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1 : ℝ);
        let aux1_68 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * 1 : ℝ);
        let aux1_69 := @Monomial.Proof.single aux1_63;
        let aux1_70 := @Monomial.Proof.single aux1_64;
        let aux1_71 := @Monomial.Proof.right aux1_67;
        let aux1_72 := @Monomial.Proof.left aux1_67;
        let aux1_73 := @Monomial.Proof.rfl' aux1_62;
        let aux1_74 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
        let aux1_75 : ℝ := ((Nat.cast (C + 1) : ℝ) : ℝ);
        let aux1_76 := @Monomial.Proof.rfl' aux1_74;
        let aux1_77 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast 1 : ℝ) : ℝ);
        let aux1_78 : ℝ := ((↑C : ℝ) * (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1) : ℝ);
        let aux1_79 := @Monomial.Proof.single (((↑C : ℝ) : ℝ));
        let aux1_80 := @Monomial.Proof.rfl' aux1_77;
        let aux1_81 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_82 := @Rules.Scale.K2 true;
        let aux1_83 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_84 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
        let aux1_85 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_86 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_87 : ℝ := @Rules.L true aux1_86;
        let aux1_88 := @Rules.Scale.nat 1000000;
        let aux1_89 := @Rules.Scale.liftUnit true aux1_86 false 1000000 1 aux1_88;
        let aux1_90 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_91 := @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl;
        let aux1_92 := @Rules.Scale.Kpower true 15625 6 5 rfl;
        let aux1_93 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_94 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
        let aux1_95 := show (((0 : ℝ)) : ℝ) < aux1_86 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_86 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_86 1 false 1000000 0 aux1_88)];
        let aux1_96 := @liftLe true aux1_86 (((↑p.q : ℝ) : ℝ)) aux1_94 aux1_95;
        let aux1_97 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
        let aux1_98 := @chainSW ((0 : ℝ)) aux1_86 (((↑p.q : ℝ) : ℝ)) aux1_95 aux1_94;
        let aux1_99 := @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_97 aux1_98;
        let aux1_100 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
        let aux1_101 := @chainSW ((0 : ℝ)) aux1_39 aux1_41 (aux1_54.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ))
            (((↑p.B : ℝ) : ℝ)) aux1_98 aux1_97)) (@RealTerm.eqGe aux1_41 aux1_39 aux1_43);
        let aux1_102 := @liftLe true aux1_41 (((↑p.m : ℝ) : ℝ)) aux1_100 aux1_101;
        let aux1_103 : ℝ := @Rules.L true aux1_8;
        let aux1_104 := ((((((@Rules.mul_rules true aux1_8 aux1_22).2).2).2).2).2).2;
        let aux1_105 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_38);
        let aux1_106 : ℝ := @Rules.L true (((↑n : ℝ) : ℝ));
        let aux1_107 := ((((((@Rules.mul_rules true (((↑n : ℝ) : ℝ)) aux1_27).2).2).2).2).2).2;
        let aux1_108 : ℝ := @Rules.L true aux1_14;
        let aux1_109 := aux1_16.1 (@RealTerm.notLe (((↑n : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
            (@RealTerm.le (((↑n : ℝ) : ℝ)) ((0 : ℝ))) aux1_23 ((0 : ℝ)) (@skipGuard (@RealTerm.le (((↑n : ℝ) : ℝ)) ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) aux1_27) (@RealTerm.le aux1_23 ((0 : ℝ))) aux1_107.1 ((@Rules.nat_rules aux1_24).1))
            (@RealTerm.notLe aux1_23 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_23 ((0 : ℝ))) aux1_11 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_8 aux1_23).2).2).2).2).2).1 aux1_9) aux1_26)))) (aux1_17.2.1
            (@chainSW ((0 : ℝ)) aux1_41 (((↑p.m : ℝ) : ℝ)) aux1_101 aux1_100));
        show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_3 from @liftLe true aux1_0 aux1_2
            (@Asym.natLe (Fintype.card Bit) (p.B ^ 3) hBit) (@RealTerm.notLe aux1_0 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_0 ((0 : ℝ))) aux1_4 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_0 ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) (((↑p.B : ℝ) : ℝ))) (@RealTerm.le aux1_4 ((0 : ℝ))) aux1_5.1 ((@Rules.nat_rules p.B).1))
            (@RealTerm.notLe aux1_4 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_4 ((0 : ℝ))) aux1_6 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_7 aux1_4).2).2).2).2).2).1 ((((((@Rules.mul_rules true aux1_8
            (((↑n : ℝ) : ℝ))).2).2).2).2).1 aux1_9 aux1_10)) (@chainSW ((0 : ℝ)) aux1_11 aux1_6 aux1_26
            (@RealTerm.eqLe aux1_11 aux1_6 (@Monomial.Proof.dist aux1_7 aux1_27 aux1_4 aux1_11 aux1_6
            (@Monomial.Proof.join (((Nat.cast (Fintype.card X) : ℝ) * (↑n : ℝ) * (Nat.cast
            (Fintype.card Bit * p.B) : ℝ) : ℝ)) aux1_11 aux1_28 (@Monomial.Proof.merge aux1_7 aux1_27 aux1_29 aux1_30 aux1_28
            (@Monomial.Proof.merge aux1_8 (((↑n : ℝ) : ℝ)) aux1_31 (((↑n : ℝ) * 1 : ℝ)) aux1_29 aux1_32 aux1_33
            (@Monomial.Proof.takeL aux1_8 1 (((↑n : ℝ) * 1 : ℝ)) (((↑n : ℝ) * 1 : ℝ))
            (@Monomial.Proof.left (((↑n : ℝ) * 1 : ℝ))))) aux1_34 (@Monomial.Proof.takeL aux1_8
            (((↑n : ℝ) * 1 : ℝ)) aux1_30 aux1_35 aux1_36)) (@Monomial.Proof.merge aux1_8 aux1_23 aux1_31 aux1_35 aux1_28 aux1_32
            (@Monomial.Proof.merge (((↑n : ℝ) : ℝ)) aux1_27 (((↑n : ℝ) * 1 : ℝ)) aux1_30 aux1_35 aux1_33 aux1_34 aux1_36)
            (@Monomial.Proof.takeL aux1_8 1 aux1_35 aux1_35 (@Monomial.Proof.left aux1_35))))
            (@Monomial.Proof.rfl' aux1_6) aux1_37)))))))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from aux1_38), (show (aux1_42 : ℝ) = aux1_40 from aux1_44),
            (show (aux1_46 : ℝ) = aux1_48 from @Rules.compareEq true aux1_45 aux1_47 (@Rules.nat_pow p.m C)),
            (show (aux1_3 : ℝ) = aux1_50 from @Rules.compareEq true aux1_2 aux1_49 (@Rules.nat_pow p.B 3)),
            (show (aux1_51 : ℝ) = aux1_52 from @Rules.compareEq true aux1_13 aux1_12 aux1_20),
            (show (aux1_40 : ℝ) = (500 * aux1_53) from aux1_54.2.1), (show (aux1_48 : ℝ) = aux1_55
            from (((@Rules.pow_rules true (((↑p.m : ℝ) : ℝ)) C).2).2).1), (show (aux1_50 : ℝ) = (3 * aux1_53)
            from (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 3 rfl).2).2).1), (show (aux1_57 : ℝ) = aux1_56 from aux1_17.2.2.1),
            (show (aux1_58 : ℝ) = aux1_59 from @Rules.compareEq true aux1_22 aux1_23 aux1_25),
            (show (aux1_60 : ℝ) = aux1_61 from @Rules.compareEq true aux1_27 aux1_4 aux1_37),
            (show (aux1_56 : ℝ) = aux1_62 from @Monomial.Proof.dist aux1_63 aux1_64 aux1_65 aux1_56 aux1_62
            (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast (100 *
            (C + 1)) : ℝ) : ℝ)) aux1_56 aux1_66 (@Monomial.Proof.merge aux1_63 aux1_64 aux1_67 aux1_68 aux1_66 aux1_69 aux1_70
            (@Monomial.Proof.takeR aux1_64 aux1_67 1 aux1_67 aux1_71)) (@Monomial.Proof.merge aux1_64 aux1_63 aux1_68 aux1_67
            aux1_66 aux1_70 aux1_69 (@Monomial.Proof.takeL aux1_64 1 aux1_67 aux1_67 aux1_72))) aux1_73
            (@Rules.nat_mul 100 (C + 1))), (show (aux1_62 : ℝ) = (100 * aux1_74)
            from @Monomial.Proof.dist aux1_63 aux1_65 (100 * aux1_75) aux1_62 (100 * aux1_74) aux1_73
            (@Monomial.Proof.scale aux1_63 100 aux1_75 aux1_74 aux1_76) (@Rules.Scale.linear aux1_65 aux1_75 false 100 0
            (@Rules.Scale.left (((Nat.cast 100 : ℝ) : ℝ)) aux1_75 false 100 1 (@Rules.Scale.nat 100)))),
            (show (aux1_74 : ℝ) = (aux1_55 + aux1_77) from @Monomial.Proof.dist aux1_63 aux1_75 ((((↑C : ℝ) : ℝ)) +
            (((Nat.cast 1 : ℝ) : ℝ))) aux1_74 (aux1_55 + aux1_77) aux1_76 (@Monomial.Proof.add aux1_63 (((↑C : ℝ) : ℝ))
            (((Nat.cast 1 : ℝ) : ℝ)) aux1_55 aux1_77 (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) *
            (↑C : ℝ) : ℝ)) aux1_55 aux1_78 (@Monomial.Proof.merge aux1_63 (((↑C : ℝ) : ℝ)) aux1_67
            (((↑C : ℝ) * 1 : ℝ)) aux1_78 aux1_69 aux1_79 (@Monomial.Proof.takeR (((↑C : ℝ) : ℝ)) aux1_67 1 aux1_67 aux1_71))
            (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux1_63 (((↑C : ℝ) * 1 : ℝ)) aux1_67 aux1_78 aux1_79 aux1_69
            (@Monomial.Proof.takeL (((↑C : ℝ) : ℝ)) 1 aux1_67 aux1_67 aux1_72))) aux1_80) (@Rules.nat_add C 1)),
            (show (aux1_77 : ℝ) = aux1_63 from @Monomial.Proof.dist aux1_63 (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_77 aux1_63 aux1_80
            (@Monomial.Proof.join aux1_67 aux1_63 aux1_67 (@Monomial.Proof.merge aux1_63 1 aux1_67 1 aux1_67 aux1_69
            (@Monomial.Proof.rfl' 1) aux1_71) aux1_69) (@Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0
            (@Rules.Scale.nat 1))), (show (aux1_81 : ℝ) = (@Rules.L true 2) from aux1_82),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_83) from aux1_84), (show (aux1_87 : ℝ) = aux1_85 from aux1_89),
            (show (aux1_85 : ℝ) = ((6 * aux1_81) + aux1_90) from aux1_91), (show (aux1_90 : ℝ) = (6 * aux1_83) from aux1_92),
            (show (aux1_87 : ℝ) ≤ aux1_93 from aux1_96), (show (aux1_93 : ℝ) ≤ aux1_53 from aux1_99),
            (show (aux1_42 : ℝ) ≤ aux1_63 from aux1_102), (show (aux1_52 : ℝ) = (aux1_103 + aux1_58)
            from aux1_104.2.2.2.2.1 aux1_21), (show (aux1_103 : ℝ) ≤ aux1_46 from @liftLe true aux1_8 aux1_45
            (@Asym.natLe (Fintype.card X) (p.m ^ C) hX) (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_12 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_8 ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) aux1_22) (@RealTerm.le aux1_12 ((0 : ℝ))) aux1_104.1
            ((@Rules.nat_rules aux1_19).1)) aux1_21))), (show (((0 : ℝ)) : ℝ) ≤ aux1_55
            from (((((@Rules.mul_rules true (((↑C : ℝ) : ℝ)) aux1_63).2).2).2).2).1 ((@Rules.nat_rules C).1)
            (@RealTerm.weaken ((0 : ℝ)) aux1_63 (@chainSW ((0 : ℝ)) aux1_42 aux1_63 (@chainSW ((0 : ℝ)) aux1_40 aux1_42
            (show (((0 : ℝ)) : ℝ) < aux1_40 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_53
            from @chainSW ((0 : ℝ)) aux1_93 aux1_53 (@chainSW ((0 : ℝ)) aux1_87 aux1_93 (@chainSW ((0 : ℝ)) aux1_85 aux1_87
            (show (((0 : ℝ)) : ℝ) < aux1_85 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_81 from @chainSW ((0 : ℝ))
            (@Rules.L true 2) aux1_81 aux1_105 (@RealTerm.eqGe aux1_81 (@Rules.L true 2) aux1_82)),
            (show (((0 : ℝ)) : ℝ) ≤ aux1_90 from @RealTerm.weaken ((0 : ℝ)) aux1_90
            (show (((0 : ℝ)) : ℝ) < aux1_90 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_83 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux1_105), (show ((594 *
            (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_83) from aux1_84)]), (show (aux1_90 : ℝ) = (6 * aux1_83) from aux1_92)])),
            (show (aux1_85 : ℝ) = ((6 * aux1_81) + aux1_90) from aux1_91)])
            (@RealTerm.eqGe aux1_87 aux1_85 aux1_89)) aux1_96) aux1_99), (show (aux1_40 : ℝ) = (500 * aux1_53)
            from aux1_54.2.1)]) (@RealTerm.eqGe aux1_42 aux1_40 aux1_44)) aux1_102))),
            (show (aux1_59 : ℝ) = (aux1_106 + aux1_60) from aux1_107.2.2.2.2.1 (@RealTerm.notLe aux1_23 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_23 ((0 : ℝ))) aux1_11 ((0 : ℝ)) (((((((@Rules.mul_rules true aux1_8 aux1_23).2).2).2).2).2).1
            aux1_9) aux1_26))), (show (aux1_61 : ℝ) = (aux1_1 + aux1_53) from aux1_5.2.2.2.2.1 (@RealTerm.notLe aux1_4 ((0 : ℝ))
            (@revLe (@RealTerm.le aux1_4 ((0 : ℝ))) aux1_6 ((0 : ℝ)) (((((((@Rules.mul_rules true aux1_7 aux1_4).2).2).2).2).2).1
            ((((((@Rules.mul_rules true aux1_8 (((↑n : ℝ) : ℝ))).2).2).2).2).1 aux1_9 aux1_10))
            (@chainSW ((0 : ℝ)) aux1_11 aux1_6 aux1_26 (@RealTerm.eqLe aux1_11 aux1_6
            (@Monomial.Proof.dist aux1_7 aux1_27 aux1_4 aux1_11 aux1_6 (@Monomial.Proof.join (((Nat.cast (Fintype.card X) : ℝ) *
            (↑n : ℝ) * (Nat.cast (Fintype.card Bit * p.B) : ℝ) : ℝ)) aux1_11 aux1_28
            (@Monomial.Proof.merge aux1_7 aux1_27 aux1_29 aux1_30 aux1_28 (@Monomial.Proof.merge aux1_8 (((↑n : ℝ) : ℝ)) aux1_31
            (((↑n : ℝ) * 1 : ℝ)) aux1_29 aux1_32 aux1_33 (@Monomial.Proof.takeL aux1_8 1 (((↑n : ℝ) * 1 : ℝ)) (((↑n : ℝ) * 1 : ℝ))
            (@Monomial.Proof.left (((↑n : ℝ) * 1 : ℝ))))) aux1_34 (@Monomial.Proof.takeL aux1_8
            (((↑n : ℝ) * 1 : ℝ)) aux1_30 aux1_35 aux1_36)) (@Monomial.Proof.merge aux1_8 aux1_23 aux1_31 aux1_35 aux1_28 aux1_32
            (@Monomial.Proof.merge (((↑n : ℝ) : ℝ)) aux1_27 (((↑n : ℝ) * 1 : ℝ)) aux1_30 aux1_35 aux1_33 aux1_34 aux1_36)
            (@Monomial.Proof.takeL aux1_8 1 aux1_35 aux1_35 (@Monomial.Proof.left aux1_35))))
            (@Monomial.Proof.rfl' aux1_6) aux1_37)))))), (show (aux1_108 : ℝ) < aux1_51
            from @liftLt true aux1_14 aux1_13 aux1_18 aux1_109), (show (aux1_108 : ℝ) = (aux1_106 + aux1_57)
            from aux1_16.2.2.2.2.2.2.2.2.2.2.1 aux1_109)]))
  v_le k := by rw [hv]; exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.m : ℝ) ^ (100 * (C + 1)) : ℝ);
                            let aux1_1 : ℝ := @Rules.L true aux1_0;
                            let aux1_2 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 : ℝ);
                            let aux1_3 : ℝ := @Rules.L true aux1_2;
                            let aux1_4 := @Asym.realNLe aux1_2 aux1_0 premise1;
                            let aux1_5 := @Rules.pow_rules true (((↑p.m : ℝ) : ℝ)) (100 * (C + 1));
                            let aux1_6 : ℝ := ((↑p.m : ℝ) ^ C : ℝ);
                            let aux1_7 := ((@Rules.pow_rules true (((↑p.m : ℝ) : ℝ)) C).2).2;
                            let aux1_8 := (@Rules.nat_rules p.m).1;
                            let aux1_9 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
                            let aux1_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                            let aux1_11 := @Rules.Scale.nat 1000000;
                            let aux1_12 := @Rules.Scale.linear aux1_10 1 false 1000000 0 aux1_11;
                            let aux1_13 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                            let aux1_14 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
                            let aux1_15 := @Rules.Scale.linear aux1_9 (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_14;
                            let aux1_16 := ((Params.lower p).2).2;
                            let aux1_17 := show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [
                                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_10 : ℝ) = (1000000 * 1) from aux1_12)];
                            let aux1_18 := @chainSW ((0 : ℝ)) aux1_10 (((↑p.q : ℝ) : ℝ)) aux1_17 aux1_13;
                            let aux1_19 := show (((0 : ℝ)) : ℝ) < aux1_9 from by linarith only [
                                (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_18),
                                (show (aux1_9 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_15)];
                            let aux1_20 := @chainSW ((0 : ℝ)) aux1_9 p.M aux1_19 aux1_16.2;
                            let aux1_21 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                            let aux1_22 : ℝ := @Rules.L true aux1_21;
                            let aux1_23 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                            let aux1_24 : ℝ := @Rules.L true aux1_23;
                            let aux1_25 := @Rules.nat_pow p.B 500;
                            let aux1_26 : ℝ := @Rules.L true aux1_6;
                            let aux1_27 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) : ℝ);
                            let aux1_28 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) : ℝ);
                            let aux1_29 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
                            let aux1_30 : ℝ := @Rules.L true aux1_29;
                            let aux1_31 := ((@Rules.npowLit true aux1_29 40 rfl).2).2;
                            let aux1_32 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                            let aux1_33 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
                            let aux1_34 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * ((Nat.cast 100 : ℝ) * (Nat.cast
                                (C + 1) : ℝ)) : ℝ);
                            let aux1_35 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                            let aux1_36 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) : ℝ);
                            let aux1_37 : ℝ := ((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
                            let aux1_38 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * (Transcendence.Arith.Scl.Rules.L true
                                (↑p.m : ℝ) * 1) : ℝ);
                            let aux1_39 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1 : ℝ);
                            let aux1_40 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * 1 : ℝ);
                            let aux1_41 := @Monomial.Proof.single aux1_35;
                            let aux1_42 := @Monomial.Proof.single aux1_36;
                            let aux1_43 := @Monomial.Proof.right aux1_39;
                            let aux1_44 := @Monomial.Proof.left aux1_39;
                            let aux1_45 := @Monomial.Proof.rfl' aux1_34;
                            let aux1_46 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
                            let aux1_47 : ℝ := ((Nat.cast (C + 1) : ℝ) : ℝ);
                            let aux1_48 := @Monomial.Proof.rfl' aux1_46;
                            let aux1_49 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast 1 : ℝ) : ℝ);
                            let aux1_50 : ℝ := ((↑C : ℝ) * (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1) : ℝ);
                            let aux1_51 := @Monomial.Proof.single (((↑C : ℝ) : ℝ));
                            let aux1_52 := @Monomial.Proof.rfl' aux1_49;
                            let aux1_53 : ℝ := @Rules.Scale.K true 2 1;
                            let aux1_54 : ℝ := @Rules.Scale.K true 5 1;
                            let aux1_55 : ℝ := @Rules.Scale.K true 1000000 1;
                            let aux1_56 : ℝ := @Rules.L true aux1_10;
                            let aux1_57 : ℝ := @Rules.Scale.K true 15625 1;
                            let aux1_58 : ℝ := @Rules.Scale.K true 125 1;
                            let aux1_59 : ℝ := @Rules.Scale.K true 1000 1;
                            let aux1_60 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                            let aux1_61 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                            let aux1_62 : ℝ := @Rules.L true aux1_9;
                            let aux1_63 := ((((@Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M).2).2).2).2;
                            show False from by linarith only [(show (aux1_1 : ℝ) < aux1_3
                                from @liftLt true aux1_0 aux1_2 aux1_4 (aux1_5.2.1 (@RealTerm.notLe (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))
                                (@revEq (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_6 ((0 : ℝ)) (@skipGuard
                                (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.lt ((0 : ℝ)) (((↑C : ℝ) : ℝ)))
                                (@RealTerm.eq aux1_6 ((0 : ℝ))) (aux1_7.2.2 aux1_8) (@RealTerm.notLe (((↑C : ℝ) : ℝ)) ((0 : ℝ))
                                (@revEq (@RealTerm.le (((↑C : ℝ) : ℝ)) ((0 : ℝ))) aux1_6 1 aux1_7.2.1
                                (show (1 : ℝ) < aux1_6 from by linarith only [(show ((1000000000 * 1) : ℝ) ≤ aux1_6
                                from @chainWW (1000000000 * 1) p.M aux1_6 (@chainWW (1000000000 * 1) aux1_9 p.M
                                (show ((1000000000 * 1) : ℝ) ≤ aux1_9 from by linarith only [
                                (show ((1000000 * 1) : ℝ) ≤ (((↑p.q : ℝ) : ℝ))
                                from @chainWW (1000000 * 1) aux1_10 (((↑p.q : ℝ) : ℝ))
                                (@RealTerm.eqGe aux1_10 (1000000 * 1) aux1_12) aux1_13),
                                (show (aux1_9 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_15)]) aux1_16.2) hM),
                                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))))
                                (@chainSW ((0 : ℝ)) p.M aux1_6 aux1_20 hM))))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                (show (aux1_24 : ℝ) = aux1_22 from @Rules.compareEq true aux1_23 aux1_21 aux1_25),
                                (show (aux1_26 : ℝ) = aux1_27 from aux1_7.1), (show (aux1_1 : ℝ) = aux1_28 from aux1_5.2.2.1),
                                (show (aux1_3 : ℝ) = (40 * aux1_30) from aux1_31.1),
                                (show (aux1_22 : ℝ) = (500 * aux1_32) from aux1_33.2.1),
                                (show (aux1_28 : ℝ) = aux1_34 from @Monomial.Proof.dist aux1_35 aux1_36 aux1_37 aux1_28 aux1_34
                                (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast (100 *
                                (C + 1)) : ℝ) : ℝ)) aux1_28 aux1_38 (@Monomial.Proof.merge aux1_35 aux1_36 aux1_39 aux1_40 aux1_38
                                aux1_41 aux1_42 (@Monomial.Proof.takeR aux1_36 aux1_39 1 aux1_39 aux1_43))
                                (@Monomial.Proof.merge aux1_36 aux1_35 aux1_40 aux1_39 aux1_38 aux1_42 aux1_41
                                (@Monomial.Proof.takeL aux1_36 1 aux1_39 aux1_39 aux1_44))) aux1_45 (@Rules.nat_mul 100 (C + 1))),
                                (show (aux1_34 : ℝ) = (100 * aux1_46) from @Monomial.Proof.dist aux1_35 aux1_37
                                (100 * aux1_47) aux1_34 (100 * aux1_46) aux1_45
                                (@Monomial.Proof.scale aux1_35 100 aux1_47 aux1_46 aux1_48)
                                (@Rules.Scale.linear aux1_37 aux1_47 false 100 0
                                (@Rules.Scale.left (((Nat.cast 100 : ℝ) : ℝ)) aux1_47 false 100 1 (@Rules.Scale.nat 100)))),
                                (show (aux1_46 : ℝ) = (aux1_27 + aux1_49) from @Monomial.Proof.dist aux1_35 aux1_47
                                ((((↑C : ℝ) : ℝ)) + (((Nat.cast 1 : ℝ) : ℝ))) aux1_46 (aux1_27 + aux1_49) aux1_48
                                (@Monomial.Proof.add aux1_35 (((↑C : ℝ) : ℝ)) (((Nat.cast 1 : ℝ) : ℝ)) aux1_27 aux1_49
                                (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) *
                                (↑C : ℝ) : ℝ)) aux1_27 aux1_50 (@Monomial.Proof.merge aux1_35 (((↑C : ℝ) : ℝ)) aux1_39
                                (((↑C : ℝ) * 1 : ℝ)) aux1_50 aux1_41 aux1_51
                                (@Monomial.Proof.takeR (((↑C : ℝ) : ℝ)) aux1_39 1 aux1_39 aux1_43))
                                (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux1_35
                                (((↑C : ℝ) * 1 : ℝ)) aux1_39 aux1_50 aux1_51 aux1_41
                                (@Monomial.Proof.takeL (((↑C : ℝ) : ℝ)) 1 aux1_39 aux1_39 aux1_44))) aux1_52)
                                (@Rules.nat_add C 1)), (show (aux1_49 : ℝ) = aux1_35
                                from @Monomial.Proof.dist aux1_35 (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_49 aux1_35 aux1_52
                                (@Monomial.Proof.join aux1_39 aux1_35 aux1_39
                                (@Monomial.Proof.merge aux1_35 1 aux1_39 1 aux1_39 aux1_41
                                (@Monomial.Proof.rfl' 1) aux1_43) aux1_41) (@Rules.Scale.linear
                                (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1))),
                                (show (aux1_53 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_54) from
                                (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                (show (aux1_56 : ℝ) = aux1_55 from @Rules.Scale.liftUnit true aux1_10 false 1000000 1 aux1_11),
                                (show (aux1_55 : ℝ) = ((6 * aux1_53) + aux1_57)
                                from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                                (show (aux1_59 : ℝ) = ((3 * aux1_53) + aux1_58)
                                from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
                                (show (aux1_57 : ℝ) = (6 * aux1_54) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                                (show (aux1_58 : ℝ) = (3 * aux1_54) from @Rules.Scale.Kpower true 125 3 5 rfl),
                                (show (aux1_56 : ℝ) ≤ aux1_60 from @liftLe true aux1_10 (((↑p.q : ℝ) : ℝ)) aux1_13 aux1_17),
                                (show (aux1_60 : ℝ) ≤ aux1_32 from @liftLe true (((↑p.q : ℝ) : ℝ))
                                (((↑p.B : ℝ) : ℝ)) aux1_61 aux1_18), (show (aux1_62 : ℝ) ≤
                                (@Rules.L true p.M) from @liftLe true aux1_9 p.M aux1_16.2 aux1_19),
                                (show (aux1_62 : ℝ) = (aux1_60 + aux1_59) from
                                (@Rules.Scale.lift true aux1_9 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_14 rfl).1 aux1_18),
                                (show ((@Rules.L true p.M) : ℝ) ≤ aux1_26 from @liftLe true p.M aux1_6 hM aux1_20),
                                (show (aux1_30 : ℝ) = (aux1_35 + (@Rules.L true p.M)) from aux1_63.2.2.2.2.2.2.1
                                (@RealTerm.notLe aux1_29 ((0 : ℝ)) (@revEq (@RealTerm.le aux1_29 ((0 : ℝ))) aux1_2 ((0 : ℝ))
                                (aux1_31.2 (aux1_63.1 aux1_8 (@chainWW ((0 : ℝ)) aux1_9 p.M
                                (show (((0 : ℝ)) : ℝ) ≤ aux1_9 from by linarith only [
                                (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from (@Rules.nat_rules p.q).1),
                                (show (aux1_9 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_15)]) aux1_16.2)))
                                (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (aux1_5.1 aux1_8) aux1_4)))),
                                (show (aux1_24 : ℝ) ≤ aux1_35 from @liftLe true aux1_23 (((↑p.m : ℝ) : ℝ))
                                (@Asym.natLe (p.B ^ 500) p.m aux1_16.1) (@chainSW ((0 : ℝ)) aux1_21 aux1_23 (aux1_33.1
                                (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_18 aux1_61))
                                (@RealTerm.eqGe aux1_23 aux1_21 aux1_25)))]))
  inv_s_le k := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑u : ℝ) : ℝ));
                       let aux1_1 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                       let aux1_2 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 3 * (↑u : ℝ) : ℝ);
                       let aux1_3 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 3 : ℝ);
                       let aux1_4 := (((((@Rules.mul_rules true aux1_3 (((↑u : ℝ) : ℝ))).2).2).2).2).2;
                       let aux1_5 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
                       let aux1_6 := ((((@Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) aux1_5).2).2).2).2;
                       let aux1_7 := (@Rules.nat_rules p.m).1;
                       let aux1_8 := @Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 3 rfl;
                       let aux1_9 : ℝ := ((↑p.m : ℝ) ^ (100 * (C + 1)) : ℝ);
                       let aux1_10 := @Rules.pow_rules true (((↑p.m : ℝ) : ℝ)) (100 * (C + 1));
                       let aux1_11 := @Asym.realNLe ((L k).s⁻¹) aux1_9 premise1;
                       let aux1_12 := @chainWS ((0 : ℝ)) aux1_9 ((L k).s⁻¹) (aux1_10.1 aux1_7) aux1_11;
                       let aux1_13 := @chainSW ((0 : ℝ)) ((L k).s⁻¹) aux1_2 aux1_12 (hs k);
                       let aux1_14 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                       let aux1_15 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                       let aux1_16 : ℝ := @Rules.L true aux1_15;
                       let aux1_17 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                       let aux1_18 : ℝ := @Rules.L true aux1_17;
                       let aux1_19 := @Rules.nat_pow p.B 500;
                       let aux1_20 := @Rules.compareEq true aux1_17 aux1_15 aux1_19;
                       let aux1_21 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) : ℝ);
                       let aux1_22 : ℝ := @Rules.L true aux1_9;
                       let aux1_23 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                       let aux1_24 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
                       let aux1_25 : ℝ := @Rules.L true aux1_5;
                       let aux1_26 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * ((Nat.cast 100 : ℝ) * (Nat.cast
                           (C + 1) : ℝ)) : ℝ);
                       let aux1_27 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) : ℝ);
                       let aux1_28 : ℝ := ((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
                       let aux1_29 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1) : ℝ);
                       let aux1_30 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * 1 : ℝ);
                       let aux1_31 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * 1 : ℝ);
                       let aux1_32 := @Monomial.Proof.single aux1_1;
                       let aux1_33 := @Monomial.Proof.single aux1_27;
                       let aux1_34 := @Monomial.Proof.right aux1_30;
                       let aux1_35 := @Monomial.Proof.rfl' aux1_26;
                       let aux1_36 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
                       let aux1_37 : ℝ := ((Nat.cast (C + 1) : ℝ) : ℝ);
                       let aux1_38 := @Monomial.Proof.rfl' aux1_36;
                       let aux1_39 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (↑C : ℝ) : ℝ);
                       let aux1_40 : ℝ := (Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast 1 : ℝ) : ℝ);
                       let aux1_41 := @Monomial.Proof.rfl' aux1_40;
                       let aux1_42 : ℝ := @Rules.Scale.K true 2 1;
                       let aux1_43 := @Rules.Scale.K2 true;
                       let aux1_44 : ℝ := @Rules.Scale.K true 5 1;
                       let aux1_45 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
                       let aux1_46 : ℝ := @Rules.Scale.K true 1000000 1;
                       let aux1_47 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                       let aux1_48 : ℝ := @Rules.L true aux1_47;
                       let aux1_49 := @Rules.Scale.nat 1000000;
                       let aux1_50 := @Rules.Scale.liftUnit true aux1_47 false 1000000 1 aux1_49;
                       let aux1_51 : ℝ := @Rules.Scale.K true 15625 1;
                       let aux1_52 := @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl;
                       let aux1_53 := @Rules.Scale.Kpower true 15625 6 5 rfl;
                       let aux1_54 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                       let aux1_55 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                       let aux1_56 := show (((0 : ℝ)) : ℝ) < aux1_47 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show (aux1_47 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_47 1 false 1000000 0 aux1_49)];
                       let aux1_57 := @liftLe true aux1_47 (((↑p.q : ℝ) : ℝ)) aux1_55 aux1_56;
                       let aux1_58 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                       let aux1_59 := @chainSW ((0 : ℝ)) aux1_47 (((↑p.q : ℝ) : ℝ)) aux1_56 aux1_55;
                       let aux1_60 := @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_58 aux1_59;
                       let aux1_61 : ℝ := @Rules.L true ((L k).s⁻¹);
                       let aux1_62 : ℝ := @Rules.L true aux1_2;
                       let aux1_63 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
                       let aux1_64 := @chainSW ((0 : ℝ)) aux1_15 aux1_17 (aux1_24.1
                           (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_59 aux1_58))
                           (@RealTerm.eqGe aux1_17 aux1_15 aux1_19);
                       let aux1_65 := @liftLe true aux1_17 (((↑p.m : ℝ) : ℝ)) aux1_63 aux1_64;
                       let aux1_66 : ℝ := @Rules.L true aux1_3;
                       let aux1_67 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe
                           (@Rules.L true 2) 1 aux1_14);
                       show False from by linarith only [(show (aux1_0 : ℝ) ≤ aux1_1
                           from @liftLe true (((↑u : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) (@Asym.natLe u p.m hu')
                           (@RealTerm.notLe (((↑u : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                           (@RealTerm.le (((↑u : ℝ) : ℝ)) ((0 : ℝ))) aux1_2 ((0 : ℝ)) (aux1_4.1 (aux1_6.1 aux1_7 (aux1_8.1
                           ((@Rules.nat_rules p.B).1)))) aux1_13))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show ((@Rules.L true 2) : ℝ) = 1 from aux1_14), (show (aux1_18 : ℝ) = aux1_16 from aux1_20),
                           (show (aux1_22 : ℝ) = aux1_21 from aux1_10.2.2.1),
                           (show (aux1_16 : ℝ) = (500 * aux1_23) from aux1_24.2.1),
                           (show (aux1_25 : ℝ) = (3 * aux1_23) from aux1_8.2.2.1),
                           (show (aux1_21 : ℝ) = aux1_26 from @Monomial.Proof.dist aux1_1 aux1_27 aux1_28 aux1_21 aux1_26
                           (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) * (Nat.cast (100 *
                           (C + 1)) : ℝ) : ℝ)) aux1_21 aux1_29 (@Monomial.Proof.merge aux1_1 aux1_27 aux1_30 aux1_31 aux1_29
                           aux1_32 aux1_33 (@Monomial.Proof.takeR aux1_27 aux1_30 1 aux1_30 aux1_34))
                           (@Monomial.Proof.merge aux1_27 aux1_1 aux1_31 aux1_30 aux1_29 aux1_33 aux1_32
                           (@Monomial.Proof.takeL aux1_27 1 aux1_30 aux1_30 (@Monomial.Proof.left aux1_30)))) aux1_35
                           (@Rules.nat_mul 100 (C + 1))), (show (aux1_26 : ℝ) = (100 * aux1_36)
                           from @Monomial.Proof.dist aux1_1 aux1_28 (100 * aux1_37) aux1_26 (100 * aux1_36) aux1_35
                           (@Monomial.Proof.scale aux1_1 100 aux1_37 aux1_36 aux1_38)
                           (@Rules.Scale.linear aux1_28 aux1_37 false 100 0
                           (@Rules.Scale.left (((Nat.cast 100 : ℝ) : ℝ)) aux1_37 false 100 1 (@Rules.Scale.nat 100)))),
                           (show (aux1_36 : ℝ) = (aux1_39 + aux1_40) from @Monomial.Proof.dist aux1_1 aux1_37 ((((↑C : ℝ) : ℝ)) +
                           (((Nat.cast 1 : ℝ) : ℝ))) aux1_36 (aux1_39 + aux1_40) aux1_38
                           (@Monomial.Proof.add aux1_1 (((↑C : ℝ) : ℝ)) (((Nat.cast 1 : ℝ) : ℝ)) aux1_39 aux1_40
                           (@Monomial.Proof.rfl' aux1_39) aux1_41) (@Rules.nat_add C 1)),
                           (show (aux1_40 : ℝ) = aux1_1 from @Monomial.Proof.dist aux1_1
                           (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_40 aux1_1 aux1_41 (@Monomial.Proof.join aux1_30 aux1_1 aux1_30
                           (@Monomial.Proof.merge aux1_1 1 aux1_30 1 aux1_30 aux1_32 (@Monomial.Proof.rfl' 1) aux1_34) aux1_32)
                           (@Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1))),
                           (show (aux1_42 : ℝ) = (@Rules.L true 2) from aux1_43),
                           (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_44) from aux1_45),
                           (show (aux1_48 : ℝ) = aux1_46 from aux1_50), (show (aux1_46 : ℝ) = ((6 * aux1_42) + aux1_51)
                           from aux1_52), (show (aux1_51 : ℝ) = (6 * aux1_44) from aux1_53),
                           (show (aux1_48 : ℝ) ≤ aux1_54 from aux1_57), (show (aux1_54 : ℝ) ≤ aux1_23 from aux1_60),
                           (show (aux1_61 : ℝ) ≤ aux1_62 from @liftLe true ((L k).s⁻¹) aux1_2 (hs k) aux1_12),
                           (show (aux1_18 : ℝ) ≤ aux1_1 from aux1_65), (show (aux1_62 : ℝ) = (aux1_66 + aux1_0)
                           from aux1_4.2.2.2.2.2.1 aux1_13), (show (aux1_66 : ℝ) = (aux1_1 + aux1_25) from aux1_6.2.2.2.2.2.2.1
                           (@RealTerm.notLe aux1_3 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_3 ((0 : ℝ))) aux1_2 ((0 : ℝ)) (@skipGuard
                           (@RealTerm.le aux1_3 ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) (((↑u : ℝ) : ℝ)))
                           (@RealTerm.le aux1_2 ((0 : ℝ))) aux1_4.2.1 ((@Rules.nat_rules u).1)) aux1_13))),
                           (show (aux1_22 : ℝ) < aux1_61 from @liftLt true aux1_9 ((L k).s⁻¹) aux1_11 (aux1_10.2.1
                           (@chainSW ((0 : ℝ)) aux1_17 (((↑p.m : ℝ) : ℝ)) aux1_64 aux1_63))),
                           (show (((0 : ℝ)) : ℝ) ≤ aux1_39 from (((((@Rules.mul_rules true aux1_1 (((↑C : ℝ) : ℝ))).2).2).2).2).1
                           (@RealTerm.weaken ((0 : ℝ)) aux1_1 (@chainSW ((0 : ℝ)) aux1_18 aux1_1
                           (@chainSW ((0 : ℝ)) aux1_16 aux1_18 (show (((0 : ℝ)) : ℝ) < aux1_16 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < aux1_23 from @chainSW ((0 : ℝ)) aux1_54 aux1_23
                           (@chainSW ((0 : ℝ)) aux1_48 aux1_54 (@chainSW ((0 : ℝ)) aux1_46 aux1_48
                           (show (((0 : ℝ)) : ℝ) < aux1_46 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < aux1_42 from @chainSW ((0 : ℝ)) (@Rules.L true 2) aux1_42 aux1_67
                           (@RealTerm.eqGe aux1_42 (@Rules.L true 2) aux1_43)),
                           (show (((0 : ℝ)) : ℝ) ≤ aux1_51 from @RealTerm.weaken ((0 : ℝ)) aux1_51
                           (show (((0 : ℝ)) : ℝ) < aux1_51 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < aux1_44 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux1_67),
                           (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_44) from aux1_45)]),
                           (show (aux1_51 : ℝ) = (6 * aux1_44) from aux1_53)])),
                           (show (aux1_46 : ℝ) = ((6 * aux1_42) + aux1_51) from aux1_52)])
                           (@RealTerm.eqGe aux1_48 aux1_46 aux1_50)) aux1_57) aux1_60),
                           (show (aux1_16 : ℝ) = (500 * aux1_23) from aux1_24.2.1)])
                           (@RealTerm.eqGe aux1_18 aux1_16 aux1_20)) aux1_65)) ((@Rules.nat_rules C).1))]))
  card_S_le k := by rw [hS]; exact (Classical.byContradiction (fun premise1
      => let aux1_0 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑p.m : ℝ) : ℝ);
                              let aux1_1 : ℝ := ((↑p.m : ℝ) ^ (100 * (C + 1)) : ℝ);
                              let aux1_2 : ℝ := @Rules.L true aux1_1;
                              let aux1_3 := (@Rules.pow_rules true (((↑p.m : ℝ) : ℝ)) (100 * (C + 1))).2;
                              let aux1_4 : ℝ := @Rules.L true (((Nat.cast 1 : ℝ) : ℝ));
                              let aux1_5 := @Asym.realNLe (((Nat.cast 1 : ℝ) : ℝ)) aux1_1 premise1;
                              let aux1_6 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                              let aux1_7 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                              let aux1_8 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
                              let aux1_9 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_10 := @Rules.Scale.nat 1000000;
                              let aux1_11 := show (((0 : ℝ)) : ℝ) < aux1_9 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_9 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_9 1 false 1000000 0 aux1_10)];
                              let aux1_12 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux1_13 := @chainSW ((0 : ℝ)) aux1_9 (((↑p.q : ℝ) : ℝ)) aux1_11 aux1_12;
                              let aux1_14 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux1_15 := @Rules.nat_pow p.B 500;
                              let aux1_16 := @chainSW ((0 : ℝ)) aux1_7 aux1_6 (aux1_8.1
                                  (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_13 aux1_14))
                                  (@RealTerm.eqGe aux1_6 aux1_7 aux1_15);
                              let aux1_17 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
                              let aux1_18 := @Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
                              let aux1_19 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) : ℝ);
                              let aux1_20 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                              let aux1_21 : ℝ := @Rules.L true aux1_6;
                              let aux1_22 : ℝ := @Rules.L true aux1_7;
                              let aux1_23 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                              let aux1_24 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                              let aux1_25 : ℝ := @Rules.L true aux1_9;
                              let aux1_26 : ℝ := @Rules.Scale.K true 1000000 1;
                              let aux1_27 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_28 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo));
                              let aux1_29 : ℝ := @Rules.Scale.K true 15625 1;
                              let aux1_30 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < ((0 : ℝ))
                                  from @chainWS aux1_0 aux1_2 ((0 : ℝ)) (@RealTerm.eqGe aux1_2 aux1_0 aux1_3.2.1)
                                  (@chainSW aux1_2 aux1_4 ((0 : ℝ)) (@liftLt true aux1_1 (((Nat.cast 1 : ℝ) : ℝ)) aux1_5 (aux1_3.1
                                  (@chainSW ((0 : ℝ)) aux1_6 (((↑p.m : ℝ) : ℝ)) aux1_16 aux1_17))) (@chainWW aux1_4
                                  (@Rules.L true 1) ((0 : ℝ)) (@RealTerm.eqLe aux1_4 (@Rules.L true 1)
                                  (@Rules.compareEq true (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_18)) (@RealTerm.eqLe
                                  (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true))))),
                                  (show (((0 : ℝ)) : ℝ) < aux1_0 from (@Rules.mul_rules true aux1_19 aux1_20).1
                                  (@RealTerm.notLe aux1_19 ((0 : ℝ)) (@revEq'
                                  (@RealTerm.le aux1_19 ((0 : ℝ))) aux1_1 1 aux1_3.2.2.1
                                  (@chainSW aux1_1 (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_5
                                  (@RealTerm.eqLe (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_18)))) (@chainSW ((0 : ℝ)) aux1_21 aux1_20
                                  (@chainSW ((0 : ℝ)) aux1_22 aux1_21 (show (((0 : ℝ)) : ℝ) < aux1_22 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_23 from @chainSW ((0 : ℝ)) aux1_24 aux1_23
                                  (@chainSW ((0 : ℝ)) aux1_25 aux1_24 (@chainSW ((0 : ℝ)) aux1_26 aux1_25
                                  (show (((0 : ℝ)) : ℝ) < aux1_26 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_27 from @chainSW ((0 : ℝ)) (@Rules.L true 2) aux1_27 aux1_28
                                  (@RealTerm.eqGe aux1_27 (@Rules.L true 2) (@Rules.Scale.K2 true))),
                                  (show (((0 : ℝ)) : ℝ) ≤ aux1_29 from @RealTerm.weaken ((0 : ℝ)) aux1_29
                                  (show (((0 : ℝ)) : ℝ) < aux1_29 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_30 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux1_28),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_30) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                                  (show (aux1_29 : ℝ) = (6 * aux1_30) from @Rules.Scale.Kpower true 15625 6 5 rfl)])),
                                  (show (aux1_26 : ℝ) = ((6 * aux1_27) + aux1_29)
                                  from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl)]) (@RealTerm.eqGe aux1_25 aux1_26
                                  (@Rules.Scale.liftUnit true aux1_9 false 1000000 1 aux1_10)))
                                  (@liftLe true aux1_9 (((↑p.q : ℝ) : ℝ)) aux1_12 aux1_11))
                                  (@liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_14 aux1_13)),
                                  (show (aux1_22 : ℝ) = (500 * aux1_23) from aux1_8.2.1)]) (@RealTerm.eqGe aux1_21 aux1_22
                                  (@Rules.compareEq true aux1_6 aux1_7 aux1_15)))
                                  (@liftLe true aux1_6 (((↑p.m : ℝ) : ℝ)) aux1_17 aux1_16)))]))

end Bits.Build
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

end
