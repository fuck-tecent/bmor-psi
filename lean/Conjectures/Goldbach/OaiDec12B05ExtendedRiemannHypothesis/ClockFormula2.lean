import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockUpgrade

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Merge.lean -/
section

/- # Merging the corrected packets

Given corrections for every lane of every packet, we form the output signal. We need
to scramble (label-dependent lane permutation) just as for the original packets.

* Widths don't depend on the number of lanes. There is enough slack for summing over packets.
* The knowledge assertion at profile positive-part-of-horizontal is preserved
  under scrambling because the controlling permutation is held far away.
* For tags, the corrected packets pass tag m around horizontal frequency 1 (the
  `ClockHoriz` band). This allows for a small shift induced by the control signal,
  so we still get tag m at horizontal frequency 1.

Thus these outputs work in a full digit (assuming remaining inputs like price controls). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}

/- ### Scrambling -/

section

variable {π : E → Equiv.Perm (Fin n)}

/- If X + Y = Z on momenta and the output horizontal is near 1, either
X pairs high with one of our two distant sites, or Y is in the clock band.
First pass a closed condition to the limit. -/
private lemma trichotomy_aux {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (↑(1 : ℝ) ≤ X.coord ((1000 : ℝ) • axis) ∨ ↑(1 : ℝ) ≤ X.coord ((-1000 : ℝ) • axis)) ∨ Y.ClockHoriz ∨
      (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s) := by
  refine h.induction (p := fun X Y Z =>
    (↑(1 : ℝ) ≤ X.coord ((1000 : ℝ) • axis) ∨ ↑(1 : ℝ) ≤ X.coord ((-1000 : ℝ) • axis)) ∨
    Y.ClockHoriz ∨ (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s)) ?_ ?_
  all_goals unfold Momentum.ClockHoriz
  · simp only [Set.ofPred_or, Set.ofPred_and]
    exact ((isClosed_le continuous_const ((Momentum.continuous_coord _).comp continuous_fst)).union
      (isClosed_le continuous_const ((Momentum.continuous_coord _).comp continuous_fst))).union
      (((isClosed_le continuous_const (Momentum.continuous_s.comp
        (continuous_fst.comp continuous_snd))).inter (isClosed_le
          (Momentum.continuous_s.comp (continuous_fst.comp continuous_snd)) continuous_const)).union
        ((isClosed_le (Momentum.continuous_s.comp (continuous_snd.comp continuous_snd))
          continuous_const).union (isClosed_le continuous_const
            (Momentum.continuous_s.comp (continuous_snd.comp continuous_snd)))))
  · intro x y
    rw [Momentum.of_s, Momentum.of_s]
    simp only [Momentum.of_coord, real_inner_smul_left, axis_inner,
      PiLp.add_apply, EReal.coe_le_coe_iff]
    refine or_iff_not_imp_left.mpr fun hX => or_iff_not_imp_right.mpr fun hZ => ?_
    push Not at hX hZ
    constructor <;> linarith

private lemma pass_scramble {m : ℕ} {k : Type} [Field k] {A : SpectralAlgebra k m}
    {t : CoreTest K A E} (ht : t.Available V)
    (hpos : V.center.Holds ((1000 : ℝ) • axis) π) (hneg : V.center.Holds ((-1000 : ℝ) • axis) π)
    (x : Sig n E (𝓞 K))
    (hx : ∀ j (P : Momentum), P.ClockHoriz → A.Pass m (t.eval (x j)) P)
    (i : Fin n) {Z : Momentum} (hz : Z.s = 1) :
    A.Pass m (t.eval (scramble π x i)) Z := by
  rw [scramble_apply_eq_sum, map_sum]
  refine A.pass_sum fun j _ => ?_
  rw [map_mul]
  intro hfail
  obtain ⟨X, hX, Y, hY, h, _⟩ := A.spec_mul hfail
  have not_high (u : Plane) (hπ : V.center.Holds u π) (hu : ↑(1 : ℝ) ≤ X.coord u) :
      False :=
    have he : V.center.Holds u (permEntry (𝓞 K) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    ht.pass he (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu) hX
  rcases trichotomy_aux h with (high | high) | hY' | bad
  · exact not_high _ hpos high
  · exact not_high _ hneg high
  · exact hx _ _ hY' hY
  · rw [hz, ← EReal.coe_one] at bad
    simp only [EReal.coe_le_coe_iff] at bad
    norm_num at bad

private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds ((1000 : ℝ) • axis) π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  rw [scramble_apply_eq_sum]
  refine View.Knows.sum (fun j _ => ?_)
  have he : V.center.Holds ((1000 : ℝ) • axis) (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).mul (hx j) ?_
  intro P Q
  rw [real_inner_smul_left, axis_inner, PiLp.add_apply]
  grind

end

/- ### Merge -/

variable {sa : ScaleParams} {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {s : Scale Q.q sa} {C : ℕ} {F : Profile}

/- Merge the corrected packets to make a full digit. This is applied in the final
state, so all the data (including seed bank) should already be pulled to that state.
Price controls (birth and standalone saturation) and properties of the lows are
checked separately. -/
theorem merge [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) / d.R))
    (sat : Saturation Q J (D C) d F (V.withLows lows) o) :
    ∃ z, FullDigit Q H J (D C) d F V lows o z := by
  let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
  let z (i : Fin n) := Q.β d.j • o i - total i
  refine ⟨z, low, ?_, ?_, birth, ?_, sat⟩
  · intro i e
    rw [ite_eq_right hd, one_mul]
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    have nonneg := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [max_eq_left (by linarith only [nonneg, Q.C_pos])]
    linarith only [sz.margin d]
  · intro k _ A t ht i P _ hs
    have hz : z i = ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) i := by
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [hz, map_sum]
    exact A.pass_sum fun a _ =>
      pass_scramble ht.available (valid.perm_pos a) (valid.perm_neg a) _
        (fun j => (hc a j).tag t ht) i (by rw [Momentum.of_s, hs, EReal.coe_one])
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red s.N ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s := Finset.univ) (fun a _ => perm a)
    refine (known.neg.weaken hF.le).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Pi.neg_apply, Finset.sum_apply, Function.comp_apply, map_neg, map_sum]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Assemble.lean (part 2) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window Series
variable (p : Setup)

set_option maxRecDepth 10000 in
private theorem mass_bound :
    (((p.base ^ (7 * rounds p + 13)) ^ (total p).deg : ℕ) : ℝ) ≤
      Real.exp (p.m * (p.B : ℝ) ^ 30) := by
  change ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ) ≤ _
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) : ℝ);
      let aux1_1 : ℝ := @Rules.L false aux1_0;
      let aux1_2 : ℝ := @Rules.L false aux1_1;
      let aux1_3 : ℝ := ((↑p.B : ℝ) ^ 16 : ℝ);
      let aux1_4 : ℝ := @Rules.L false aux1_3;
      let aux1_5 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^
          (7 * rounds p + 13)) : ℝ) : ℝ);
      let aux1_6 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
      let aux1_7 : ℕ := 2 * (4 * p.m * p.B);
      let aux1_8 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) ^ (2 * (4 * p.m * p.B)) : ℝ);
      let aux1_9 : ℝ := @Rules.L false aux1_8;
      let aux1_10 : ℝ := ((Nat.cast ((p.base ^ (7 * rounds p + 13)) ^ (2 * (4 * p.m * p.B))) : ℝ) : ℝ);
      let aux1_11 : ℝ := @Rules.L false aux1_10;
      let aux1_12 : ℝ := (Real.exp ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 30) : ℝ);
      let aux1_13 : ℝ := @Rules.L false aux1_12;
      let aux1_14 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 30 : ℝ);
      let aux1_15 : ℝ := ((↑p.B : ℝ) ^ 30 : ℝ);
      let aux1_16 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux1_15;
      let aux1_17 := @Rules.exp_false aux1_14;
      let aux1_18 := @liftLt false aux1_12 aux1_10 (@Asym.realNLe aux1_10 aux1_12 premise1) aux1_17.1;
      let aux1_19 := @Rules.compareEq false aux1_10 aux1_8 (@Rules.nat_pow (p.base ^ (7 * rounds p + 13)) aux1_7);
      let aux1_20 := (((@Rules.pow_rules false aux1_0 aux1_7).2).2).1;
      let aux1_21 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 16) : ℝ);
      let aux1_22 : ℝ := @Rules.L false aux1_21;
      let aux1_23 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) : ℝ);
      let aux1_24 : ℝ := ((↑p.base : ℝ) : ℝ);
      let aux1_25 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux1_26 : ℝ := @Rules.L false aux1_15;
      let aux1_27 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 30 rfl).2;
      let aux1_28 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_29 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux1_30 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_31 : ℝ := @Rules.L false aux1_30;
      let aux1_32 := @Rules.Scale.nat 1000000;
      let aux1_33 : ℝ := @Rules.Scale.K false 15625 1;
      let aux1_34 : ℝ := @Rules.Scale.K false 5 1;
      let aux1_35 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux1_36 := (Params.bounds p.toParams).1;
      let aux1_37 := @Asym.natLe 1000000 p.q aux1_36.1;
      let aux1_38 := show (((0 : ℝ)) : ℝ) < aux1_30 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_30 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_30 1 false 1000000 0 aux1_32)];
      let aux1_39 := @Asym.natLe p.q p.B aux1_36.2.1;
      let aux1_40 := @chainSW ((0 : ℝ)) aux1_30 (((↑p.q : ℝ) : ℝ)) aux1_38 aux1_37;
      let aux1_41 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux1_42 : ℝ := @Rules.L false aux1_14;
      let aux1_43 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_44 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_45 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_40 aux1_39;
      let aux1_46 := @chainSW ((0 : ℝ)) aux1_43 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_44 aux1_43 (((@Rules.npowLit false
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_45) (@RealTerm.eqGe aux1_43 aux1_44 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m aux1_36.2.2.1);
      let aux1_47 := aux1_16.1 aux1_46 (aux1_27.1 aux1_45);
      let aux1_48 : ℝ := ((↑p.B : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) *
          (↑p.m : ℝ) : ℝ);
      let aux1_49 : ℝ := @Rules.L false aux1_48;
      let aux1_50 : ℝ := ((↑p.B : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) : ℝ);
      let aux1_51 : ℝ := @Rules.L false aux1_50;
      let aux1_52 := @Rules.mul_rules false aux1_50 (((↑p.m : ℝ) : ℝ));
      let aux1_53 := @Rules.mul_rules false (((↑p.B : ℝ) : ℝ)) aux1_1;
      let aux1_54 := aux1_53.1 aux1_45 (@RealTerm.notLe aux1_1 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux1_1 ((0 : ℝ))) aux1_5 ((0 : ℝ)) (((((((@Rules.mul_rules false aux1_6 aux1_1).2).2).2).2).2).1
          ((@Rules.nat_rules aux1_7).1)) (@chainSW ((0 : ℝ)) aux1_9 aux1_5 (@chainSW ((0 : ℝ)) aux1_11 aux1_9
          (@chainWS ((0 : ℝ)) aux1_13 aux1_11 (@chainWW ((0 : ℝ)) aux1_14 aux1_13 (aux1_16.2.2.2.2.1 ((@Rules.nat_rules p.m).1)
          ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 30 (@Rules.powEven 15)).1))
          (@RealTerm.eqGe aux1_13 aux1_14 aux1_17.2)) aux1_18) (@RealTerm.eqLe aux1_11 aux1_9 aux1_19))
          (@RealTerm.eqLe aux1_9 aux1_5 aux1_20))));
      let aux1_55 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) *
          ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_56 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_57 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^
          (7 * rounds p + 13)) : ℝ) * 1) : ℝ);
      let aux1_58 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * 1 : ℝ);
      let aux1_59 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * 1 : ℝ);
      let aux1_60 := @Monomial.Proof.single aux1_1;
      let aux1_61 := @Monomial.Proof.single aux1_6;
      let aux1_62 := @Monomial.Proof.left aux1_58;
      let aux1_63 := @Monomial.Proof.rfl' aux1_55;
      let aux1_64 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * (Nat.cast
          (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_65 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_66 := @Monomial.Proof.rfl' aux1_64;
      let aux1_67 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * ((Nat.cast
          (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
      let aux1_68 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_69 : ℝ := ((↑p.B : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) *
          ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_70 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_71 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_72 : ℝ := ((↑p.B : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) *
          ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
      let aux1_73 : ℝ := ((↑p.B : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * 1) : ℝ);
      let aux1_74 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_75 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_76 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_77 := @Monomial.Proof.single aux1_70;
      let aux1_78 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * ((Nat.cast
          (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_79 := @Monomial.Proof.takeL aux1_1 1 aux1_74 aux1_74 (@Monomial.Proof.left aux1_74);
      let aux1_80 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_81 := @Monomial.Proof.rfl' aux1_69;
      show False from by linarith only [(show (aux1_2 : ℝ) ≤ aux1_4 from @Rules.compareLe false false false 0 0 aux1_1 aux1_3
          (@RealTerm.notLe aux1_1 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_1 ((0 : ℝ))) aux1_5 ((0 : ℝ))
          (((((((@Rules.mul_rules false aux1_6 aux1_1).2).2).2).2).2).1 ((@Rules.nat_rules aux1_7).1))
          (@chainSW ((0 : ℝ)) aux1_9 aux1_5 (@chainSW ((0 : ℝ)) aux1_11 aux1_9 (@chainWS ((0 : ℝ)) aux1_13 aux1_11
          (@chainWW ((0 : ℝ)) aux1_14 aux1_13 (aux1_16.2.2.2.2.1 ((@Rules.nat_rules p.m).1) ((@Rules.powEvenRules
          (((↑p.B : ℝ) : ℝ)) 30 (@Rules.powEven 15)).1)) (@RealTerm.eqGe aux1_13 aux1_14 aux1_17.2)) aux1_18)
          (@RealTerm.eqLe aux1_11 aux1_9 aux1_19)) (@RealTerm.eqLe aux1_9 aux1_5 aux1_20))))
          (show (aux1_1 : ℝ) ≤ aux1_3 from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_22
          from @liftLe false aux1_0 aux1_21 (capacity p) (@chainSW ((0 : ℝ)) aux1_23 aux1_0 (((@Rules.pow_rules false aux1_24
          (7 * rounds p + 13)).2).1 (@chainSW ((0 : ℝ)) (((Nat.cast 100 : ℝ) : ℝ)) aux1_24
          (show (((0 : ℝ)) : ℝ) < (((Nat.cast 100 : ℝ) : ℝ)) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((Nat.cast 100 : ℝ) : ℝ)) : ℝ) = (100 * 1)
          from @Rules.Scale.linear (((Nat.cast 100 : ℝ) : ℝ)) 1 false 100 0 (@Rules.Scale.nat 100))])
          (@Asym.natLe 100 p.base (Setup.base_ge p)))) (@RealTerm.eqGe aux1_0 aux1_23
          (@Rules.nat_pow p.base (7 * rounds p + 13))))), (show (aux1_22 : ℝ) = aux1_3 from (@Rules.exp_false aux1_3).2)])),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from @Rules.log_two_false.1), (show (aux1_4 : ℝ) = (16 * aux1_25)
          from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 16 rfl).2).2).1),
          (show (aux1_26 : ℝ) = (30 * aux1_25) from aux1_27.2.1), (show (aux1_28 : ℝ) =
          (@Rules.L false 2) from @Rules.Scale.K2 false), (show (aux1_31 : ℝ) = aux1_29
          from @Rules.Scale.liftUnit false aux1_30 false 1000000 1 aux1_32),
          (show (aux1_29 : ℝ) = ((6 * aux1_28) + aux1_33) from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
          (show (aux1_33 : ℝ) = (6 * aux1_34) from @Rules.Scale.Kpower false 15625 6 5 rfl),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_34) from (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
          (show (aux1_31 : ℝ) ≤ aux1_35 from @liftLe false aux1_30 (((↑p.q : ℝ) : ℝ)) aux1_37 aux1_38),
          (show (aux1_35 : ℝ) ≤ aux1_25 from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_39 aux1_40),
          (show (aux1_42 : ℝ) = (aux1_41 + aux1_26) from aux1_16.2.2.2.2.2.2.2.2.2.2.1 aux1_47),
          (show (aux1_49 : ℝ) = (aux1_51 + aux1_41) from aux1_52.2.2.2.2.2.2.2.2.2.2.1 (aux1_52.1 aux1_54 aux1_46)),
          (show (aux1_51 : ℝ) = (aux1_25 + aux1_2) from aux1_53.2.2.2.2.2.2.2.2.2.2.1 aux1_54),
          (show (aux1_42 : ℝ) < (aux1_49 + (3 * (@Rules.L false 2))) from @Rules.compareLt false false false 0 3 aux1_14 aux1_48
          aux1_47 (show (aux1_14 : ℝ) < (8 * aux1_48) from by linarith only [(show (aux1_13 : ℝ) < aux1_11 from aux1_18),
          (show (aux1_13 : ℝ) = aux1_14 from aux1_17.2), (show (aux1_11 : ℝ) = aux1_9 from aux1_19),
          (show (aux1_9 : ℝ) = aux1_5 from aux1_20), (show (aux1_5 : ℝ) = aux1_55
          from @Monomial.Proof.dist aux1_1 aux1_6 aux1_56 aux1_5 aux1_55 (@Monomial.Proof.join
          ((Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * (Nat.cast (2 *
          (4 * p.m * p.B)) : ℝ) : ℝ)) aux1_5 aux1_57 (@Monomial.Proof.merge aux1_1 aux1_6 aux1_58 aux1_59 aux1_57 aux1_60 aux1_61
          (@Monomial.Proof.takeR aux1_6 aux1_58 1 aux1_58 (@Monomial.Proof.right aux1_58)))
          (@Monomial.Proof.merge aux1_6 aux1_1 aux1_59 aux1_58 aux1_57 aux1_61 aux1_60
          (@Monomial.Proof.takeL aux1_6 1 aux1_58 aux1_58 aux1_62))) aux1_63 (@Rules.nat_mul 2 (4 * p.m * p.B))),
          (show (aux1_55 : ℝ) = (2 * aux1_64) from @Monomial.Proof.dist aux1_1 aux1_56 (2 * aux1_65) aux1_55 (2 * aux1_64) aux1_63
          (@Monomial.Proof.scale aux1_1 2 aux1_65 aux1_64 aux1_66) (@Rules.Scale.linear aux1_56 aux1_65 false 2 0
          (@Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_65 false 2 1 (@Rules.Scale.nat 2)))),
          (show (aux1_64 : ℝ) = aux1_67 from @Monomial.Proof.dist aux1_1 aux1_65 aux1_68 aux1_64 aux1_67 aux1_66
          (@Monomial.Proof.rfl' aux1_67) (@Rules.nat_mul (4 * p.m) p.B)), (show (aux1_67 : ℝ) = aux1_69
          from @Monomial.Proof.dist aux1_50 aux1_70 aux1_71 aux1_67 aux1_69
          (@Monomial.Proof.join (((↑p.B : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast (p.base ^
          (7 * rounds p + 13)) : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_67 aux1_72
          (@Monomial.Proof.merge aux1_50 aux1_70 aux1_73 aux1_74 aux1_72 (@Monomial.Proof.merge
          (((↑p.B : ℝ) : ℝ)) aux1_1 aux1_75 aux1_58 aux1_73 aux1_76 aux1_60
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_58 aux1_58 aux1_62)) aux1_77
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) aux1_58 aux1_74 aux1_78 aux1_79))
          (@Monomial.Proof.merge aux1_1 aux1_68 aux1_58 aux1_80 aux1_72 aux1_60
          (@Monomial.Proof.merge aux1_70 (((↑p.B : ℝ) : ℝ)) aux1_74 aux1_75 aux1_80 aux1_77 aux1_76
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_74 1 aux1_74 (@Monomial.Proof.right aux1_74)))
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_58 aux1_74 aux1_78 aux1_79))) aux1_81 (@Rules.nat_mul 4 p.m)),
          (show (aux1_69 : ℝ) = (4 * aux1_48) from @Monomial.Proof.dist aux1_50 aux1_71 (4 * (((↑p.m : ℝ) : ℝ))) aux1_69
          (4 * aux1_48) aux1_81 (@Monomial.Proof.scale aux1_50 4 (((↑p.m : ℝ) : ℝ)) aux1_48 (@Monomial.Proof.rfl' aux1_48))
          (@Rules.Scale.linear aux1_71 (((↑p.m : ℝ) : ℝ)) false 4 0 (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ))
          (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4))))]))]))

private theorem tail (extra : Bool) :
    Rep (p := p) 1 ⟨1, 0, 0, False⟩ (fun τ => if extra then τ.T .bit else 1) := by
  cases extra
  · exact Rep.one.weaken (by simp) (by simp) rfl id
  · exact Rep.letter .bit

private theorem rep_term (e : Term p.B) (h : Term.Bounds p.m p.k e) :
    Rep (7 * rounds p + 11) (total p) (fun τ => e.eval p.t p.a p.b τ.T) := by
  obtain ⟨deg, scaled, cost⟩ := h
  let bits := Multiset.replicate e.high (Letter.bit (B := p.B))
  have hbits : charge bits = ⟨e.high, 0, 0, False⟩ := by
    apply Charge.ext <;> simp [bits, charge]
  have ins := Packed.insert (covers p) e.pad e.slots (by omega)
  have high := (Packed.factors (covers p) p.b).1 bits (by simp [bits]; omega)
  rw [hbits, zero_add] at high
  have core := ins.mul (high.mono (by omega))
  refine (core.mul ((tail p e.extra).mono (by omega))).weaken ?_ ?_ ?_ ?_
  · simp [total]; omega
  · simpa [charge, total, Params.d] using cost
  · simpa [charge, total, Params.d, add_comm] using scaled
  · simp

set_option maxRecDepth 10000 in
private theorem solve
    (ht : HasTemplate.{0, 0} p.t p.B p.a p.b p.m p.k) :
    ∃ f, IsCorrection p.toParams p.t f := by
  obtain ⟨s, c, hcard, hb, hc, hcand⟩ := ht
  have hd : 0 < (total p).deg := by
    change 0 < 2 * p.k
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_1 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_2 := Params.lower p.toParams;
        let aux1_3 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_1 (((↑p.q : ℝ) : ℝ))
            (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_1 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_1 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q aux1_2.1)) (@Asym.natLe p.q p.B aux1_2.2.1);
        let aux1_4 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_5 : ℝ := ((↑p.B : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_6 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_7 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_8 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_9 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_10 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_11 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_12 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_13 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_14 := @Monomial.Proof.single aux1_8;
        let aux1_15 := @Monomial.Proof.rfl' aux1_6;
        let aux1_16 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_17 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_18 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
        show False from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_0 from ((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_3), (show (aux1_4 : ℝ) ≤ ((0 : ℝ))
            from @chainWW aux1_4 (((↑p.m : ℝ) : ℝ)) ((0 : ℝ)) (@Asym.natLe (p.B ^ 500) p.m aux1_2.2.2.1)
            (@RealTerm.notLt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ)) (@revLt (@RealTerm.lt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ))) ((0 : ℝ)) aux1_5
            ((@Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ))).1 aux1_3)
            (show (aux1_5 : ℝ) ≤ ((0 : ℝ)) from by linarith only [(show (aux1_6 : ℝ) ≤ ((0 : ℝ))
            from @chainWW aux1_6 aux1_7 ((0 : ℝ)) (@RealTerm.eqGe aux1_7 aux1_6
            (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_8 aux1_9 aux1_7 aux1_6
            (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_7 aux1_10
            (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_8 aux1_11 aux1_12 aux1_10 aux1_13 aux1_14
            (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_12 aux1_12 (@Monomial.Proof.left aux1_12)))
            (@Monomial.Proof.merge aux1_8 (((↑p.B : ℝ) : ℝ)) aux1_12 aux1_11 aux1_10 aux1_14 aux1_13
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_12 1 aux1_12 (@Monomial.Proof.right aux1_12)))) aux1_15
            (@Rules.nat_mul 4 p.m))) (@chainWW aux1_7 aux1_16 ((0 : ℝ)) (@RealTerm.eqGe aux1_16 aux1_7
            (@Rules.nat_mul (4 * p.m) p.B)) (show (aux1_16 : ℝ) ≤ ((0 : ℝ)) from by linarith only [
            (show (aux1_17 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_17 aux1_18 ((0 : ℝ)) (@RealTerm.eqGe aux1_18 aux1_17
            (@Rules.nat_mul 2 (4 * p.m * p.B))) (@chainWW aux1_18 (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
            (@Asym.natNLt 0 (2 * (4 * p.m * p.B)) premise1) (@RealTerm.eqLe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
            (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1 (@Rules.Scale.nat 0))))),
            (show (aux1_17 : ℝ) = (2 * aux1_16) from @Rules.Scale.linear aux1_17 aux1_16 false 2 0
            (@Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_16 false 2 1 (@Rules.Scale.nat 2)))]))),
            (show (aux1_6 : ℝ) = (4 * aux1_5) from @Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_9 (4 * (((↑p.m : ℝ) : ℝ))) aux1_6
            (4 * aux1_5) aux1_15 (@Monomial.Proof.scale (((↑p.B : ℝ) : ℝ)) 4 (((↑p.m : ℝ) : ℝ)) aux1_5
            (@Monomial.Proof.rfl' aux1_5)) (@Rules.Scale.linear aux1_9 (((↑p.m : ℝ) : ℝ)) false 4 0
            (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4))))])))),
            (show (aux1_4 : ℝ) = aux1_0 from @Rules.nat_pow p.B 500)]))
  have hr : Rep (p := p) (7 * rounds p + 13) (total p)
      (∑ e ∈ s, c e • (fun τ => e.eval p.t p.a p.b τ.T)) := by
    apply Rep.sum hd (hcard.trans (le_max_right ..))
    intro e he
    apply (rep_term p e (hb _ he)).zsmul
    apply (hc e).trans
    change 2 ^ (12 * p.k) ≤ p.base ^ (2 * p.k)
    rw [show 12 * p.k = 6 * (2 * p.k) from by omega, pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by decide) p.base_ge) _
  obtain ⟨f, hf⟩ := hr
  refine ⟨f, {
    deg := hf.deg
    cost := hf.cost
    homogeneous := hf.homogeneous
    leaves := (Nat.cast_le.mpr hf.leaves).trans (leaves_bound p)
    mass := (Nat.cast_le.mpr hf.mass).trans (mass_bound p)
    forces := hf.forces trivial
    criterion := ?_
  }⟩
  intro R _ T
  have he := hf.eq { R, T }
  simp only [Finset.sum_apply, Pi.smul_apply] at he
  rw [he]
  exact hcand T

/- Formula theorem from the template theorem. -/
set_option maxRecDepth 10000 in
theorem of_template
    (template : ∀ {C : Type} [Fintype C] [DecidableEq C] {t : C → ℝ} {a b : ℝ}
      {B m k : ℕ},
      0 < m → 0 < B → k = 4 * m * B → 0 < a → a ≤ b →
      (∀ i j, t i - t j < 2 * (m : ℝ) * B * b) →
      HasTemplate.{0, 0} t B a b m k) :
    FormulaThm := by
  intro p C _ _ t cells span
  apply solve { p with C, t, cells, span }
  change HasTemplate t p.B p.a p.b p.m p.k
  apply template
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_1 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_2 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        show False from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_0 from ((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
            (@chainSW ((0 : ℝ)) aux1_1 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_1 : ℝ) = (1000000 * 1)
            from @Rules.Scale.linear aux1_1 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q ((Params.lower p).1))) (@Asym.natLe p.q p.B (((Params.lower p).2).1)))),
            (show (aux1_2 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_2 (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1)) (@chainWW (((↑p.m : ℝ) : ℝ)) (((Nat.cast 0 : ℝ) : ℝ))
            ((0 : ℝ)) (@Asym.natNLt 0 p.m premise1) (@RealTerm.eqLe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
            (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1 (@Rules.Scale.nat 0))))),
            (show (aux1_2 : ℝ) = aux1_0 from @Rules.nat_pow p.B 500)]))
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        show False from by linarith only [(show ((((Nat.cast 0 : ℝ) : ℝ)) : ℝ) ≤ ((0 : ℝ))
            from @RealTerm.eqLe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ)) (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1
            (@Rules.Scale.nat 0))), (show ((1000000 * 1) : ℝ) ≤ (((↑p.B : ℝ) : ℝ))
            from @chainWW (1000000 * 1) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) (@chainWW (1000000 * 1) aux1_0 (((↑p.q : ℝ) : ℝ))
            (@RealTerm.eqGe aux1_0 (1000000 * 1) (@Rules.Scale.linear aux1_0 1 false 1000000 0 (@Rules.Scale.nat 1000000)))
            (@Asym.natLe 1000000 p.q ((Params.lower p).1))) (@Asym.natLe p.q p.B (((Params.lower p).2).1))),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((↑p.B : ℝ) : ℝ)) : ℝ) ≤ (((Nat.cast 0 : ℝ) : ℝ))
            from @Asym.natNLt 0 p.B premise1)]))
  · rfl
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_2 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_3 := @chainSW ((0 : ℝ)) aux1_2 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_2 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_2 : ℝ) = (1000000 * 1)
            from @Rules.Scale.linear aux1_2 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q ((Params.lower p).1));
        let aux1_4 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_3 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
        let aux1_5 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_6 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_7 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_8 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_9 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_10 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
        let aux1_11 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * 1) : ℝ);
        let aux1_12 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_13 : ℝ := ((↑p.q : ℝ) * 1 : ℝ);
        let aux1_14 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_15 := @Monomial.Proof.single (((↑p.q : ℝ) : ℝ));
        let aux1_16 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_17 := @Monomial.Proof.single aux1_9;
        let aux1_18 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_19 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_20 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) * (↑p.q : ℝ) : ℝ);
        let aux1_21 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_22 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m * p.B) : ℝ) * 1) : ℝ);
        let aux1_23 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) * 1 : ℝ);
        let aux1_24 := @Monomial.Proof.single aux1_21;
        let aux1_25 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_26 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_27 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_28 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        show False from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
            from @chainSW ((0 : ℝ)) aux1_0 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_1 aux1_0 (((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_4) (@RealTerm.eqGe aux1_0 aux1_1 (@Rules.nat_pow p.B 500)))
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))), (show (aux1_5 : ℝ) ≤ ((0 : ℝ))
            from @RealTerm.notLt ((0 : ℝ)) aux1_5 (@revLt (@RealTerm.lt ((0 : ℝ)) aux1_5) ((0 : ℝ)) aux1_6
            ((@Rules.mul_rules true aux1_7 aux1_5).1 ((@Rules.mul_rules true (((↑p.q : ℝ) : ℝ))
            (((↑p.B : ℝ) : ℝ))).1 aux1_3 aux1_4)) (@chainWW aux1_6 aux1_8 ((0 : ℝ)) (@RealTerm.eqGe aux1_8 aux1_6
            (@Monomial.Proof.dist aux1_7 aux1_9 aux1_5 aux1_8 aux1_6 (@Monomial.Proof.join (((↑p.q : ℝ) * (↑p.B : ℝ) * (Nat.cast
            (4 * p.m) : ℝ) : ℝ)) aux1_8 aux1_10 (@Monomial.Proof.merge aux1_7 aux1_9 aux1_11 aux1_12 aux1_10
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_13 aux1_14 aux1_11 aux1_15 aux1_16
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_14 aux1_14 (@Monomial.Proof.left aux1_14))) aux1_17
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_12 aux1_18
            (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_12 aux1_12 (@Monomial.Proof.left aux1_12))))
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_19 aux1_13 aux1_18 aux1_10 aux1_15
            (@Monomial.Proof.merge aux1_9 (((↑p.B : ℝ) : ℝ)) aux1_12 aux1_14 aux1_18 aux1_17 aux1_16
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_12 1 aux1_12 (@Monomial.Proof.right aux1_12)))
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_18 aux1_18 (@Monomial.Proof.left aux1_18))))
            (@Monomial.Proof.rfl' aux1_6) (@Rules.nat_mul 4 p.m))) (@chainWW aux1_8 aux1_20 ((0 : ℝ))
            (@RealTerm.eqGe aux1_20 aux1_8 (@Monomial.Proof.dist (((↑p.q : ℝ) : ℝ)) aux1_21 aux1_19 aux1_20 aux1_8
            (@Monomial.Proof.join (((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ)) aux1_20 aux1_22
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_21 aux1_13 aux1_23 aux1_22 aux1_15 aux1_24
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_23 aux1_23 (@Monomial.Proof.left aux1_23)))
            (@Monomial.Proof.merge aux1_21 (((↑p.q : ℝ) : ℝ)) aux1_23 aux1_13 aux1_22 aux1_24 aux1_15
            (@Monomial.Proof.takeR (((↑p.q : ℝ) : ℝ)) aux1_23 1 aux1_23 (@Monomial.Proof.right aux1_23))))
            (@Monomial.Proof.rfl' aux1_8) (@Rules.nat_mul (4 * p.m) p.B))) ((((((((@Rules.mul_rules true aux1_21
            (((↑p.q : ℝ) : ℝ))).2).2).2).2).2).2).1 (@RealTerm.notLt ((0 : ℝ)) aux1_21 (@revLt
            (@RealTerm.lt ((0 : ℝ)) aux1_21) ((0 : ℝ)) aux1_25 ((@Rules.mul_rules true aux1_26 aux1_21).1
            (show (((0 : ℝ)) : ℝ) < aux1_26 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_3),
            (show (aux1_26 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_26 (((↑p.q : ℝ) : ℝ)) false 10 0
            (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)))])) (@RealTerm.notLt ((0 : ℝ)) aux1_25
            (@revLt (@RealTerm.lt ((0 : ℝ)) aux1_25) ((0 : ℝ)) aux1_27 (((@Rules.inv_rules true aux1_25).2).1)
            (@chainWW aux1_27 aux1_28 ((0 : ℝ)) (@RealTerm.eqGe aux1_28 aux1_27 (@Rules.Scale.linear aux1_28 aux1_27 false 1 0
            (@Rules.Scale.left 1 aux1_27 false 1 1 @Rules.Scale.one))) (@Asym.realNLt 0 ((1 / (10 * (↑p.q : ℝ) * (Nat.cast
            (4 * p.m * p.B) : ℝ)) : ℝ)) premise1)))))) ((@Rules.nat_rules p.q).1)))))),
            (show (aux1_5 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_5 (((↑p.m : ℝ) : ℝ)) false 4 0
            (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))]))
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (10 * ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 := @Asym.realNLe ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ)) ((10 / ((↑p.q : ℝ) * (Nat.cast
            (4 * p.m * p.B) : ℝ)) : ℝ)) premise1;
        let aux1_5 : ℝ := (((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_6 : ℝ := ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_7 := @Rules.inv_rules true aux1_6;
        let aux1_8 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_9 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) aux1_8;
        let aux1_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_11 := @chainSW ((0 : ℝ)) aux1_10 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_10 : ℝ) = (1000000 * 1)
            from @Rules.Scale.linear aux1_10 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q ((Params.lower p).1));
        let aux1_12 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_13 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_14 := (((((@Rules.mul_rules true aux1_13 aux1_8).2).2).2).2).2;
        let aux1_15 := (@Rules.nat_rules p.q).1;
        let aux1_16 := @Rules.Scale.nat 10;
        let aux1_17 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_16;
        let aux1_18 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_19 := @Rules.inv_rules true aux1_12;
        let aux1_20 := @Rules.Scale.left 10 aux1_5 false 10 1 aux1_16;
        let aux1_21 := @Rules.Scale.linear aux1_0 aux1_5 false 10 0 aux1_20;
        let aux1_22 := @Rules.Scale.linear aux1_2 aux1_18 false 1 0 (@Rules.Scale.left 1 aux1_18 false 1 1 @Rules.Scale.one);
        let aux1_23 := aux1_7.2.1 (aux1_9.1 aux1_11 (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_12 ((0 : ℝ)) (aux1_14.1 (show (((0 : ℝ)) : ℝ) ≤ aux1_13 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from aux1_15), (show (aux1_13 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
            from @Rules.Scale.linear aux1_13 (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_17)])) (@RealTerm.notLe aux1_12 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_12 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_19.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_2 aux1_18
            (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ aux1_5 from aux1_7.2.2.2.1 (aux1_9.2.2.2.2.1 aux1_15 ((@Rules.nat_rules (4 * p.m * p.B)).1))),
            (show (aux1_0 : ℝ) = (10 * aux1_5) from aux1_21)]) aux1_4) (@RealTerm.eqLe aux1_2 aux1_18 aux1_22)))))));
        let aux1_24 : ℝ := @Rules.L true aux1_18;
        let aux1_25 : ℝ := @Rules.L true aux1_6;
        let aux1_26 : ℝ := @Rules.L true aux1_5;
        let aux1_27 : ℝ := @Rules.L true aux1_12;
        let aux1_28 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_29 : ℝ := @Rules.L true aux1_28;
        let aux1_30 : ℝ := @Rules.L true aux1_8;
        let aux1_31 := @Rules.nat_mul (4 * p.m) p.B;
        let aux1_32 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_33 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_34 : ℝ := @Rules.Scale.K true 10 1;
        let aux1_35 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_36 : ℝ := @Rules.L true aux1_35;
        let aux1_37 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_38 : ℝ := @Rules.L true aux1_37;
        let aux1_39 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_40 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_41 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_42 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_43 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_44 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_45 := @Monomial.Proof.single aux1_39;
        let aux1_46 := @Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_43 aux1_43 (@Monomial.Proof.left aux1_43);
        let aux1_47 := @Monomial.Proof.merge aux1_39 (((↑p.B : ℝ) : ℝ)) aux1_43 aux1_42 aux1_41 aux1_45 aux1_44
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_43 1 aux1_43 (@Monomial.Proof.right aux1_43));
        let aux1_48 := @Rules.nat_mul 4 p.m;
        let aux1_49 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_50 : ℝ := @Rules.L true aux1_49;
        let aux1_51 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_52 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
        let aux1_53 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * 1) : ℝ);
        let aux1_54 : ℝ := ((↑p.q : ℝ) * 1 : ℝ);
        let aux1_55 := @Monomial.Proof.single (((↑p.q : ℝ) : ℝ));
        let aux1_56 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_57 : ℝ := @Rules.L true aux1_13;
        let aux1_58 : ℝ := @Rules.L true aux1_51;
        let aux1_59 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_60 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ));
        let aux1_61 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_11 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
        let aux1_62 := aux1_60.1 aux1_11 aux1_61;
        let aux1_63 : ℝ := @Rules.L true aux1_40;
        let aux1_64 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_40;
        let aux1_65 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_66 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_67 := show (((0 : ℝ)) : ℝ) < aux1_40 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
            from @chainSW ((0 : ℝ)) aux1_65 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_66 aux1_65 (((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_61) (@RealTerm.eqGe aux1_65 aux1_66 (@Rules.nat_pow p.B 500)))
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))), (show (aux1_40 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ)))
            from @Rules.Scale.linear aux1_40 (((↑p.m : ℝ) : ℝ)) false 4 0 (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ))
            (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))];
        let aux1_68 := @Rules.mul_rules true aux1_51 aux1_40;
        show False from by
            have normalize0 := (show (aux1_34 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_32) + aux1_33)
                from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_1 : ℝ) < aux1_3 from @liftLt true aux1_0 aux1_2 aux1_4
                (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_5 from aux1_23),
                (show (aux1_0 : ℝ) = (10 * aux1_5) from aux1_21)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                (show (aux1_3 : ℝ) = aux1_24 from @Rules.compareEq true aux1_2 aux1_18 aux1_22),
                (show (aux1_26 : ℝ) = (-aux1_25) from aux1_7.1), (show (aux1_24 : ℝ) = (-aux1_27) from aux1_19.1),
                (show (aux1_30 : ℝ) = aux1_29 from @Rules.compareEq true aux1_8 aux1_28 aux1_31), normalize0,
                (show (aux1_32 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_33) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                (show (aux1_25 : ℝ) = aux1_36 from @Rules.compareEq true aux1_6 aux1_35
                (@Monomial.Proof.dist (((↑p.q : ℝ) : ℝ)) aux1_8 aux1_28 aux1_6 aux1_35 (@Monomial.Proof.rfl' aux1_6)
                (@Monomial.Proof.rfl' aux1_35) aux1_31)), (show (aux1_29 : ℝ) = aux1_38
                from @Rules.compareEq true aux1_28 aux1_37 (@Monomial.Proof.dist
                (((↑p.B : ℝ) : ℝ)) aux1_39 aux1_40 aux1_28 aux1_37 (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast
                (4 * p.m) : ℝ) : ℝ)) aux1_28 aux1_41 (@Monomial.Proof.merge
                (((↑p.B : ℝ) : ℝ)) aux1_39 aux1_42 aux1_43 aux1_41 aux1_44 aux1_45 aux1_46) aux1_47)
                (@Monomial.Proof.rfl' aux1_37) aux1_48)), (show (aux1_36 : ℝ) = aux1_50
                from @Rules.compareEq true aux1_35 aux1_49 (@Monomial.Proof.dist aux1_51 aux1_39 aux1_40 aux1_35 aux1_49
                (@Monomial.Proof.join (((↑p.q : ℝ) * (↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_35 aux1_52
                (@Monomial.Proof.merge aux1_51 aux1_39 aux1_53 aux1_43 aux1_52
                (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_54 aux1_42 aux1_53 aux1_55 aux1_44
                (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_42 aux1_42 (@Monomial.Proof.left aux1_42))) aux1_45
                (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) aux1_42 aux1_43 aux1_41 aux1_46))
                (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_28 aux1_54 aux1_41 aux1_52 aux1_55 aux1_47
                (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_41 aux1_41 (@Monomial.Proof.left aux1_41))))
                (@Monomial.Proof.rfl' aux1_49) aux1_48)), (show (aux1_57 : ℝ) = (aux1_56 + aux1_34) from
                (@Rules.Scale.lift true aux1_13 (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_17 rfl).1 aux1_11),
                (show (aux1_58 : ℝ) = (aux1_56 + aux1_59) from aux1_60.2.2.2.2.2.2.2.2.2.2.1 aux1_62),
                (show (aux1_27 : ℝ) = (aux1_57 + aux1_30) from aux1_14.2.2.2.2.2.1 (@RealTerm.notLe aux1_12 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_12 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_19.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_2 aux1_18
                (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
                (show (((0 : ℝ)) : ℝ) ≤ aux1_5 from aux1_7.2.2.2.1 (aux1_9.2.2.2.2.1 aux1_15 ((@Rules.nat_rules
                (4 * p.m * p.B)).1))), (show (aux1_0 : ℝ) = (10 * aux1_5) from aux1_21)]) aux1_4)
                (@RealTerm.eqLe aux1_2 aux1_18 aux1_22))))), (show (aux1_38 : ℝ) = (aux1_59 + aux1_63)
                from aux1_64.2.2.2.2.2.2.2.2.2.2.1 (aux1_64.1 aux1_61 aux1_67)),
                (show (aux1_50 : ℝ) = (aux1_58 + aux1_63) from aux1_68.2.2.2.2.2.2.2.2.2.2.1 (aux1_68.1 aux1_62 aux1_67)),
                (show (aux1_1 : ℝ) = (aux1_26 + aux1_34) from (@Rules.Scale.lift true aux1_0 aux1_5 false 10 1 aux1_20 rfl).1
                aux1_23)]))
  · intro i j
    refine (span _ _).trans_lt ?_
    exact (Classical.byContradiction (fun premise1
        => let aux1_0 : ℝ := (2 * (↑p.m : ℝ) * (↑p.B : ℝ) * (10 / ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := (4 * (↑p.q : ℝ)⁻¹ : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 : ℝ := (2 * (↑p.m : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_5 := @Rules.mul_rules true aux1_4 ((10 / ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ));
        let aux1_6 : ℝ := (2 * (↑p.m : ℝ) : ℝ);
        let aux1_7 := @Rules.mul_rules true aux1_6 (((↑p.B : ℝ) : ℝ));
        let aux1_8 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_9 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_11 := @chainSW ((0 : ℝ)) aux1_10 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_10 : ℝ) = (1000000 * 1)
            from @Rules.Scale.linear aux1_10 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q ((Params.lower p).1));
        let aux1_12 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_11 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
        let aux1_13 := @chainSW ((0 : ℝ)) aux1_8 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_9 aux1_8 (((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_12) (@RealTerm.eqGe aux1_8 aux1_9 (@Rules.nat_pow p.B 500)))
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1));
        let aux1_14 := @Rules.Scale.left 2 (((↑p.m : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2);
        let aux1_15 := aux1_7.1 (show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from aux1_13), (show (aux1_6 : ℝ) = (2 * (((↑p.m : ℝ) : ℝ)))
            from @Rules.Scale.linear aux1_6 (((↑p.m : ℝ) : ℝ)) false 2 0 aux1_14)]) aux1_12;
        let aux1_16 : ℝ := (10 * ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_17 : ℝ := (((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_18 : ℝ := ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_19 := @Rules.inv_rules true aux1_18;
        let aux1_20 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_21 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_22 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_23 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_24 := @Rules.mul_rules true aux1_22 aux1_23;
        let aux1_25 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ));
        let aux1_26 := aux1_25.1 aux1_11 aux1_12;
        let aux1_27 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
        let aux1_28 := aux1_24.1 aux1_26 (show (((0 : ℝ)) : ℝ) < aux1_23 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from aux1_13), (show (aux1_23 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ)))
            from @Rules.Scale.linear aux1_23 (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_27)]);
        let aux1_29 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_30 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
        let aux1_31 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * 1) : ℝ);
        let aux1_32 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_33 : ℝ := ((↑p.q : ℝ) * 1 : ℝ);
        let aux1_34 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_35 := @Monomial.Proof.single (((↑p.q : ℝ) : ℝ));
        let aux1_36 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_37 := @Monomial.Proof.single aux1_29;
        let aux1_38 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_39 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_40 := @Monomial.Proof.dist aux1_22 aux1_29 aux1_23 aux1_20 aux1_21
            (@Monomial.Proof.join (((↑p.q : ℝ) * (↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_20 aux1_30
            (@Monomial.Proof.merge aux1_22 aux1_29 aux1_31 aux1_32 aux1_30 (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ))
            (((↑p.B : ℝ) : ℝ)) aux1_33 aux1_34 aux1_31 aux1_35 aux1_36 (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_34 aux1_34
            (@Monomial.Proof.left aux1_34))) aux1_37 (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) aux1_34 aux1_32 aux1_38
            (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_32 aux1_32 (@Monomial.Proof.left aux1_32))))
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_39 aux1_33 aux1_38 aux1_30 aux1_35
            (@Monomial.Proof.merge aux1_29 (((↑p.B : ℝ) : ℝ)) aux1_32 aux1_34 aux1_38 aux1_37 aux1_36
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_32 1 aux1_32 (@Monomial.Proof.right aux1_32)))
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_38 aux1_38 (@Monomial.Proof.left aux1_38))))
            (@Monomial.Proof.rfl' aux1_21) (@Rules.nat_mul 4 p.m);
        let aux1_41 := @Monomial.Proof.dist (((↑p.q : ℝ) : ℝ)) (((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ)) aux1_39 aux1_18 aux1_20
            (@Monomial.Proof.rfl' aux1_18) (@Monomial.Proof.rfl' aux1_20) (@Rules.nat_mul (4 * p.m) p.B);
        let aux1_42 := aux1_19.2.1 (@chainSW ((0 : ℝ)) aux1_20 aux1_18 (@chainSW ((0 : ℝ)) aux1_21 aux1_20 aux1_28
            (@RealTerm.eqGe aux1_20 aux1_21 aux1_40)) (@RealTerm.eqGe aux1_18 aux1_20 aux1_41));
        let aux1_43 := @Rules.Scale.left 10 aux1_17 false 10 1 (@Rules.Scale.nat 10);
        let aux1_44 := aux1_5.1 aux1_15 (show (((0 : ℝ)) : ℝ) < aux1_16 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < aux1_17 from aux1_42), (show (aux1_16 : ℝ) = (10 * aux1_17)
            from @Rules.Scale.linear aux1_16 aux1_17 false 10 0 aux1_43)]);
        let aux1_45 : ℝ := @Rules.L true (((↑p.q : ℝ)⁻¹ : ℝ));
        let aux1_46 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_47 := @Rules.inv_rules true (((↑p.q : ℝ) : ℝ));
        let aux1_48 : ℝ := @Rules.L true aux1_18;
        let aux1_49 : ℝ := @Rules.L true aux1_17;
        let aux1_50 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_51 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_52 : ℝ := @Rules.Scale.K true 10 1;
        let aux1_53 : ℝ := @Rules.L true aux1_20;
        let aux1_54 : ℝ := @Rules.L true aux1_21;
        let aux1_55 : ℝ := @Rules.Scale.K true 4 1;
        let aux1_56 : ℝ := @Rules.L true aux1_22;
        let aux1_57 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_58 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
        let aux1_59 : ℝ := @Rules.L true aux1_6;
        let aux1_60 : ℝ := @Rules.L true aux1_23;
        let aux1_61 : ℝ := @Rules.L true aux1_4;
        let aux1_62 : ℝ := @Rules.L true aux1_16;
        show False from by
            have normalize0 := (show (aux1_52 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_50) + aux1_51)
                from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_1 : ℝ) ≤ aux1_3 from @liftLe true aux1_0 aux1_2
                (@Asym.realNLt ((4 / (↑p.q : ℝ) : ℝ)) aux1_0 premise1) aux1_44), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                (show (aux1_45 : ℝ) = (-aux1_46) from aux1_47.1), (show (aux1_49 : ℝ) = (-aux1_48)
                from aux1_19.1), normalize0, (show (aux1_50 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_51) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                (show (aux1_48 : ℝ) = aux1_53 from @Rules.compareEq true aux1_18 aux1_20 aux1_41),
                (show (aux1_53 : ℝ) = aux1_54 from @Rules.compareEq true aux1_20 aux1_21 aux1_40),
                (show (aux1_55 : ℝ) = (2 * aux1_50) from @Rules.Scale.Kpower true 4 2 2 rfl),
                (show (aux1_56 : ℝ) = (aux1_46 + aux1_57) from aux1_25.2.2.2.2.2.2.2.2.2.2.1 aux1_26),
                (show (aux1_3 : ℝ) = (aux1_45 + aux1_55) from (@Rules.Scale.lift true aux1_2 (((↑p.q : ℝ)⁻¹ : ℝ)) false 4 1
                (@Rules.Scale.left 4 (((↑p.q : ℝ)⁻¹ : ℝ)) false 4 1 (@Rules.Scale.nat 4)) rfl).1 (aux1_47.2.1 aux1_11)),
                (show (aux1_59 : ℝ) = (aux1_58 + aux1_50) from (@Rules.Scale.lift true aux1_6
                (((↑p.m : ℝ) : ℝ)) false 2 1 aux1_14 rfl).1 aux1_13), (show (aux1_60 : ℝ) = (aux1_58 + aux1_55) from
                (@Rules.Scale.lift true aux1_23 (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_27 rfl).1 aux1_13),
                (show (aux1_61 : ℝ) = (aux1_59 + aux1_57) from aux1_7.2.2.2.2.2.2.2.2.2.2.1 aux1_15),
                (show (aux1_54 : ℝ) = (aux1_56 + aux1_60) from aux1_24.2.2.2.2.2.2.2.2.2.2.1 aux1_28),
                (show (aux1_62 : ℝ) = (aux1_49 + aux1_52) from (@Rules.Scale.lift true aux1_16 aux1_17 false 10 1 aux1_43 rfl).1
                aux1_42), (show (aux1_1 : ℝ) = (aux1_61 + aux1_62) from aux1_5.2.2.2.2.2.2.2.2.2.2.1 aux1_44)]))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Theorem.lean -/
section

/- # The clock correction formula

Combine the algebraic construction of the correction template with its efficient realization. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/- Existence of the correction formula (one job at the formal level). -/
theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Peel.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

/- If the bin time changes appreciably, then the length of the momentum move
controls positive `ell` at the destination. -/
lemma Grid.control_fast {src dst : g.Bin} {P Q : Plane}
    (hs : P ∈ g.fan.cover src) (hd : P + Q ∈ g.fan.cover dst)
    (h : p.a ≤ g.time dst - g.time src) (he : 0 < c.ell (P + Q)) :
    p.a / 2 * c.ell (P + Q) ≤ p.M ^ 4 * ‖Q‖ := by
  have ha := (rates p).2.2.1
  by_cases hp : 0 < c.ell P
  · let t := g.time src + δ p
    have hSrc : c.lag t P ≤ 0 :=
      sub_nonpos.mpr ((g.stamp hp hs).2.resolve_left
        (by linarith only [h, ha, g.time_bounds dst]))
    have hDst : 0 ≤ c.lag (g.time dst) (P + Q) :=
      sub_nonneg.mpr ((g.stamp he hd).1.resolve_left
        (by linarith only [h, ha, g.time_bounds src]))
    have ht : |t| ≤ 2 := by
      dsimp [t]
      rw [abs_le]
      constructor <;> linarith only [g.time_bounds src, rates p]
    calc
      _ ≤ (g.time dst - t) * c.ell (P + Q) :=
        mul_le_mul_of_nonneg_right (by dsimp [t]; linarith only [h, rates p]) he.le
      _ ≤ c.lag t (P + Q) := by
        rw [c.lag_sep t (g.time dst)]
        linarith only [hDst]
      _ ≤ c.lag t Q := by rw [c.lag_add]; linarith only [hSrc]
      _ ≤ _ := le_of_abs_le (c.abs_lag_le ht _)
  · calc
      _ ≤ c.ell (P + Q) := mul_le_of_le_one_left he.le (by linarith only [rates p])
      _ ≤ c.ell Q := by rw [c.ell_add]; linarith only [hp]
      _ ≤ p.M ^ 3 * ‖Q‖ := le_of_abs_le (c.abs_ell_le Q)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [M_large p]) (by decide)) (norm_nonneg _)

/- Peel propagation profile. -/
def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0

variable {u : Plane → ℝ}

set_option maxRecDepth 10000 in
private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le P)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ ≤ _ := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 : ℝ);
                      let aux1_1 : ℝ := @Rules.L true aux1_0;
                      let aux1_2 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 * ‖P‖ : ℝ);
                      let aux1_3 : ℝ := @Rules.L true aux1_2;
                      let aux1_4 := @Rules.mul_rules true aux1_0 ‖P‖;
                      let aux1_5 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
                      let aux1_6 := (@Rules.npowLit true aux1_5 60 rfl).2;
                      let aux1_7 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M;
                      let aux1_8 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                      let aux1_9 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                      let aux1_10 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
                      let aux1_11 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                      let aux1_12 := @Rules.Scale.nat 1000000;
                      let aux1_13 := show (((0 : ℝ)) : ℝ) < aux1_11 from by linarith only [
                          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_11 : ℝ) = (1000000 * 1)
                          from @Rules.Scale.linear aux1_11 1 false 1000000 0 aux1_12)];
                      let aux1_14 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                      let aux1_15 := @chainSW ((0 : ℝ)) aux1_11 (((↑p.q : ℝ) : ℝ)) aux1_13 aux1_14;
                      let aux1_16 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                      let aux1_17 := @Rules.nat_pow p.B 500;
                      let aux1_18 := @chainSW ((0 : ℝ)) aux1_9 aux1_8 (aux1_10.1
                          (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_15 aux1_16))
                          (@RealTerm.eqGe aux1_8 aux1_9 aux1_17);
                      let aux1_19 := ((Params.lower p).2).2;
                      let aux1_20 := @Asym.natLe (p.B ^ 500) p.m aux1_19.1;
                      let aux1_21 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
                      let aux1_22 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
                      let aux1_23 := @Rules.Scale.linear aux1_21 (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_22;
                      let aux1_24 := show (((0 : ℝ)) : ℝ) < aux1_21 from by linarith only [
                          (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_15),
                          (show (aux1_21 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_23)];
                      let aux1_25 := aux1_7.1 (@chainSW ((0 : ℝ)) aux1_8 (((↑p.m : ℝ) : ℝ)) aux1_18 aux1_20)
                          (@chainSW ((0 : ℝ)) aux1_21 p.M aux1_24 aux1_19.2);
                      let aux1_26 := (((((@Rules.mul_rules true (p.M ^ 3) ‖P‖).2).2).2).2).2;
                      let aux1_27 := @Rules.npowLit true p.M 3 rfl;
                      let aux1_28 : ℝ := 10 * (p.M ^ 3 * ‖P‖);
                      let aux1_29 := @Asym.realNLe aux1_28 aux1_2 premise1;
                      let aux1_30 := @Rules.Scale.left 10 (p.M ^ 3 * ‖P‖) false 10 1 (@Rules.Scale.nat 10);
                      let aux1_31 := show (((0 : ℝ)) : ℝ) < (p.M ^ 3 * ‖P‖) from by linarith only [
                          (show (((0 : ℝ)) : ℝ) < aux1_28 from @chainWS ((0 : ℝ)) aux1_2 aux1_28 (aux1_4.2.2.2.2.1
                          ((@Rules.powEvenRules aux1_5 60 (@Rules.powEven 30)).1) (norm_nonneg P)) aux1_29),
                          (show (aux1_28 : ℝ) = (10 * (p.M ^ 3 * ‖P‖)) from @Rules.Scale.linear aux1_28
                          (p.M ^ 3 * ‖P‖) false 10 0 aux1_30)];
                      let aux1_32 := aux1_4.1 (aux1_6.1 aux1_25) (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revLe
                          (@RealTerm.le ‖P‖ ((0 : ℝ))) (p.M ^ 3 * ‖P‖) ((0 : ℝ)) (aux1_26.1 (aux1_27.1
                          (@chainWW ((0 : ℝ)) aux1_21 p.M (show (((0 : ℝ)) : ℝ) ≤ aux1_21 from by linarith only [
                          (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from (@Rules.nat_rules p.q).1),
                          (show (aux1_21 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_23)]) aux1_19.2))) aux1_31));
                      let aux1_33 : ℝ := @Rules.L true aux1_9;
                      let aux1_34 : ℝ := @Rules.L true aux1_8;
                      let aux1_35 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                      let aux1_36 : ℝ := @Rules.L true aux1_5;
                      let aux1_37 : ℝ := @Rules.L true (p.M ^ 3);
                      let aux1_38 : ℝ := @Rules.Scale.K true 1000000 1;
                      let aux1_39 : ℝ := @Rules.L true aux1_11;
                      let aux1_40 : ℝ := @Rules.Scale.K true 2 1;
                      let aux1_41 : ℝ := @Rules.Scale.K true 15625 1;
                      let aux1_42 : ℝ := @Rules.Scale.K true 125 1;
                      let aux1_43 : ℝ := @Rules.Scale.K true 1000 1;
                      let aux1_44 : ℝ := @Rules.Scale.K true 10 1;
                      let aux1_45 : ℝ := @Rules.Scale.K true 5 1;
                      let aux1_46 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                      let aux1_47 : ℝ := @Rules.L true aux1_21;
                      let aux1_48 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                      let aux1_49 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
                      let aux1_50 : ℝ := @Rules.L true aux1_28;
                      show False from by
                          have normalize0 := (show (aux1_44 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_40) + aux1_45)
                              from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
                          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                          linarith only [(show (aux1_3 : ℝ) = (aux1_1 + (@Rules.L true ‖P‖))
                              from aux1_4.2.2.2.2.2.2.2.2.2.2.1 aux1_32), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                              (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                              (show (aux1_34 : ℝ) = aux1_33 from @Rules.compareEq true aux1_8 aux1_9 aux1_17),
                              (show (aux1_33 : ℝ) = (500 * aux1_35) from aux1_10.2.1),
                              (show (aux1_1 : ℝ) = (60 * aux1_36) from aux1_6.2.1),
                              (show (aux1_37 : ℝ) = (3 * (@Rules.L true p.M)) from aux1_27.2.2.1),
                              (show (aux1_39 : ℝ) = aux1_38 from @Rules.Scale.liftUnit true aux1_11 false 1000000 1 aux1_12),
                              (show (aux1_38 : ℝ) = ((6 * aux1_40) + aux1_41)
                              from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                              (show (aux1_43 : ℝ) = ((3 * aux1_40) + aux1_42)
                              from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl), normalize0,
                              (show (aux1_40 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                              (show (aux1_41 : ℝ) = (6 * aux1_45) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                              (show (aux1_42 : ℝ) = (3 * aux1_45) from @Rules.Scale.Kpower true 125 3 5 rfl),
                              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_45) from
                              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                              (show (aux1_39 : ℝ) ≤ aux1_46 from @liftLe true aux1_11 (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_13),
                              (show (aux1_46 : ℝ) ≤ aux1_35 from @liftLe true (((↑p.q : ℝ) : ℝ))
                              (((↑p.B : ℝ) : ℝ)) aux1_16 aux1_15), (show (aux1_47 : ℝ) ≤
                              (@Rules.L true p.M) from @liftLe true aux1_21 p.M aux1_19.2 aux1_24),
                              (show (aux1_47 : ℝ) = (aux1_46 + aux1_43) from
                              (@Rules.Scale.lift true aux1_21 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_22 rfl).1 aux1_15),
                              (show (aux1_34 : ℝ) ≤ aux1_48 from @liftLe true aux1_8 (((↑p.m : ℝ) : ℝ)) aux1_20 aux1_18),
                              (show (aux1_49 : ℝ) = (aux1_37 + (@Rules.L true ‖P‖)) from aux1_26.2.2.2.2.2.1 aux1_31),
                              (show (aux1_50 : ℝ) = (aux1_49 + aux1_44) from
                              (@Rules.Scale.lift true aux1_28 (p.M ^ 3 * ‖P‖) false 10 1 aux1_30 rfl).1 aux1_31),
                              (show (aux1_36 : ℝ) = (aux1_48 + (@Rules.L true p.M)) from aux1_7.2.2.2.2.2.2.2.2.2.2.1 aux1_25),
                              (show (aux1_3 : ℝ) < aux1_50 from @liftLt true aux1_2 aux1_28 aux1_29 aux1_32)]))
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 * ‖P‖ : ℝ);
        show False from by linarith only [(show (aux1_0 : ℝ) < ((0 : ℝ)) from @Asym.realNLe 0 aux1_0 premise1),
            (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from (((((@Rules.mul_rules true ((((↑p.m : ℝ) * p.M) ^ 60 : ℝ)) ‖P‖).2).2).2).2).1
            ((@Rules.powEvenRules (((↑p.m : ℝ) * p.M : ℝ)) 60 (@Rules.powEven 30)).1) (norm_nonneg P))]))

/- If `u` is the support function of the letter body, we can pay for
everything controlled by the length of a move using the free knowledge body
whose support is the max on the right. -/
set_option maxRecDepth 10000 in
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates p).2.2.1.le) (by positivity))
      _ ≤ _ := by
        exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
            let aux1_1 : ℝ := @Rules.L true aux1_0;
            let aux1_2 := ((Params.lower p).2).2;
            let aux1_3 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
            let aux1_4 := @Rules.Scale.nat 1000000;
            let aux1_5 := @Rules.Scale.linear aux1_3 1 false 1000000 0 aux1_4;
            let aux1_6 := show (((0 : ℝ)) : ℝ) < aux1_3 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show (aux1_3 : ℝ) = (1000000 * 1) from aux1_5)];
            let aux1_7 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
            let aux1_8 := @chainSW ((0 : ℝ)) aux1_3 (((↑p.q : ℝ) : ℝ)) aux1_6 aux1_7;
            let aux1_9 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
            let aux1_10 := @Rules.Scale.linear aux1_0 (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_9;
            let aux1_11 := show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ))
                from aux1_8), (show (aux1_0 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_10)];
            let aux1_12 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
            let aux1_13 : ℝ := @Rules.L true aux1_12;
            let aux1_14 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
            let aux1_15 : ℝ := @Rules.L true aux1_14;
            let aux1_16 := @Rules.nat_pow p.B 500;
            let aux1_17 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
            let aux1_18 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
            let aux1_19 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
            let aux1_20 : ℝ := @Rules.L true aux1_19;
            let aux1_21 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 : ℝ);
            let aux1_22 : ℝ := @Rules.L true aux1_21;
            let aux1_23 := (@Rules.npowLit true aux1_19 40 rfl).2;
            let aux1_24 : ℝ := @Rules.L true (p.M ^ 4);
            let aux1_25 : ℝ := ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ : ℝ);
            let aux1_26 : ℝ := @Rules.L true aux1_25;
            let aux1_27 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
            let aux1_28 : ℝ := @Rules.L true aux1_27;
            let aux1_29 := @Rules.inv_rules true ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ));
            let aux1_30 : ℝ := @Rules.Scale.K true 20 1;
            let aux1_31 : ℝ := @Rules.Scale.K true 2 1;
            let aux1_32 : ℝ := @Rules.Scale.K true 5 1;
            let aux1_33 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
            let aux1_34 : ℝ := @Rules.L true aux1_33;
            let aux1_35 := @Rules.Scale.linear aux1_27 aux1_33 false 1 0 (@Rules.Scale.left 1 aux1_33 false 1 1 @Rules.Scale.one);
            let aux1_36 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
            let aux1_37 : ℝ := @Rules.L true aux1_36;
            let aux1_38 := @Rules.inv_rules true aux1_36;
            let aux1_39 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
            let aux1_40 : ℝ := @Rules.L true aux1_39;
            let aux1_41 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
            let aux1_42 : ℝ := @Rules.L true aux1_41;
            let aux1_43 : ℝ := @Rules.Scale.K true 10 1;
            let aux1_44 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
            let aux1_45 : ℝ := @Rules.L true aux1_44;
            let aux1_46 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
            let aux1_47 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
            let aux1_48 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
            let aux1_49 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
            let aux1_50 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
            let aux1_51 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
            let aux1_52 := @Monomial.Proof.single aux1_46;
            let aux1_53 : ℝ := @Rules.Scale.K true 4 1;
            let aux1_54 : ℝ := @Rules.Scale.K true 1000000 1;
            let aux1_55 : ℝ := @Rules.L true aux1_3;
            let aux1_56 : ℝ := @Rules.Scale.K true 15625 1;
            let aux1_57 : ℝ := @Rules.Scale.K true 125 1;
            let aux1_58 : ℝ := @Rules.Scale.K true 1000 1;
            let aux1_59 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
            let aux1_60 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
            let aux1_61 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
            let aux1_62 : ℝ := @Rules.L true aux1_61;
            let aux1_63 : ℝ := (20 / (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * p.M ^ 4 * ((1 + p.M) * Q.ofLp 0) : ℝ);
            let aux1_64 : ℝ := @Rules.L true aux1_63;
            let aux1_65 : ℝ := (20 / (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * p.M ^ 4 : ℝ);
            let aux1_66 : ℝ := @Rules.L true aux1_65;
            let aux1_67 : ℝ := (1 + p.M) * Q.ofLp 0;
            let aux1_68 : ℝ := @Rules.L true aux1_67;
            let aux1_69 := ((((((@Rules.mul_rules true aux1_65 aux1_67).2).2).2).2).2).2;
            let aux1_70 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 * Q.ofLp 0 : ℝ);
            let aux1_71 := @Rules.mul_rules true aux1_21 (Q.ofLp 0);
            let aux1_72 := @And.left (0 < Q.ofLp 0) (Q.ofLp 1 / Q.ofLp 0 ∈ Set.Ioo c.Ix.lo c.Ix.hi) h;
            let aux1_73 := @Asym.realNLe aux1_63 aux1_70 premise1;
            let aux1_74 := @chainWS ((0 : ℝ)) aux1_70 aux1_63 (aux1_71.2.2.2.2.1 ((@Rules.powEvenRules aux1_19 40
                (@Rules.powEven 20)).1) (@RealTerm.weaken ((0 : ℝ)) (Q.ofLp 0) aux1_72)) aux1_73;
            let aux1_75 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
            let aux1_76 := @Asym.natLe (p.B ^ 500) p.m aux1_2.1;
            let aux1_77 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_8 aux1_60;
            let aux1_78 := @chainSW ((0 : ℝ)) aux1_12 aux1_14 (aux1_18.1 aux1_77) (@RealTerm.eqGe aux1_14 aux1_12 aux1_16);
            let aux1_79 : ℝ := @Rules.L true (1 + p.M);
            let aux1_80 : ℝ := @Rules.L true (Q.ofLp 0);
            let aux1_81 := @Rules.mul_rules true (1 + p.M) (Q.ofLp 0);
            let aux1_82 := @Rules.add_rule 1 p.M;
            let aux1_83 := show (((0 : ℝ)) : ℝ) < (1 + p.M) from by linarith only [
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (((0 : ℝ)) : ℝ) ≤ p.M
                from @chainWW ((0 : ℝ)) aux1_0 p.M (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
                (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from (@Rules.nat_rules p.q).1),
                (show (aux1_0 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_10)]) aux1_2.2),
                (show ((1 + p.M) : ℝ) = (1 + p.M) from aux1_82)];
            let aux1_84 := aux1_81.1 aux1_83 aux1_72;
            let aux1_85 : ℝ := (20 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ : ℝ);
            let aux1_86 : ℝ := @Rules.L true aux1_85;
            let aux1_87 := ((((((@Rules.mul_rules true ((20 / (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ))
                (p.M ^ 4)).2).2).2).2).2).2;
            let aux1_88 : ℝ := @Rules.L true aux1_47;
            let aux1_89 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
            let aux1_90 := @chainSW ((0 : ℝ)) aux1_14 (((↑p.m : ℝ) : ℝ)) aux1_78 aux1_76;
            let aux1_91 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M;
            let aux1_92 := aux1_91.1 aux1_90 (@chainSW ((0 : ℝ)) aux1_0 p.M aux1_11 aux1_2.2);
            let aux1_93 := @Rules.Scale.left 20 aux1_25 false 20 1 (@Rules.Scale.nat 20);
            let aux1_94 := show (((0 : ℝ)) : ℝ) < aux1_25 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_85
                from @RealTerm.notLe aux1_85 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_85 ((0 : ℝ))) aux1_65 ((0 : ℝ)) (@skipGuard
                (@RealTerm.le aux1_85 ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) (p.M ^ 4))
                (@RealTerm.le aux1_65 ((0 : ℝ))) aux1_87.1 ((@Rules.powEvenRules p.M 4 (@Rules.powEven 2)).1))
                (@RealTerm.notLe aux1_65 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_65 ((0 : ℝ))) aux1_63 ((0 : ℝ)) (@skipGuard
                (@RealTerm.le aux1_65 ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux1_67) (@RealTerm.le aux1_63 ((0 : ℝ))) aux1_69.1
                (@RealTerm.weaken ((0 : ℝ)) aux1_67 aux1_84)) aux1_74)))), (show (aux1_85 : ℝ) = (20 * aux1_25)
                from @Rules.Scale.linear aux1_85 aux1_25 false 20 0 aux1_93)];
            let aux1_95 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_47;
            let aux1_96 : ℝ := @Rules.L true aux1_70;
            let aux1_97 := aux1_71.1 (aux1_23.1 aux1_92) aux1_72;
            show False from by
                have normalize0 := (show (aux1_43 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_31) + aux1_32)
                    from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
                simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                have normalize1 := (show (aux1_79 : ℝ) ≤ ((@Rules.L true p.M) + ((↑(1 : ℕ) : ℝ) *
                    (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (1 + p.M) p.M aux1_83
                    (show ((1 + p.M) : ℝ) ≤ (2 * p.M) from by linarith only [(show ((1 + p.M) : ℝ) = (1 + p.M) from aux1_82),
                    (show (1 : ℝ) ≤ p.M from by linarith only [(show ((1000000000 * 1) : ℝ) ≤ p.M
                    from @chainWW (1000000000 * 1) aux1_0 p.M (show ((1000000000 * 1) : ℝ) ≤ aux1_0 from by linarith only [
                    (show ((1000000 * 1) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from @chainWW (1000000 * 1) aux1_3 (((↑p.q : ℝ) : ℝ))
                    (@RealTerm.eqGe aux1_3 (1000000 * 1) aux1_5) aux1_7), (show (aux1_0 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ)))
                    from aux1_10)]) aux1_2.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
                simp only [Nat.cast_zero, Nat.cast_one] at normalize1
                linarith only [(show (aux1_1 : ℝ) ≤ (@Rules.L true p.M) from @liftLe true aux1_0 p.M aux1_2.2 aux1_11),
                    (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                    (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_15 : ℝ) = aux1_13
                    from @Rules.compareEq true aux1_14 aux1_12 aux1_16), (show (aux1_13 : ℝ) = (500 * aux1_17) from aux1_18.2.1),
                    (show (aux1_22 : ℝ) = (40 * aux1_20) from aux1_23.2.1),
                    (show (aux1_24 : ℝ) = (4 * (@Rules.L true p.M)) from (((@Rules.npowLit true p.M 4 rfl).2).2).1),
                    (show (aux1_26 : ℝ) = (-aux1_28) from aux1_29.1), (show (aux1_30 : ℝ) = ((2 * aux1_31) + aux1_32)
                    from @Rules.Scale.Kproduct true 20 2 2 5 rfl rfl), (show (aux1_28 : ℝ) = aux1_34
                    from @Rules.compareEq true aux1_27 aux1_33 aux1_35), (show (aux1_31 : ℝ) =
                    (@Rules.L true 2) from @Rules.Scale.K2 true), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_32) from
                    (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (aux1_34 : ℝ) = (-aux1_37) from aux1_38.1),
                    (show (aux1_40 : ℝ) = aux1_42 from @Rules.compareEq true aux1_39 aux1_41
                    (@Rules.nat_mul (4 * p.m) p.B)), normalize0, (show (aux1_42 : ℝ) = aux1_45
                    from @Rules.compareEq true aux1_41 aux1_44 (@Monomial.Proof.dist
                    (((↑p.B : ℝ) : ℝ)) aux1_46 aux1_47 aux1_41 aux1_44 (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast
                    (4 * p.m) : ℝ) : ℝ)) aux1_41 aux1_48 (@Monomial.Proof.merge
                    (((↑p.B : ℝ) : ℝ)) aux1_46 aux1_49 aux1_50 aux1_48 aux1_51 aux1_52
                    (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_50 aux1_50 (@Monomial.Proof.left aux1_50)))
                    (@Monomial.Proof.merge aux1_46 (((↑p.B : ℝ) : ℝ)) aux1_50 aux1_49 aux1_48 aux1_52 aux1_51
                    (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_50 1 aux1_50 (@Monomial.Proof.right aux1_50))))
                    (@Monomial.Proof.rfl' aux1_44) (@Rules.nat_mul 4 p.m))),
                    (show (aux1_53 : ℝ) = (2 * aux1_31) from @Rules.Scale.Kpower true 4 2 2 rfl),
                    (show (aux1_55 : ℝ) = aux1_54 from @Rules.Scale.liftUnit true aux1_3 false 1000000 1 aux1_4),
                    (show (aux1_54 : ℝ) = ((6 * aux1_31) + aux1_56) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                    (show (aux1_58 : ℝ) = ((3 * aux1_31) + aux1_57) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
                    (show (aux1_56 : ℝ) = (6 * aux1_32) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                    (show (aux1_57 : ℝ) = (3 * aux1_32) from @Rules.Scale.Kpower true 125 3 5 rfl),
                    (show (aux1_55 : ℝ) ≤ aux1_59 from @liftLe true aux1_3 (((↑p.q : ℝ) : ℝ)) aux1_7 aux1_6),
                    (show (aux1_59 : ℝ) ≤ aux1_17 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_60 aux1_8),
                    (show (aux1_62 : ℝ) = (aux1_59 + aux1_43) from (@Rules.Scale.lift true aux1_61 (((↑p.q : ℝ) : ℝ)) false 10 1
                    (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)) rfl).1 aux1_8),
                    (show (aux1_1 : ℝ) = (aux1_59 + aux1_58) from (@Rules.Scale.lift true aux1_0
                    (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_9 rfl).1 aux1_8), (show (aux1_64 : ℝ) = (aux1_66 + aux1_68)
                    from aux1_69.2.2.2.2.1 aux1_74), (show (aux1_15 : ℝ) ≤ aux1_75
                    from @liftLe true aux1_14 (((↑p.m : ℝ) : ℝ)) aux1_76 aux1_78),
                    (show (aux1_68 : ℝ) = (aux1_79 + aux1_80) from aux1_81.2.2.2.2.2.2.2.2.2.2.1 aux1_84),
                    (show (aux1_66 : ℝ) = (aux1_86 + aux1_24) from aux1_87.2.2.2.2.1 (@RealTerm.notLe aux1_65 ((0 : ℝ)) (@revLe
                    (@RealTerm.le aux1_65 ((0 : ℝ))) aux1_63 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_65 ((0 : ℝ)))
                    (@RealTerm.le ((0 : ℝ)) aux1_67) (@RealTerm.le aux1_63 ((0 : ℝ))) aux1_69.1
                    (@RealTerm.weaken ((0 : ℝ)) aux1_67 aux1_84)) aux1_74))),
                    (show (aux1_88 : ℝ) = (aux1_75 + aux1_53) from (@Rules.Scale.lift true aux1_47
                    (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_89 rfl).1 aux1_90), (show (aux1_20 : ℝ) = (aux1_75 +
                    (@Rules.L true p.M)) from aux1_91.2.2.2.2.2.2.2.2.2.2.1 aux1_92),
                    (show (aux1_86 : ℝ) = (aux1_26 + aux1_30) from (@Rules.Scale.lift true aux1_85 aux1_25 false 20 1 aux1_93
                    rfl).1 aux1_94), (show (aux1_45 : ℝ) = (aux1_17 + aux1_88)
                    from aux1_95.2.2.2.2.2.2.2.2.2.2.1 (aux1_95.1 aux1_77 (show (((0 : ℝ)) : ℝ) < aux1_47 from by linarith only [
                    (show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from aux1_90),
                    (show (aux1_47 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_47
                    (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_89)]))), (show (aux1_96 : ℝ) < aux1_64
                    from @liftLt true aux1_70 aux1_63 aux1_73 aux1_97), (show (aux1_96 : ℝ) = (aux1_22 + aux1_80)
                    from aux1_71.2.2.2.2.2.2.2.2.2.2.1 aux1_97), (show (aux1_37 : ℝ) = (aux1_62 + aux1_40)
                    from (((((((((((@Rules.mul_rules true aux1_61 aux1_39).2).2).2).2).2).2).2).2).2).2).1
                    (@RealTerm.notLe aux1_36 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_36 ((0 : ℝ))) aux1_33 ((0 : ℝ)) aux1_38.2.2.2.2
                    (@chainSW ((0 : ℝ)) aux1_27 aux1_33 (@RealTerm.notLe aux1_27 ((0 : ℝ)) (@revLe
                    (@RealTerm.le aux1_27 ((0 : ℝ))) aux1_25 ((0 : ℝ)) aux1_29.2.2.2.2 aux1_94))
                    (@RealTerm.eqLe aux1_27 aux1_33 aux1_35))))), normalize1]))
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_3 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_4 : ℝ := @Rules.L true aux1_3;
        let aux1_5 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_3;
        let aux1_6 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_7 := @Rules.Scale.nat 1000000;
        let aux1_8 := show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_6 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_6 1 false 1000000 0 aux1_7)];
        let aux1_9 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
        let aux1_10 := @chainSW ((0 : ℝ)) aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_8 aux1_9;
        let aux1_11 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
        let aux1_12 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_10 aux1_11;
        let aux1_13 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_14 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_15 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_16 := @Rules.nat_pow p.B 500;
        let aux1_17 := @chainSW ((0 : ℝ)) aux1_14 aux1_13 (aux1_15.1 aux1_12) (@RealTerm.eqGe aux1_13 aux1_14 aux1_16);
        let aux1_18 := ((Params.lower p).2).2;
        let aux1_19 := @Asym.natLe (p.B ^ 500) p.m aux1_18.1;
        let aux1_20 := @chainSW ((0 : ℝ)) aux1_13 (((↑p.m : ℝ) : ℝ)) aux1_17 aux1_19;
        let aux1_21 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
        let aux1_22 : ℝ := @Rules.L true aux1_14;
        let aux1_23 : ℝ := @Rules.L true aux1_13;
        let aux1_24 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
        let aux1_25 : ℝ := @Rules.L true aux1_24;
        let aux1_26 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 : ℝ);
        let aux1_27 : ℝ := @Rules.L true aux1_26;
        let aux1_28 := (@Rules.npowLit true aux1_24 60 rfl).2;
        let aux1_29 : ℝ := @Rules.L true (p.M ^ 4);
        let aux1_30 := ((@Rules.npowLit true p.M 4 rfl).2).2;
        let aux1_31 : ℝ := ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ : ℝ);
        let aux1_32 : ℝ := @Rules.L true aux1_31;
        let aux1_33 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_34 : ℝ := @Rules.L true aux1_33;
        let aux1_35 := @Rules.inv_rules true ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ));
        let aux1_36 : ℝ := @Rules.Scale.K true 20 1;
        let aux1_37 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_38 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_39 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_40 : ℝ := @Rules.L true aux1_39;
        let aux1_41 := @Rules.Scale.linear aux1_33 aux1_39 false 1 0 (@Rules.Scale.left 1 aux1_39 false 1 1 @Rules.Scale.one);
        let aux1_42 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_43 : ℝ := @Rules.L true aux1_42;
        let aux1_44 := @Rules.inv_rules true aux1_42;
        let aux1_45 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_46 : ℝ := @Rules.L true aux1_45;
        let aux1_47 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_48 : ℝ := @Rules.L true aux1_47;
        let aux1_49 : ℝ := @Rules.Scale.K true 10 1;
        let aux1_50 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_51 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_52 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_53 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_54 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_55 := @Monomial.Proof.single aux1_50;
        let aux1_56 : ℝ := @Rules.Scale.K true 4 1;
        let aux1_57 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_58 : ℝ := @Rules.L true aux1_6;
        let aux1_59 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_60 : ℝ := @Rules.Scale.K true 125 1;
        let aux1_61 : ℝ := @Rules.Scale.K true 1000 1;
        let aux1_62 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_63 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
        let aux1_64 : ℝ := @Rules.L true aux1_63;
        let aux1_65 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
        let aux1_66 := @Rules.Scale.linear aux1_63 (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_65;
        let aux1_67 : ℝ := (20 / (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * p.M ^ 4 : ℝ);
        let aux1_68 : ℝ := @Rules.L true aux1_67;
        let aux1_69 : ℝ := (20 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ : ℝ);
        let aux1_70 : ℝ := @Rules.L true aux1_69;
        let aux1_71 := (((((((((@Rules.mul_rules true ((20 / (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ))
            (p.M ^ 4)).2).2).2).2).2).2).2).2).2;
        let aux1_72 := @Asym.realNLe aux1_67 aux1_26 premise1;
        let aux1_73 := @chainWS ((0 : ℝ)) aux1_26 aux1_67 ((@Rules.powEvenRules aux1_24 60 (@Rules.powEven 30)).1) aux1_72;
        let aux1_74 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_75 : ℝ := @Rules.L true aux1_74;
        let aux1_76 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
        let aux1_77 := @Rules.Scale.left 20 aux1_31 false 20 1 (@Rules.Scale.nat 20);
        let aux1_78 : ℝ := (p.M ^ 4 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ : ℝ);
        let aux1_79 := (@Rules.powEvenRules p.M 4 (@Rules.powEven 2)).1;
        let aux1_80 : ℝ := (20 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ * (p.M ^ 4 * 1) : ℝ);
        let aux1_81 : ℝ := (20 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)))⁻¹ * 1 : ℝ);
        let aux1_82 := @Monomial.Proof.single (p.M ^ 4);
        let aux1_83 := @Monomial.Proof.single aux1_69;
        let aux1_84 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M;
        let aux1_85 := aux1_84.1 aux1_20 (@RealTerm.notLe p.M ((0 : ℝ)) (@revEq
            (@RealTerm.le p.M ((0 : ℝ))) (p.M ^ 4) ((0 : ℝ)) (aux1_30.2 (@chainWW ((0 : ℝ)) aux1_63 p.M
            (show (((0 : ℝ)) : ℝ) ≤ aux1_63 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from
            (@Rules.nat_rules p.q).1), (show (aux1_63 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_66)]) aux1_18.2))
            (@RealTerm.notLe (p.M ^ 4) ((0 : ℝ)) (@revEq (@RealTerm.le (p.M ^ 4) ((0 : ℝ))) aux1_67 ((0 : ℝ))
            (aux1_71.1 aux1_79) aux1_73))));
        show False from by
            have normalize0 := (show (aux1_49 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_37) + aux1_38)
                from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_1 : ℝ) = (aux1_2 + aux1_4) from aux1_5.2.2.2.2.2.2.2.2.2.2.1 (aux1_5.1 aux1_12
                (show (((0 : ℝ)) : ℝ) < aux1_3 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from aux1_20),
                (show (aux1_3 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_3
                (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_21)]))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                (show (aux1_23 : ℝ) = aux1_22 from @Rules.compareEq true aux1_13 aux1_14 aux1_16),
                (show (aux1_27 : ℝ) = (60 * aux1_25) from aux1_28.2.1), (show (aux1_22 : ℝ) = (500 * aux1_2) from aux1_15.2.1),
                (show (aux1_29 : ℝ) = (4 * (@Rules.L true p.M)) from aux1_30.1), (show (aux1_32 : ℝ) = (-aux1_34) from aux1_35.1),
                (show (aux1_36 : ℝ) = ((2 * aux1_37) + aux1_38) from @Rules.Scale.Kproduct true 20 2 2 5 rfl rfl),
                (show (aux1_34 : ℝ) = aux1_40 from @Rules.compareEq true aux1_33 aux1_39 aux1_41),
                (show (aux1_37 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_38) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                (show (aux1_40 : ℝ) = (-aux1_43) from aux1_44.1), (show (aux1_46 : ℝ) = aux1_48
                from @Rules.compareEq true aux1_45 aux1_47 (@Rules.nat_mul (4 * p.m) p.B)), normalize0,
                (show (aux1_48 : ℝ) = aux1_1 from @Rules.compareEq true aux1_47 aux1_0
                (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_50 aux1_3 aux1_47 aux1_0
                (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_47 aux1_51
                (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_50 aux1_52 aux1_53 aux1_51 aux1_54 aux1_55
                (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_53 aux1_53 (@Monomial.Proof.left aux1_53)))
                (@Monomial.Proof.merge aux1_50 (((↑p.B : ℝ) : ℝ)) aux1_53 aux1_52 aux1_51 aux1_55 aux1_54
                (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_53 1 aux1_53 (@Monomial.Proof.right aux1_53))))
                (@Monomial.Proof.rfl' aux1_0) (@Rules.nat_mul 4 p.m))), (show (aux1_56 : ℝ) = (2 * aux1_37)
                from @Rules.Scale.Kpower true 4 2 2 rfl), (show (aux1_58 : ℝ) = aux1_57
                from @Rules.Scale.liftUnit true aux1_6 false 1000000 1 aux1_7),
                (show (aux1_57 : ℝ) = ((6 * aux1_37) + aux1_59) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                (show (aux1_61 : ℝ) = ((3 * aux1_37) + aux1_60) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
                (show (aux1_59 : ℝ) = (6 * aux1_38) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                (show (aux1_60 : ℝ) = (3 * aux1_38) from @Rules.Scale.Kpower true 125 3 5 rfl),
                (show (aux1_58 : ℝ) ≤ aux1_62 from @liftLe true aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_9 aux1_8),
                (show (aux1_62 : ℝ) ≤ aux1_2 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_11 aux1_10),
                (show (aux1_64 : ℝ) ≤ (@Rules.L true p.M) from @liftLe true aux1_63 p.M aux1_18.2
                (show (((0 : ℝ)) : ℝ) < aux1_63 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_10),
                (show (aux1_63 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_66)])),
                (show (aux1_68 : ℝ) = (aux1_70 + aux1_29) from aux1_71.2.1 aux1_73),
                (show (aux1_75 : ℝ) = (aux1_62 + aux1_49) from (@Rules.Scale.lift true aux1_74 (((↑p.q : ℝ) : ℝ)) false 10 1
                (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)) rfl).1 aux1_10),
                (show (aux1_64 : ℝ) = (aux1_62 + aux1_61) from (@Rules.Scale.lift true aux1_63
                (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_65 rfl).1 aux1_10), (show (aux1_23 : ℝ) ≤ aux1_76
                from @liftLe true aux1_13 (((↑p.m : ℝ) : ℝ)) aux1_19 aux1_17),
                (show (aux1_70 : ℝ) = (aux1_32 + aux1_36) from (@Rules.Scale.lift true aux1_69 aux1_31 false 20 1 aux1_77 rfl).1
                (@RealTerm.notLe aux1_31 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_31 ((0 : ℝ))) aux1_78 ((0 : ℝ))
                (((((((@Rules.mul_rules true (p.M ^ 4) aux1_31).2).2).2).2).2).1 aux1_79)
                (show (((0 : ℝ)) : ℝ) < aux1_78 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_67 from aux1_73),
                (show (aux1_67 : ℝ) = (20 * aux1_78) from @Monomial.Proof.dist (p.M ^ 4) aux1_69 (20 * aux1_31) aux1_67
                (20 * aux1_78) (@Monomial.Proof.join ((p.M ^ 4 * (20 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast
                (4 * p.m * p.B) : ℝ)))⁻¹) : ℝ)) aux1_67 aux1_80 (@Monomial.Proof.merge (p.M ^ 4) aux1_69
                (p.M ^ 4 * 1) aux1_81 aux1_80 aux1_82 aux1_83 (@Monomial.Proof.takeR aux1_69 (p.M ^ 4 * 1) 1 (p.M ^ 4 * 1)
                (@Monomial.Proof.right (p.M ^ 4 * 1)))) (@Monomial.Proof.merge aux1_69 (p.M ^ 4) aux1_81
                (p.M ^ 4 * 1) aux1_80 aux1_83 aux1_82 (@Monomial.Proof.takeL aux1_69 1 (p.M ^ 4 * 1) (p.M ^ 4 * 1)
                (@Monomial.Proof.left (p.M ^ 4 * 1))))) (@Monomial.Proof.scale (p.M ^ 4) 20 aux1_31 aux1_78
                (@Monomial.Proof.rfl' aux1_78)) (@Rules.Scale.linear aux1_69 aux1_31 false 20 0 aux1_77))])))),
                (show (aux1_4 : ℝ) = (aux1_76 + aux1_56) from (@Rules.Scale.lift true aux1_3
                (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_21 rfl).1 aux1_20), (show (aux1_25 : ℝ) = (aux1_76 +
                (@Rules.L true p.M)) from aux1_84.2.2.2.2.2.2.2.2.2.2.1 aux1_85),
                (show (aux1_27 : ℝ) < aux1_68 from @liftLt true aux1_26 aux1_67 aux1_72 (aux1_28.1 aux1_85)),
                (show (aux1_43 : ℝ) = (aux1_75 + aux1_46) from (((((((((((@Rules.mul_rules true aux1_74
                aux1_45).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe aux1_42 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_42 ((0 : ℝ))) aux1_39 ((0 : ℝ)) aux1_44.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_33 aux1_39
                (@RealTerm.notLe aux1_33 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_33 ((0 : ℝ))) aux1_31 ((0 : ℝ)) aux1_35.2.2.2.2
                (@RealTerm.notLe aux1_31 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_31 ((0 : ℝ))) aux1_78 ((0 : ℝ))
                (((((((@Rules.mul_rules true (p.M ^ 4) aux1_31).2).2).2).2).2).1 aux1_79)
                (show (((0 : ℝ)) : ℝ) < aux1_78 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_67 from aux1_73),
                (show (aux1_67 : ℝ) = (20 * aux1_78) from @Monomial.Proof.dist (p.M ^ 4) aux1_69 (20 * aux1_31) aux1_67
                (20 * aux1_78) (@Monomial.Proof.join ((p.M ^ 4 * (20 * (1 / (10 * (↑p.q : ℝ) * (Nat.cast
                (4 * p.m * p.B) : ℝ)))⁻¹) : ℝ)) aux1_67 aux1_80 (@Monomial.Proof.merge (p.M ^ 4) aux1_69
                (p.M ^ 4 * 1) aux1_81 aux1_80 aux1_82 aux1_83 (@Monomial.Proof.takeR aux1_69 (p.M ^ 4 * 1) 1 (p.M ^ 4 * 1)
                (@Monomial.Proof.right (p.M ^ 4 * 1)))) (@Monomial.Proof.merge aux1_69 (p.M ^ 4) aux1_81
                (p.M ^ 4 * 1) aux1_80 aux1_83 aux1_82 (@Monomial.Proof.takeL aux1_69 1 (p.M ^ 4 * 1) (p.M ^ 4 * 1)
                (@Monomial.Proof.left (p.M ^ 4 * 1))))) (@Monomial.Proof.scale (p.M ^ 4) 20 aux1_31 aux1_78
                (@Monomial.Proof.rfl' aux1_78)) (@Rules.Scale.linear aux1_69 aux1_31 false 20 0 aux1_77))])))))
                (@RealTerm.eqLe aux1_33 aux1_39 aux1_41)))))]))

theorem Grid.peel
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  add P Q := by
    unfold Frame.h
    rw [c.ell_add, mul_add]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  wall := c.h_wall
  letter P := by
    by_cases h : c.Ix.interior P
    · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
        (hu P)
    · exact (c.h_wall P).trans (wx P h)
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates p]) hw.1.le]
  slow src dst fast P Q hs hd := by
    have h0 := le_max_of_le_left (c := p.V * Q 0) (hu Q)
    refine max_le ?_ h0
    by_cases he : 0 < c.ell (P + Q)
    · refine le_trans ?_ (c.pay wx Q)
      rw [mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ (rates p).2.2.1).mpr
      have cover := g.fan.inside_subset_cover
      linarith only [g.control_fast (cover _ hs) (cover _ hd) fast he]
    · linarith only [he, h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Theorem.lean -/
section

/- # Clock geometry theorem

For any clock pitch (the input geometry of one job), we provide a timed fan,
end bins, Peel profile, and speed control for tag propagation. -/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

open Fan (Bin)
open Geometry

variable {p : Params}

private theorem or_tiny {D : ℝ} {U : Cell} {region : Plane → Prop} {P : Momentum}
    (wall : ∀ x, ¬ region x → D * ‖x‖ ≤ U.support x)
    (h : ∀ᶠ x in P.rigid, U.support x ≤ 3 / 4) :
    ∀ᶠ x in P.rigid, region x ∨ D * ‖x‖ ≤ 1 :=
  h.mono fun x hx ↦ or_iff_not_imp_left.mpr fun h' ↦
    (wall x h').trans (hx.trans (by norm_num))

/- For each pitch there is a fan providing both Peel geometry and speed control. -/
theorem exists_geometry (j : Pitch p) :
    ∃ (n : ℕ) (fan : Fan n) (time : Bin n → ℝ) (ends : Finset (Bin n)),
      (Fintype.card (Bin n) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) ∧
      (∀ i j, time i - time j ≤ 4 / p.q) ∧
      (∃ h, PeelGeom p j.Ux.support fan.inside time ends h) ∧
      (∀ walls : Bin n → Cell,
        (∀ i P, P ∉ fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P) →
          Nonempty (Tag.Speed p (j.scene fan time ends walls))) := by
  let c : Frame p := ⟨j.Ix, j.Iy, j.Iw, j.triple⟩
  obtain ⟨g⟩ := c.exists_grid
  refine ⟨g.n, g.fan, g.time, g.ends, g.card_le, g.span,
    ⟨_, g.peel j.Ux.support_nonneg_apply j.wx⟩, fun walls hw ↦ ?_⟩
  apply Grid.speed_scene (g := g)
  exact {
    time := rfl
    ends := rfl
    anchor := or_tiny j.wy
    letter := or_tiny j.wx
    cone := by
      intro i P h
      simp only [g.fan.mem_cover_iff]
      apply (eventually_all_finite (g.fan.sides i).finite_toSet).mpr
      intro v hv
      exact (P.eventually_inner_ge_iff v 0).mono fun _ h' ↦ h'.mpr (h v hv)
    safe := fun {i} ↦ or_tiny (region := (· ∈ g.fan.inside i)) (hw i)
    endpoint := fun h ↦
      (j.Iw.stable_endpoint.eventually h).mono fun _ hx ↦ ClockSector.endpoint_of.mp hx
    rest := fun h ↦
      ((Momentum.stable_clockHoriz.and j.Iw.stable_endpoint.not).eventually h).mono
        fun _ hx ↦
          let hs := Momentum.clockHoriz_of.mp hx.1
          ⟨hs, fun hw ↦ hx.2 (ClockSector.endpoint_of.mpr ⟨hs, hw⟩)⟩
  }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

end

end
