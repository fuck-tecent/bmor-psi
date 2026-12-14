import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithScl
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PrimesRound

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Expansion.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/- Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. We expand positive and negative parts separately. -/

private def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h

private def signedDigit {n : ℕ} (x : ℤ) (i : Bool × Fin n) : Fin 2 :=
  digit n (if i.1 then x.toNat else (-x).toNat) i.2

private def coeff {n : ℕ} (i : Bool × Fin n) : ℤ :=
  if i.1 then 2 ^ i.2.val else -(2 ^ i.2.val)

private theorem coeff_abs {n : ℕ} (i : Bool × Fin n) : |coeff i| ≤ 2 ^ n := by
  have h : |coeff i| = 2 ^ i.2.val := by
    unfold coeff
    split <;> simp
  rw [h]
  exact pow_le_pow_right₀ (by norm_num) i.2.isLt.le

private theorem sum_signedDigit {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Bool × Fin n, ((signedDigit x i).val : ℤ) * coeff i = x := by
  rw [abs_lt] at hx
  have hp : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  have hn : (-x).toNat < 2 ^ n := by
    have : ((-x).toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signedDigit, coeff, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sum_digit hp, sum_digit hn]
  omega

open Module

private theorem sum_signedDigit_basis {I R : Type*} [Fintype I] [CommRing R]
    (b : Basis I ℤ R) (n : ℕ) (x : R) (hx : ∀ i, |b.repr x i| < 2 ^ n) :
    (∑ i : I × Bool × Fin n, coeff i.2 * b i.1 *
      (signedDigit (b.repr x i.1) i.2).val) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← sum_signedDigit _ (hx i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

open NumberField Filter Real

section

/- Uniform bit decomposition at log-width bound `B`. -/
structure Expansion (K : Type) [Field K] [NumberField K] (B : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  bit : Idx → 𝓞 K → 𝓞 K
  c : Idx → 𝓞 K
  bits (i x) : bit i x = 0 ∨ bit i x = 1
  card_le : Fintype.card Idx ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, c i * bit i x = x
  width (i) : WidthLE (c i) ((B : ℝ) ^ 2)

instance instExpansionFintype :
    {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {B : ℕ} → (self : Expansion K B) → Fintype self.Idx :=
  @Expansion.fintype

/- Existence of uniform bit expansions in any number field. -/
theorem expansion (K : Type) [Field K] [NumberField K] :
    ∀ᶠ B in atTop, Nonempty (Expansion K B) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis I ℤ (𝓞 K) := RingOfIntegers.basis K
  let C := widthCoordCost K
  have h : ∀ᶠ B : ℕ in atTop, exp (B + C) < 2 ^ (4 * B) ∧
      Fintype.card I * (2 * (4 * B)) ≤ B ^ 3 ∧
      2 ^ (4 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    exact (let aux0_0 := @Internal.Event.empty ℕ atTop;
        let aux0_1 : ℝ := @Asym.costOf 1048576 1;
        let aux0_2 : ℝ := @Asym.costOf 1048576 2;
        let aux0_3 : ℝ := @Asym.costOf 1048576 C;
        let aux0_4 := @Asym.idTendsto ℕ atTop;
        let aux0_5 := @Internal.Event.merge ℕ atTop aux0_0 aux0_0;
        let aux0_6 := @Internal.Event.merge ℕ atTop aux0_5 aux0_5;
        @Internal.enter ℕ atTop (fun premise1 => rexp (↑premise1 + C) < 2 ^ (4 * premise1) ∧ Fintype.card I * (2 *
            (4 * premise1)) ≤ premise1 ^ 3 ∧ 2 ^ (4 * premise1) ≤ rexp (↑premise1 ^ 2 - C)) (@Internal.Event.merge ℕ atTop aux0_0
            (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
            (@Internal.Event.merge ℕ atTop (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide false (@Asym.envelope
            (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 C))) 3 ((↑premise1 : ℝ)))
            (@Asym.natTop false (@Asym.envelope aux0_1 (@Asym.envelope aux0_2 aux0_3)) 3 ℕ atTop
            (fun premise1 => premise1) aux0_4)) (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide true (@Asym.envelope
            (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576
            (@Rules.L true ((↑(Fintype.card I) : ℝ)))))) 3 ((↑premise1 : ℝ))) (@Asym.natTop true (@Asym.envelope aux0_1
            (@Asym.envelope aux0_2 (@Asym.costOf 1048576 (@Rules.L true ((↑(Fintype.card I) : ℝ)))))) 3 ℕ atTop
            (fun premise1 => premise1) aux0_4))) (@Internal.Event.merge ℕ atTop
            (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope
            (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 C) (@Asym.costOf 1048576
            (@Rules.L false (@Rules.L false 2))))) 3 ((↑premise1 : ℝ))) (@Asym.natTop false (@Asym.envelope
            (@Asym.envelope aux0_1 aux0_2) (@Asym.envelope aux0_3 (@Asym.costOf 1048576 (@Rules.L false
            (@Rules.L false 2))))) 3 ℕ atTop (fun premise1 => premise1) aux0_4)) aux0_0)) aux0_6)
            (@Internal.Event.merge ℕ atTop aux0_6 aux0_6))) (fun premise1 => fun premise2 => ⟨Classical.byContradiction
            (fun premise3 => let aux3_0 : ℝ := @Rules.L false (2 ^ (4 * premise1));
        let aux3_1 : ℝ := (rexp (↑premise1 + C) : ℝ);
        let aux3_2 : ℝ := @Rules.L false aux3_1;
        let aux3_3 := (@Rules.pow_rules false 2 (4 * premise1)).2;
        let aux3_4 := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
        let aux3_5 := @Rules.log_one_rule false;
        let aux3_6 := @Rules.log_two_false;
        let aux3_7 : ℝ := @Asym.costOf 1048576 1;
        let aux3_8 : ℝ := @Asym.costOf 1048576 2;
        let aux3_9 : ℝ := @Asym.costOf 1048576 C;
        let aux3_10 : ℝ := @Asym.envelope aux3_8 aux3_9;
        let aux3_11 : ℝ := @Asym.envelope aux3_7 aux3_10;
        let aux3_12 : ℝ := @Rules.L false ((↑premise1 : ℝ));
        let aux3_13 : ℝ := @Rules.L false aux3_12;
        let aux3_14 : ℝ := @Rules.L false aux3_13;
        let aux3_15 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
            (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 C))) 3 ((↑premise4 : ℝ)))
            (@Asym.natTop false aux3_11 3 ℕ atTop (fun premise4 => premise4)
            (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.1;
        let aux3_16 := @Asym.wideTail false aux3_11 2 ((↑premise1 : ℝ)) aux3_15;
        let aux3_17 := @Asym.wideTail false aux3_11 1 aux3_12 aux3_16;
        let aux3_18 := @Asym.wideHead false aux3_11 0 aux3_14 (@Asym.wideTail false aux3_11 0 aux3_13 aux3_17);
        let aux3_19 : ℝ := (↑(4 * premise1) * Transcendence.Arith.Scl.Rules.L false 2 : ℝ);
        let aux3_20 : ℝ := (↑premise1 + C : ℝ);
        let aux3_21 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * (↑4 * ↑premise1) : ℝ);
        let aux3_22 : ℝ := (↑(4 * premise1) : ℝ);
        let aux3_23 : ℝ := (↑4 * ↑premise1 : ℝ);
        let aux3_24 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * (↑(4 * premise1) * 1) : ℝ);
        let aux3_25 : ℝ := Transcendence.Arith.Scl.Rules.L false 2 * 1;
        let aux3_26 : ℝ := (↑(4 * premise1) * 1 : ℝ);
        let aux3_27 := @Monomial.Proof.single (@Rules.L false 2);
        let aux3_28 := @Monomial.Proof.single aux3_22;
        let aux3_29 := @Monomial.Proof.rfl' aux3_21;
        let aux3_30 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * ↑premise1 : ℝ);
        let aux3_31 := @Asym.envelopeRight aux3_11 aux3_7 aux3_10 (@RealTerm.reflex aux3_11);
        let aux3_32 := @chainWS ((0 : ℝ)) aux3_11 aux3_13 (@RealTerm.weaken ((0 : ℝ)) aux3_11
            (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1
            (@Asym.envelopeLeft aux3_11 aux3_7 aux3_10 (@RealTerm.reflex aux3_11))).1)]))
            (@Asym.wideHead false aux3_11 1 aux3_13 aux3_17);
        let aux3_33 : ℝ := @Rules.L false (@Rules.L false 2);
        let aux3_34 : ℝ := @Rules.L false aux3_30;
        let aux3_35 := @Rules.mul_rules false (@Rules.L false 2) ((↑premise1 : ℝ));
        let aux3_36 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
            (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_6.1)];
        let aux3_37 := @chainWS ((0 : ℝ)) aux3_11 ((↑premise1 : ℝ)) (@RealTerm.weaken ((0 : ℝ)) aux3_11
            (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1
            (@Asym.envelopeLeft aux3_11 aux3_7 aux3_10 (@RealTerm.reflex aux3_11))).1)]))
            (@Asym.wideHead false aux3_11 3 ((↑premise1 : ℝ)) aux3_15);
        let aux3_38 : ℝ := (↑premise1 * 1 : ℝ);
        let aux3_39 := @Monomial.Proof.single ((↑premise1 : ℝ));
        let aux3_40 := @Monomial.Proof.right aux3_38;
        let aux3_41 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * (↑premise1 * 1) : ℝ);
        show False from by
            have normalize0 := (show ((@Rules.L false 1) : ℝ) < (aux3_33 + ((↑(1 : ℕ) : ℝ) *
                (@Rules.L false 2))) from @Rules.compareLt false false false 0 1 1 (@Rules.L false 2) @Rules.one_rule
                (show (1 : ℝ) < (2 * (@Rules.L false 2)) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
                (@Rules.L false 2)) from aux3_6.1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))
            simp only [Nat.cast_one] at normalize0
            linarith only [(show (aux3_0 : ℝ) ≤ aux3_2 from @liftLe false (2 ^ (4 * premise1)) aux3_1
                (@Asym.realNLt aux3_1 (2 ^ (4 * premise1)) premise3) (aux3_3.1 (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from aux3_4)]))),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L false 1) : ℝ) = ((0 : ℝ)) from aux3_5),
                (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_6.2), (show (aux3_11 : ℝ) < aux3_14 from aux3_18),
                (show (aux3_0 : ℝ) = aux3_19 from aux3_3.2.1), (show (aux3_2 : ℝ) = aux3_20 from (@Rules.exp_false aux3_20).2),
                (show (aux3_20 : ℝ) = (((↑premise1 : ℝ)) + C) from @Rules.add_rule ((↑premise1 : ℝ)) C),
                (show (aux3_19 : ℝ) = aux3_21 from @Monomial.Proof.dist (@Rules.L false 2) aux3_22 aux3_23 aux3_19 aux3_21
                (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false 2 * ↑(4 * premise1) : ℝ)) aux3_19 aux3_24
                (@Monomial.Proof.merge (@Rules.L false 2) aux3_22 aux3_25 aux3_26 aux3_24 aux3_27 aux3_28 (@Monomial.Proof.takeL
                (@Rules.L false 2) 1 aux3_26 aux3_26 (@Monomial.Proof.left aux3_26))) (@Monomial.Proof.merge aux3_22
                (@Rules.L false 2) aux3_26 aux3_25 aux3_24 aux3_28 aux3_27 (@Monomial.Proof.takeR
                (@Rules.L false 2) aux3_26 1 aux3_26 (@Monomial.Proof.right aux3_26)))) aux3_29 (@Rules.nat_mul 4 premise1)),
                (show (aux3_21 : ℝ) = (4 * aux3_30) from @Monomial.Proof.dist
                (@Rules.L false 2) aux3_23 (4 * ((↑premise1 : ℝ))) aux3_21 (4 * aux3_30) aux3_29 (@Monomial.Proof.scale
                (@Rules.L false 2) 4 ((↑premise1 : ℝ)) aux3_30 (@Monomial.Proof.rfl' aux3_30))
                (@Rules.Scale.linear aux3_23 ((↑premise1 : ℝ)) false 4 0 (@Rules.Scale.left ((↑4 : ℝ)) ((↑premise1 : ℝ)) false 4 1
                (@Rules.Scale.nat 4)))), (show ((1048576 * C) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 C
                (@Asym.envelopeRight aux3_11 aux3_8 aux3_9 aux3_31)).1), (show ((65536 * aux3_13) : ℝ) < (aux3_12 +
                (1048576 * 1)) from ((@Rules.log_rules false aux3_12).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_12
                (@chainWS ((0 : ℝ)) aux3_11 aux3_12 (@RealTerm.weaken ((0 : ℝ)) aux3_11
                (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1
                (@Asym.envelopeLeft aux3_11 aux3_7 aux3_10 (@RealTerm.reflex aux3_11))).1)]))
                (@Asym.wideHead false aux3_11 2 aux3_12 aux3_16)))), (show ((65536 * aux3_14) : ℝ) < (aux3_13 + (1048576 * 1))
                from ((@Rules.log_rules false aux3_13).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_13 aux3_32)),
                (show (aux3_34 : ℝ) = (aux3_33 + aux3_12) from aux3_35.2.2.2.2.2.2.2.2.2.2.1 (aux3_35.1 aux3_36 aux3_37)),
                (show ((65536 * aux3_34) : ℝ) < (aux3_30 + (1048576 * 1)) from ((@Rules.log_rules false aux3_30).2).1
                (aux3_35.2.2.2.2.1 (@RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2) aux3_36)
                ((@Rules.nat_rules premise1).1))), normalize0, (show ((18446744073709551616 * 1) : ℝ) < aux3_13
                from @RealTerm.notLe aux3_13 (18446744073709551616 * 1) (@revLe
                (@RealTerm.le aux3_13 (18446744073709551616 * 1)) aux3_14 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                (@Rules.compareLe false false false 0 64 aux3_13 1 aux3_32)
                (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux3_14 from by linarith only [
                (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux3_5),
                (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_6.2)]),
                (show ((2097152 * 1) : ℝ) < aux3_14 from @chainWS (2097152 * 1) aux3_11 aux3_14
                (show ((2097152 * 1) : ℝ) ≤ aux3_11 from by linarith only [(show ((2 * 1) : ℝ) ≤ 2
                from @RealTerm.eqGe 2 (2 * 1) aux3_4), (show ((1048576 * 2) : ℝ) ≤ aux3_11 from
                (@Asym.costSpecs aux3_11 1048576 2 (@Asym.envelopeLeft aux3_11 aux3_8 aux3_9 aux3_31)).1)]) aux3_18),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((69 * ((↑premise1 : ℝ))) : ℝ) < (100 * aux3_30)
                from @Project.posLt ((↑premise1 : ℝ)) (69 * 1) (100 * (@Rules.L false 2)) (69 * ((↑premise1 : ℝ))) (100 * aux3_30)
                (@Monomial.Proof.scale ((↑premise1 : ℝ)) 69 1 ((↑premise1 : ℝ))
                (@Monomial.Proof.join aux3_38 ((↑premise1 : ℝ)) aux3_38 (@Monomial.Proof.merge
                ((↑premise1 : ℝ)) 1 aux3_38 1 aux3_38 aux3_39 (@Monomial.Proof.rfl' 1) aux3_40) aux3_39))
                (@Monomial.Proof.scale ((↑premise1 : ℝ)) 100 (@Rules.L false 2) aux3_30
                (@Monomial.Proof.join ((↑premise1 * Transcendence.Arith.Scl.Rules.L false 2 : ℝ)) aux3_30 aux3_41
                (@Monomial.Proof.merge ((↑premise1 : ℝ)) (@Rules.L false 2) aux3_38 aux3_25 aux3_41 aux3_39 aux3_27
                (@Monomial.Proof.takeR (@Rules.L false 2) aux3_38 1 aux3_38 aux3_40)) (@Monomial.Proof.merge
                (@Rules.L false 2) ((↑premise1 : ℝ)) aux3_25 aux3_38 aux3_41 aux3_27 aux3_39 (@Monomial.Proof.takeL
                (@Rules.L false 2) 1 aux3_38 aux3_38 (@Monomial.Proof.left aux3_38))))) aux3_37 aux3_6.1)]),
                ⟨Classical.byContradiction (fun premise3 => let aux3_0 : ℝ := (↑(Fintype.card I) : ℝ);
        let aux3_1 : ℝ := @Rules.L true aux3_0;
        let aux3_2 : ℝ := @Asym.costOf 1048576 1;
        let aux3_3 : ℝ := @Asym.costOf 1048576 2;
        let aux3_4 : ℝ := @Asym.costOf 1048576 aux3_1;
        let aux3_5 : ℝ := @Asym.envelope aux3_3 aux3_4;
        let aux3_6 : ℝ := @Asym.envelope aux3_2 aux3_5;
        let aux3_7 := @Asym.envelopeRight aux3_6 aux3_2 aux3_5 (@RealTerm.reflex aux3_6);
        let aux3_8 : ℝ := @Rules.L true ((↑premise1 : ℝ));
        let aux3_9 : ℝ := @Rules.L true aux3_8;
        let aux3_10 : ℝ := @Rules.L true aux3_9;
        let aux3_11 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1)
            (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L true ((↑(Fintype.card I) : ℝ)))))) 3
            ((↑premise4 : ℝ))) (@Asym.natTop true aux3_6 3 ℕ atTop (fun premise4 => premise4)
            (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2;
        let aux3_12 := @Asym.wideTail true aux3_6 2 ((↑premise1 : ℝ)) aux3_11;
        let aux3_13 := @Asym.wideTail true aux3_6 1 aux3_8 aux3_12;
        let aux3_14 : ℝ := (↑premise1 ^ 3 : ℝ);
        let aux3_15 : ℝ := @Rules.L true aux3_14;
        let aux3_16 : ℝ := (↑(premise1 ^ 3) : ℝ);
        let aux3_17 : ℝ := @Rules.L true aux3_16;
        let aux3_18 := @Rules.nat_pow premise1 3;
        let aux3_19 : ℝ := (↑(Fintype.card I * (2 * (4 * premise1))) : ℝ);
        let aux3_20 : ℝ := @Rules.L true aux3_19;
        let aux3_21 : ℝ := (↑(Fintype.card I) * ↑(2 * (4 * premise1)) : ℝ);
        let aux3_22 : ℝ := @Rules.L true aux3_21;
        let aux3_23 := @Rules.nat_mul (Fintype.card I) (2 * (4 * premise1));
        let aux3_24 := (@Rules.npowLit true ((↑premise1 : ℝ)) 3 rfl).2;
        let aux3_25 : ℝ := (↑(2 * (4 * premise1)) : ℝ);
        let aux3_26 : ℝ := @Rules.L true aux3_25;
        let aux3_27 : ℝ := (↑2 * ↑(4 * premise1) : ℝ);
        let aux3_28 : ℝ := @Rules.L true aux3_27;
        let aux3_29 := @Rules.nat_mul 2 (4 * premise1);
        let aux3_30 : ℝ := (↑(4 * premise1) : ℝ);
        let aux3_31 : ℝ := @Rules.L true aux3_30;
        let aux3_32 : ℝ := (↑4 * ↑premise1 : ℝ);
        let aux3_33 : ℝ := @Rules.L true aux3_32;
        let aux3_34 : ℝ := @Rules.Scale.K true 2 1;
        let aux3_35 : ℝ := @Rules.Scale.K true 4 1;
        let aux3_36 := (@Asym.natNLe (Fintype.card I * (2 * (4 * premise1))) (premise1 ^ 3) premise3).1;
        let aux3_37 := @chainSW ((0 : ℝ)) aux3_19 aux3_21 (@chainWS ((0 : ℝ)) aux3_16 aux3_19 ((@Rules.nat_rules
            (premise1 ^ 3)).1) aux3_36) (@RealTerm.eqLe aux3_19 aux3_21 aux3_23);
        let aux3_38 := @chainWS ((0 : ℝ)) aux3_6 ((↑premise1 : ℝ)) (@RealTerm.weaken ((0 : ℝ)) aux3_6
            (show (((0 : ℝ)) : ℝ) < aux3_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((1048576 * 1) : ℝ) ≤ aux3_6 from (@Asym.costSpecs aux3_6 1048576 1 (@Asym.envelopeLeft aux3_6 aux3_2 aux3_5
            (@RealTerm.reflex aux3_6))).1)])) (@Asym.wideHead true aux3_6 3 ((↑premise1 : ℝ)) aux3_11);
        let aux3_39 := @Rules.Scale.left ((↑2 : ℝ)) aux3_30 false 2 1 (@Rules.Scale.nat 2);
        let aux3_40 : ℝ := (↑(Fintype.card I) * ↑(4 * premise1) : ℝ);
        let aux3_41 : ℝ := (↑(Fintype.card I) * (↑2 * ↑(4 * premise1)) : ℝ);
        let aux3_42 := @Monomial.Proof.rfl' aux3_41;
        show False from by linarith only [(show ((1048576 * aux3_1) : ℝ) ≤ aux3_6 from (@Asym.costSpecs aux3_6 1048576 aux3_1
            (@Asym.envelopeRight aux3_6 aux3_3 aux3_4 aux3_7)).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux3_6 : ℝ) < aux3_10 from @Asym.wideHead true aux3_6 0 aux3_10 (@Asym.wideTail true aux3_6 0 aux3_9 aux3_13)),
            (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)),
            (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
            (show (aux3_17 : ℝ) = aux3_15 from @Rules.compareEq true aux3_16 aux3_14 aux3_18),
            (show (aux3_20 : ℝ) = aux3_22 from @Rules.compareEq true aux3_19 aux3_21 aux3_23),
            (show (aux3_15 : ℝ) = (3 * aux3_8) from aux3_24.2.1), (show (aux3_26 : ℝ) = aux3_28
            from @Rules.compareEq true aux3_25 aux3_27 aux3_29), (show (aux3_31 : ℝ) = aux3_33
            from @Rules.compareEq true aux3_30 aux3_32 (@Rules.nat_mul 4 premise1)),
            (show (aux3_34 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux3_35 : ℝ) = (2 * aux3_34) from @Rules.Scale.Kpower true 4 2 2 rfl),
            (show ((1048576 * 2) : ℝ) ≤ aux3_6 from (@Asym.costSpecs aux3_6 1048576 2
            (@Asym.envelopeLeft aux3_6 aux3_3 aux3_4 aux3_7)).1), (show ((65536 * aux3_9) : ℝ) < (aux3_8 + (1048576 * 1))
            from ((@Rules.log_rules true aux3_8).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_8 (@chainWS ((0 : ℝ)) aux3_6 aux3_8
            (@RealTerm.weaken ((0 : ℝ)) aux3_6 (show (((0 : ℝ)) : ℝ) < aux3_6 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_6 from
            (@Asym.costSpecs aux3_6 1048576 1 (@Asym.envelopeLeft aux3_6 aux3_2 aux3_5 (@RealTerm.reflex aux3_6))).1)]))
            (@Asym.wideHead true aux3_6 2 aux3_8 aux3_12)))), (show ((65536 * aux3_10) : ℝ) < (aux3_9 + (1048576 * 1))
            from ((@Rules.log_rules true aux3_9).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_9 (@chainWS ((0 : ℝ)) aux3_6 aux3_9
            (@RealTerm.weaken ((0 : ℝ)) aux3_6 (show (((0 : ℝ)) : ℝ) < aux3_6 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_6 from
            (@Asym.costSpecs aux3_6 1048576 1 (@Asym.envelopeLeft aux3_6 aux3_2 aux3_5 (@RealTerm.reflex aux3_6))).1)]))
            (@Asym.wideHead true aux3_6 1 aux3_9 aux3_13)))), (show (aux3_22 : ℝ) = (aux3_1 + aux3_26)
            from (((((((((((@Rules.mul_rules true aux3_0 aux3_25).2).2).2).2).2).2).2).2).2).2).1 aux3_37),
            (show (aux3_33 : ℝ) = (aux3_8 + aux3_35) from (@Rules.Scale.lift true aux3_32 ((↑premise1 : ℝ)) false 4 1
            (@Rules.Scale.left ((↑4 : ℝ)) ((↑premise1 : ℝ)) false 4 1 (@Rules.Scale.nat 4)) rfl).1 aux3_38),
            (show (aux3_28 : ℝ) = (aux3_31 + aux3_34) from (@Rules.Scale.lift true aux3_27 aux3_30 false 2 1 aux3_39 rfl).1
            (@RealTerm.notLe aux3_30 ((0 : ℝ)) (@revLe (@RealTerm.le aux3_30 ((0 : ℝ))) aux3_40 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux3_0 aux3_30).2).2).2).2).2).1 ((@Rules.nat_rules (Fintype.card I)).1))
            (show (((0 : ℝ)) : ℝ) < aux3_40 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_41
            from @chainSW ((0 : ℝ)) aux3_21 aux3_41 aux3_37 (@RealTerm.eqLe aux3_21 aux3_41
            (@Monomial.Proof.dist aux3_0 aux3_25 aux3_27 aux3_21 aux3_41 (@Monomial.Proof.rfl' aux3_21) aux3_42 aux3_29))),
            (show (aux3_41 : ℝ) = (2 * aux3_40) from @Monomial.Proof.dist aux3_0 aux3_27 (2 * aux3_30) aux3_41
            (2 * aux3_40) aux3_42 (@Monomial.Proof.scale aux3_0 2 aux3_30 aux3_40 (@Monomial.Proof.rfl' aux3_40))
            (@Rules.Scale.linear aux3_27 aux3_30 false 2 0 aux3_39))])))), (show (aux3_17 : ℝ) < aux3_20
            from @liftLt true aux3_16 aux3_19 aux3_36 (@chainSW ((0 : ℝ)) aux3_14 aux3_16 (aux3_24.1 aux3_38)
            (@RealTerm.eqGe aux3_16 aux3_14 aux3_18)))]), Classical.byContradiction
            (fun premise3 => let aux3_0 : ℝ := @Asym.costOf 1048576 1;
        let aux3_1 : ℝ := @Asym.costOf 1048576 2;
        let aux3_2 : ℝ := @Asym.envelope aux3_0 aux3_1;
        let aux3_3 : ℝ := @Asym.costOf 1048576 C;
        let aux3_4 : ℝ := @Rules.L false (@Rules.L false 2);
        let aux3_5 : ℝ := @Asym.costOf 1048576 aux3_4;
        let aux3_6 : ℝ := @Asym.envelope aux3_3 aux3_5;
        let aux3_7 : ℝ := @Asym.envelope aux3_2 aux3_6;
        let aux3_8 : ℝ := @Rules.L false ((↑premise1 : ℝ));
        let aux3_9 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide false (@Asym.envelope (@Asym.envelope
            (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 C) (@Asym.costOf 1048576
            (@Rules.L false (@Rules.L false 2))))) 3 ((↑premise4 : ℝ))) (@Asym.natTop false aux3_7 3 ℕ atTop
            (fun premise4 => premise4) (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.2.1;
        let aux3_10 := @Asym.wideTail false aux3_7 2 ((↑premise1 : ℝ)) aux3_9;
        let aux3_11 := @Asym.wideHead false aux3_7 2 aux3_8 aux3_10;
        let aux3_12 := @Rules.log_two_false;
        let aux3_13 : ℝ := (↑premise1 ^ 2 : ℝ);
        let aux3_14 : ℝ := @Rules.L false aux3_13;
        let aux3_15 := (@Rules.npowLit false ((↑premise1 : ℝ)) 2 rfl).2;
        let aux3_16 := @Asym.envelopeRight aux3_7 aux3_2 aux3_6 (@RealTerm.reflex aux3_7);
        let aux3_17 : ℝ := @Rules.L false aux3_8;
        let aux3_18 := @Asym.envelopeLeft aux3_7 aux3_2 aux3_6 (@RealTerm.reflex aux3_7);
        let aux3_19 := ((@Rules.log_rules false aux3_8).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_8 (@chainWS ((0 : ℝ)) aux3_7 aux3_8
            (@RealTerm.weaken ((0 : ℝ)) aux3_7 (show (((0 : ℝ)) : ℝ) < aux3_7 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_7 from
            (@Asym.costSpecs aux3_7 1048576 1 (@Asym.envelopeLeft aux3_7 aux3_0 aux3_1 aux3_18)).1)])) aux3_11));
        let aux3_20 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * ↑premise1 : ℝ);
        let aux3_21 : ℝ := @Rules.L false aux3_20;
        let aux3_22 := @Rules.mul_rules false (@Rules.L false 2) ((↑premise1 : ℝ));
        let aux3_23 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
            (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_12.1)];
        let aux3_24 := @chainWS ((0 : ℝ)) aux3_7 ((↑premise1 : ℝ)) (@RealTerm.weaken ((0 : ℝ)) aux3_7
            (show (((0 : ℝ)) : ℝ) < aux3_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((1048576 * 1) : ℝ) ≤ aux3_7 from (@Asym.costSpecs aux3_7 1048576 1
            (@Asym.envelopeLeft aux3_7 aux3_0 aux3_1 aux3_18)).1)])) (@Asym.wideHead false aux3_7 3 ((↑premise1 : ℝ)) aux3_9);
        let aux3_25 := aux3_22.2.2.2.2.2.2.2.2.2.2.1 (aux3_22.1 aux3_23 aux3_24);
        let aux3_26 : ℝ := @Rules.L false aux3_17;
        let aux3_27 := @Asym.wideTail false aux3_7 1 aux3_8 aux3_10;
        let aux3_28 := @chainWS ((0 : ℝ)) aux3_7 aux3_17 (@RealTerm.weaken ((0 : ℝ)) aux3_7
            (show (((0 : ℝ)) : ℝ) < aux3_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((1048576 * 1) : ℝ) ≤ aux3_7 from (@Asym.costSpecs aux3_7 1048576 1
            (@Asym.envelopeLeft aux3_7 aux3_0 aux3_1 aux3_18)).1)])) (@Asym.wideHead false aux3_7 1 aux3_17 aux3_27);
        let aux3_29 := @Rules.log_one_rule false;
        let aux3_30 := @Asym.wideHead false aux3_7 0 aux3_26 (@Asym.wideTail false aux3_7 0 aux3_17 aux3_27);
        let aux3_31 : ℝ := (rexp (↑premise1 ^ 2 - C) : ℝ);
        let aux3_32 : ℝ := @Rules.L false aux3_31;
        let aux3_33 : ℝ := @Rules.L false (2 ^ (4 * premise1));
        let aux3_34 : ℝ := (↑premise1 ^ 2 - C : ℝ);
        let aux3_35 := @Rules.exp_false aux3_34;
        let aux3_36 : ℝ := (↑(4 * premise1) * Transcendence.Arith.Scl.Rules.L false 2 : ℝ);
        let aux3_37 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * (↑4 * ↑premise1) : ℝ);
        let aux3_38 : ℝ := (↑(4 * premise1) : ℝ);
        let aux3_39 : ℝ := (↑4 * ↑premise1 : ℝ);
        let aux3_40 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * (↑(4 * premise1) * 1) : ℝ);
        let aux3_41 : ℝ := Transcendence.Arith.Scl.Rules.L false 2 * 1;
        let aux3_42 : ℝ := (↑(4 * premise1) * 1 : ℝ);
        let aux3_43 := @Monomial.Proof.single (@Rules.L false 2);
        let aux3_44 := @Monomial.Proof.single aux3_38;
        let aux3_45 := @Monomial.Proof.rfl' aux3_37;
        show False from by linarith only [(show (aux3_7 : ℝ) < aux3_8 from aux3_11),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_12.2),
            (show (aux3_14 : ℝ) = (2 * aux3_8) from aux3_15.2.1), (show ((1048576 * aux3_4) : ℝ) ≤ aux3_7 from
            (@Asym.costSpecs aux3_7 1048576 aux3_4 (@Asym.envelopeRight aux3_7 aux3_3 aux3_5 aux3_16)).1),
            (show ((65536 * aux3_17) : ℝ) < (aux3_8 + (1048576 * 1)) from aux3_19),
            (show (aux3_21 : ℝ) = (aux3_4 + aux3_8) from aux3_25), (show ((18446744073709551616 * 1) : ℝ) < aux3_17
            from @RealTerm.notLe aux3_17 (18446744073709551616 * 1) (@revLe
            (@RealTerm.le aux3_17 (18446744073709551616 * 1)) aux3_26 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
            (@Rules.compareLe false false false 0 64 aux3_17 1 aux3_28) (show (((@Rules.L false 1) + (64 *
            (@Rules.L false 2))) : ℝ) < aux3_26 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
            from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux3_29), (show ((10 *
            (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
            (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_12.2)]), (show ((2097152 * 1) : ℝ) < aux3_26
            from @chainWS (2097152 * 1) aux3_7 aux3_26 (show ((2097152 * 1) : ℝ) ≤ aux3_7 from by linarith only [
            (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
            (show ((1048576 * 2) : ℝ) ≤ aux3_7 from (@Asym.costSpecs aux3_7 1048576 2
            (@Asym.envelopeRight aux3_7 aux3_0 aux3_1 aux3_18)).1)]) aux3_30),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux3_14 : ℝ) ≤ (aux3_21 + (3 *
            (@Rules.L false 2))) from @Rules.compareLe false false false 0 3 aux3_13 aux3_20 (aux3_15.1 aux3_24)
            (show (aux3_13 : ℝ) ≤ (8 * aux3_20) from by
            have normalize0 := (show ((@Rules.L false 1) : ℝ) < (aux3_4 + ((↑(1 : ℕ) : ℝ) *
                (@Rules.L false 2))) from @Rules.compareLt false false false 0 1 1 (@Rules.L false 2) @Rules.one_rule
                (show (1 : ℝ) < (2 * (@Rules.L false 2)) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
                (@Rules.L false 2)) from aux3_12.1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))
            simp only [Nat.cast_one] at normalize0
            linarith only [(show (aux3_32 : ℝ) < aux3_33 from @liftLt false aux3_31 (2 ^ (4 * premise1))
                (@Asym.realNLe (2 ^ (4 * premise1)) aux3_31 premise3) aux3_35.1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L false 1) : ℝ) = ((0 : ℝ)) from aux3_29), (show ((100 *
                (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_12.2), (show (aux3_7 : ℝ) < aux3_26 from aux3_30),
                (show (aux3_32 : ℝ) = aux3_34 from aux3_35.2), (show (aux3_33 : ℝ) = aux3_36
                from (((@Rules.pow_rules false 2 (4 * premise1)).2).2).1), (show (aux3_34 : ℝ) = (aux3_13 + -C)
                from @Rules.sub_rule aux3_13 C), (show (aux3_36 : ℝ) = aux3_37 from @Monomial.Proof.dist
                (@Rules.L false 2) aux3_38 aux3_39 aux3_36 aux3_37 (@Monomial.Proof.join
                ((Transcendence.Arith.Scl.Rules.L false 2 * ↑(4 * premise1) : ℝ)) aux3_36 aux3_40 (@Monomial.Proof.merge
                (@Rules.L false 2) aux3_38 aux3_41 aux3_42 aux3_40 aux3_43 aux3_44 (@Monomial.Proof.takeL
                (@Rules.L false 2) 1 aux3_42 aux3_42 (@Monomial.Proof.left aux3_42))) (@Monomial.Proof.merge aux3_38
                (@Rules.L false 2) aux3_42 aux3_41 aux3_40 aux3_44 aux3_43 (@Monomial.Proof.takeR
                (@Rules.L false 2) aux3_42 1 aux3_42 (@Monomial.Proof.right aux3_42)))) aux3_45 (@Rules.nat_mul 4 premise1)),
                (show (aux3_37 : ℝ) = (4 * aux3_20) from @Monomial.Proof.dist
                (@Rules.L false 2) aux3_39 (4 * ((↑premise1 : ℝ))) aux3_37 (4 * aux3_20) aux3_45 (@Monomial.Proof.scale
                (@Rules.L false 2) 4 ((↑premise1 : ℝ)) aux3_20 (@Monomial.Proof.rfl' aux3_20))
                (@Rules.Scale.linear aux3_39 ((↑premise1 : ℝ)) false 4 0 (@Rules.Scale.left ((↑4 : ℝ)) ((↑premise1 : ℝ)) false 4 1
                (@Rules.Scale.nat 4)))), (show ((1048576 * C) : ℝ) ≤ aux3_7 from (@Asym.costSpecs aux3_7 1048576 C
                (@Asym.envelopeLeft aux3_7 aux3_3 aux3_5 aux3_16)).1), (show ((65536 * aux3_17) : ℝ) < (aux3_8 +
                (1048576 * 1)) from aux3_19), (show ((65536 * aux3_26) : ℝ) < (aux3_17 + (1048576 * 1))
                from ((@Rules.log_rules false aux3_17).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_17 aux3_28)),
                (show (aux3_21 : ℝ) = (aux3_4 + aux3_8) from aux3_25), (show ((65536 * aux3_21) : ℝ) < (aux3_20 +
                (1048576 * 1)) from ((@Rules.log_rules false aux3_20).2).1 (aux3_22.2.2.2.2.1 (@RealTerm.weaken ((0 : ℝ))
                (@Rules.L false 2) aux3_23) ((@Rules.nat_rules premise1).1))), normalize0,
                (show ((18446744073709551616 * 1) : ℝ) < aux3_17 from @RealTerm.notLe aux3_17 (18446744073709551616 * 1) (@revLe
                (@RealTerm.le aux3_17 (18446744073709551616 * 1)) aux3_26 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                (@Rules.compareLe false false false 0 64 aux3_17 1 aux3_28)
                (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux3_26 from by linarith only [
                (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux3_29),
                (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_12.2)]),
                (show ((2097152 * 1) : ℝ) < aux3_26 from @chainWS (2097152 * 1) aux3_7 aux3_26
                (show ((2097152 * 1) : ℝ) ≤ aux3_7 from by linarith only [(show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1)
                (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))), (show ((1048576 * 2) : ℝ) ≤ aux3_7 from
                (@Asym.costSpecs aux3_7 1048576 2 (@Asym.envelopeRight aux3_7 aux3_0 aux3_1 aux3_18)).1)]) aux3_30),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]))])⟩⟩))
  filter_upwards [h] with B hB
  refine ⟨⟨I × Bool × Fin (4 * B),
    fun i x => (signedDigit (b.repr x i.1) i.2).val,
    fun i => coeff i.2 * b i.1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    generalize signedDigit (b.repr x i.1) i.2 = z
    fin_cases z <;> simp
  · simpa using hB.2.1
  · intro x hx
    refine sum_signedDigit_basis b (4 * B) x ?_
    intro i
    exact_mod_cast ((hx.coord i).trans_lt hB.1)
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C, ← zsmul_eq_mul]
    refine WidthLE.of_coord fun j => le_trans ?_ hB.2.2
    change |(b.repr (_ • b _) j : ℝ)| ≤ _
    rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split
    · rw [smul_eq_mul, mul_one]
      exact_mod_cast coeff_abs i.2
    · simp

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

end

end
