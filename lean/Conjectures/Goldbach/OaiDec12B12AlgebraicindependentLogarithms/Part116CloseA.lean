import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.LinearProofs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part018Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part026Spec
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part114Issue
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part115Budget

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Close
section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.LiftBounds OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

/-!
# Closing the lift estimates

The inequalities below use explicit proof terms. The rules in
`Arith.LiftBounds` first compare expressions and their logarithms.
Each `stack` lists the real quantities in one linear combination.
The indexed words track their coefficients. The final equality
`check b c k = true` certifies cancellation by integer arithmetic.
The proof of `Pack.finish` turns this equality and the strict
inequality into a contradiction.

We prove `NoLift` from `NoColumn`, by finishing the estimates for
column instruction gates. The board parameters were chosen with
this in mind; in particular:

* many more rows than columns; very many columns too. Auxiliary
  overheads are row-proportional with a low cost (insensitive
  to the column count); they hold all the X/Y variables and
  the lower monomials.
* the carrier, cells, etc. have polynomially many variables.
  The degree for power registers is much higher, allowing
  interpolation on the large central boxes, yet a low-complexity
  representation for the purposes of the drive (which needs
  only log-degree small).
* rank budget strikes a balance: we can afford action in a tile
  at polynomial drive-localization scale, with tile coordinates and
  the resulting offsets absorbed in the
  gap between argument range U and modulus n.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

variable (P : Config)
/-! ### Dimensions -/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma pop : 0 < P.B.n := NeZero.pos _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  exact (Classical.byContradiction (fun hyp0 =>
      let w103 := stack 1000 (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false ((Nat.cast (card P.B.Col
          * card P.V) : ℝ))) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 502) : ℝ))) (stack (@Rules.L false
          ((Nat.cast (P.B.b ^ 500) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ))) (stack (@Rules.L
          false ((Nat.cast (card P.B.Col) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.B.Col) : ℝ) *
          (Nat.cast (card P.V) : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 502)) (stack (@Rules.L
          false ((Nat.cast P.B.b : ℝ))) (stack 1 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 500))
          (@Pack.Slots.nil 6048))))))))))));
      let w163 := step (start w103);
      let w165 := step (step w163);
      let w167 := step (step w165);
      let w170 := step (step w167);
      let w172 := step (step w170);
      let w183 := (((((@strongRulesmul_rules false ((Nat.cast (card P.B.Col) : ℝ)) ((Nat.cast (card P.V) :
          ℝ))).2).2).2).2).2;
      let w191 := (@strongAsymnatNLe (card P.B.Col * card P.V) (P.B.b ^ 502) hyp0).1;
      let w193 := @Rules.nat_mul (card P.B.Col) (card P.V);
      let w195 := @strongchainSW @RealTerm.zero ((Nat.cast (card P.B.Col * card P.V) : ℝ)) ((Nat.cast (card
          P.B.Col) : ℝ) * (Nat.cast (card P.V) : ℝ)) (@strongchainWS @RealTerm.zero ((Nat.cast (P.B.b ^ 502) :
          ℝ)) ((Nat.cast (card P.B.Col * card P.V) : ℝ)) ((@strongRulesnat_rules (P.B.b ^ 502)).1) w191)
          (@RealTerm.eqLe ((Nat.cast (card P.B.Col * card P.V) : ℝ)) ((Nat.cast (card P.B.Col) : ℝ) * (Nat.cast
          (card P.V) : ℝ)) w193);
      let w215 := step (step w172);
      let w222 := @strongRulesexp_false 1000;
      let w227 := @Rules.nat_pow P.B.b 502;
      let w261 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 502 rfl).2;
      endW (sumW (sumW (sumW (testLE (minusW w167) (plusW w172) (@strongliftLe false ((Nat.cast (card P.V) : ℝ))
          ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V) P.B.b (cardV P)) (@strongRealTermnotLe ((Nat.cast (card
          P.V) : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero)
          ((Nat.cast (card P.B.Col) : ℝ) * (Nat.cast (card P.V) : ℝ)) @RealTerm.zero (w183.1
          ((@strongRulesnat_rules (card P.B.Col)).1)) w195)))) (sumW (mulW 999 (strongTest (Pack.zeroM
          (Pack.Env.mk 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048
          (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 (Pack.up 6048 1))))))))))))
          w103)) (plusW (step w172)) @strongRulesone_rule)) (testEq (minusW (step w167)) (plusW (step w165))
          (@Rules.compareEq false ((Nat.cast (card P.B.Col) : ℝ)) ((Nat.cast (P.B.b ^ 500) : ℝ)) (@Asym.natEq
          (card P.B.Col) (P.B.b ^ 500) (cardCol P)))))) (sumW (testEq (minusW (step w165)) (plusW w215)
          (@Rules.compareEq false ((Nat.cast (P.B.b ^ 500) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 500) (@Rules.nat_pow
          P.B.b 500))) (sumW (testRev (minusW (start w103)) (plusW w163) w222.2) (testRev (minusW (step w170))
          (plusW w165) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 502)
          w227))))) (sumW (sumW (testEq (minusW (step w163)) (plusW w170) (@Rules.compareEq false ((Nat.cast
          (card P.B.Col * card P.V) : ℝ)) ((Nat.cast (card P.B.Col) : ℝ) * (Nat.cast (card P.V) : ℝ)) w193))
          (sumW (testEq (minusW w215) (sP 500 (plusW w172)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ))
          500 rfl).2).2).1)) (testRev (sM 1000 (minusW (step w172))) (plusW (start w103)) (@Rules.Scale.linear
          1000 1 false 1000 0 (@Rules.Scale.nat 1000))))) (sumW (sumW (testRev (sM 502 (minusW w172)) (plusW
          (step w170)) w261.2.1) (testLE (minusW w163) (plusW w172) (@strongliftLe false (rexp 1000) ((Nat.cast
          P.B.b : ℝ)) P.large w222.1))) (sumW (testEq (minusW w170) (aP (plusW (step w167)) (plusW w167))
          (w183.2.2.2.2.2.1 w195)) (strongTest (minusW w165) (plusW (step w163)) (@strongliftLt false ((Nat.cast
          (P.B.b ^ 502) : ℝ)) ((Nat.cast (card P.B.Col * card P.V) : ℝ)) w191 (@strongchainSW @RealTerm.zero
          ((Nat.cast P.B.b : ℝ) ^ 502) ((Nat.cast (P.B.b ^ 502) : ℝ)) (w261.1 (@strongchainSW @RealTerm.zero
          (rexp 1000) ((Nat.cast P.B.b : ℝ)) w222.1 P.large)) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 502) : ℝ))
          ((Nat.cast P.B.b : ℝ) ^ 502) w227)))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * _ ≤ _
  exact (Classical.byContradiction (fun hyp0 =>
      let w136 := stack (@Rules.L false ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ))) (stack (@Rules.L
          false ((Nat.cast (card P.B.Col * P.B.r) : ℝ))) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 10502) :
          ℝ))) (stack (@Rules.L false ((Nat.cast (2 * P.B.b ^ 10000) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (P.B.b ^ 500) : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10000)) (stack (@Rules.L false
          ((Nat.cast P.B.r : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.B.Col) : ℝ))) (stack (@Rules.L false
          ((Nat.cast (card P.B.Col) : ℝ) * (Nat.cast P.B.r : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^
          10502)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^
          500)) (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false 2) (stack (@Rules.Scale.K
          false 2 1) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 10000) : ℝ))) (stack 1 (@Pack.Slots.nil
          5008000))))))))))))))))));
      let w249 := step (start w136);
      let w251 := step (step w249);
      let w253 := step (step w251);
      let w255 := step (step w253);
      let w257 := step (step w255);
      let w259 := step (step w257);
      let w261 := step (step w259);
      let w265 := step (step w261);
      let w267 := step (step w265);
      let w311 := @strongRulesexp_false 1000;
      let w317 := @Rules.nat_pow P.B.b 10502;
      let w323 := @Rules.nat_mul (card P.B.Col) P.B.r;
      let w333 := plusW (step w257);
      let w357 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2;
      let w364 := @Rules.nat_pow P.B.b 10000;
      let w372 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10000 rfl).2;
      let w412 := (@strongAsymnatNLe (card P.B.Col * P.B.r) (P.B.b ^ 10502) hyp0).1;
      let w421 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w311.1 P.large;
      endW (sumW (sumW (sumW (sumW (strongTest (sM 100 (minusW (step w261))) (sP 70 (plusW w267))
          @strongRuleslog_two_false.2) (mulW 199929 (strongTest (Pack.zeroM (Pack.Env.mk 5008000 (Pack.up
          5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up
          5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up
          5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000 (Pack.up 5008000
          1)))))))))))))))))) w136)) (plusW w267) @strongRulesone_rule))) (sumW (mulW 99 (testEq (minusW w255)
          (plusW (step w251)) (@Rules.compareEq false ((Nat.cast (card P.B.Col) : ℝ)) ((Nat.cast (P.B.b ^ 500) :
          ℝ)) (@Asym.natEq (card P.B.Col) (P.B.b ^ 500) (cardCol P))))) (mulW 99 (testEq (minusW (step w253))
          (plusW w251) (@Rules.compareEq false ((Nat.cast P.B.r : ℝ)) ((Nat.cast (2 * P.B.b ^ 10000) : ℝ))
          (@Asym.natEq P.B.r (2 * P.B.b ^ 10000) P.valid.r_eq)))))) (sumW (sumW (mulW 99 (testEq (minusW (step
          w251)) (plusW w259) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 500) : ℝ)) ((Nat.cast P.B.b : ℝ) ^
          500) (@Rules.nat_pow P.B.b 500)))) (mulW 99 (testEq (minusW w251) (plusW (start w136))
          (@Rules.compareEq false ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^
          10000) : ℝ)) (@Rules.nat_mul 2 (P.B.b ^ 10000)))))) (sumW (mulW 199 (testRev (minusW (step w259))
          (plusW w261) w311.2)) (sumW (mulW 99 (testRev (minusW w257) (plusW (step w249)) (@Rules.compareEq
          false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502) w317))) (mulW 99 (testEq (minusW
          w249) (plusW (step w255)) (@Rules.compareEq false ((Nat.cast (card P.B.Col * P.B.r) : ℝ)) ((Nat.cast
          (card P.B.Col) : ℝ) * (Nat.cast P.B.r : ℝ)) w323))))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW
          w259) (sP 500 w333) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 500 rfl).2).2).1))) (mulW 199
          (testRev (sM 1000 (minusW w267)) (plusW (step w259)) (@Rules.Scale.linear 1000 1 false 1000 0
          (@Rules.Scale.nat 1000))))) (sumW (mulW 99 (testRev (sM 10502 (minusW (step w257))) (plusW w257)
          w357.2.1)) (sumW (mulW 99 (testEq (minusW (step w265)) (plusW w253) (@Rules.compareEq false ((Nat.cast
          (P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000) w364))) (mulW 99 (testEq (minusW w253) (sP 10000
          w333) w372.2.1))))) (sumW (sumW (mulW 99 (testEq (minusW w265) (plusW (step w261)) (@Rules.Scale.K2
          false))) (mulW 199 (testLE (minusW w261) w333 (@strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ))
          P.large w311.1)))) (sumW (mulW 99 (testEq (minusW (step w255)) (aP (plusW w255) (plusW (step w253)))
          ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.B.Col) : ℝ)) ((Nat.cast P.B.r :
          ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@strongchainSW @RealTerm.zero ((Nat.cast (card P.B.Col * P.B.r)
          : ℝ)) ((Nat.cast (card P.B.Col) : ℝ) * (Nat.cast P.B.r : ℝ)) (@strongchainWS @RealTerm.zero ((Nat.cast
          (P.B.b ^ 10502) : ℝ)) ((Nat.cast (card P.B.Col * P.B.r) : ℝ)) ((@strongRulesnat_rules (P.B.b ^
          10502)).1) w412) (@RealTerm.eqLe ((Nat.cast (card P.B.Col * P.B.r) : ℝ)) ((Nat.cast (card P.B.Col) :
          ℝ) * (Nat.cast P.B.r : ℝ)) w323))))) (sumW (mulW 99 (strongTest (minusW (step w249)) (plusW w249)
          (@strongliftLt false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast (card P.B.Col * P.B.r) : ℝ)) w412
          (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10502) ((Nat.cast (P.B.b ^ 10502) : ℝ)) (w357.1
          w421) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502) w317))))) (mulW
          99 (testEq (minusW (start w136)) (aP (plusW (step w265)) (plusW w265)) ((@strongRulesScalelift false
          ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2 1
          (@Rules.Scale.left ((Nat.cast 2 : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2 1 (@Rules.Scale.nat 2))
          rfl).1 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10000) ((Nat.cast (P.B.b ^ 10000) : ℝ))
          (w372.1 w421) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000)
          w364)))))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by decide) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
      exact (Classical.byContradiction (fun hyp0 =>
          let w44 := @Rules.L false ((Nat.cast ((P.B.ib + 1) * (P.B.b * P.B.b)) : ℝ));
          let w46 := @Rules.L false ((Nat.cast (P.B.b ^ 5) : ℝ));
          let w53 := @Rules.L false ((Nat.cast P.B.b : ℝ) * (Nat.cast P.B.b : ℝ));
          let w55 := @Rules.L false ((Nat.cast (P.B.b * P.B.b) : ℝ));
          let w57 := @Rules.L false ((Nat.cast (P.B.ib + 1) : ℝ));
          let w59 := @Rules.L false ((Nat.cast (P.B.ib + 1) : ℝ) * (Nat.cast (P.B.b * P.B.b) : ℝ));
          let w60 := @Rules.L false ((Nat.cast P.B.b : ℝ));
          let w66 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5);
          let w79 := @Rules.L false (rexp 1000);
          let w105 := stack w44 (stack w46 (stack (@Rules.L false ((Nat.cast P.B.ib : ℝ))) (stack w53 (stack w55
              (stack w57 (stack w59 (stack w60 (stack w66 (stack 1000 (stack w79 (stack (@Rules.L false 2)
              (stack 1 (@Pack.Slots.nil 807200)))))))))))));
          let w191 := step (start w105);
          let w193 := step (step w191);
          let w195 := step (step w193);
          let w197 := step (step w195);
          let w199 := step (step w197);
          let w204 := @strongRulesexp_false 1000;
          let w206 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w204.1;
          let w211 := step (step w199);
          let w213 := plusW (step w211);
          let w214 := @strongRulesone_rule;
          let w234 := @Rules.nat_pow P.B.b 5;
          let w235 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5) w234;
          let w241 := @Rules.nat_mul (P.B.ib + 1) (P.B.b * P.B.b);
          let w242 := @Rules.compareEq false ((Nat.cast ((P.B.ib + 1) * (P.B.b * P.B.b)) : ℝ)) ((Nat.cast
              (P.B.ib + 1) : ℝ) * (Nat.cast (P.B.b * P.B.b) : ℝ)) w241;
          let w250 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
          let w263 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5 rfl).2;
          let w271 := @Rules.compareEq false ((Nat.cast (P.B.b * P.B.b) : ℝ)) ((Nat.cast P.B.b : ℝ) * (Nat.cast
              P.B.b : ℝ)) (@Rules.nat_mul P.B.b P.B.b);
          let w294 := (@strongAsymnatNLe ((P.B.ib + 1) * (P.B.b * P.B.b)) (P.B.b ^ 5) hyp0).1;
          let w298 := (((((((((((@strongRulesmul_rules false ((Nat.cast (P.B.ib + 1) : ℝ)) ((Nat.cast (P.B.b *
              P.B.b) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@strongchainSW @RealTerm.zero ((Nat.cast ((P.B.ib +
              1) * (P.B.b * P.B.b)) : ℝ)) ((Nat.cast (P.B.ib + 1) : ℝ) * (Nat.cast (P.B.b * P.B.b) : ℝ))
              (@strongchainWS @RealTerm.zero ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast ((P.B.ib + 1) * (P.B.b *
              P.B.b)) : ℝ)) ((@strongRulesnat_rules (P.B.b ^ 5)).1) w294) (@RealTerm.eqLe ((Nat.cast ((P.B.ib +
              1) * (P.B.b * P.B.b)) : ℝ)) ((Nat.cast (P.B.ib + 1) : ℝ) * (Nat.cast (P.B.b * P.B.b) : ℝ)) w241));
          let w306 := @strongRulesmul_rules false ((Nat.cast P.B.b : ℝ)) ((Nat.cast P.B.b : ℝ));
          let w317 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w204.1 P.large;
          let w319 := w306.2.2.2.2.2.2.2.2.2.2.1 (w306.1 w317 w317);
          let w327 := @strongliftLt false ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast ((P.B.ib + 1) * (P.B.b *
              P.B.b)) : ℝ)) w294 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5) ((Nat.cast (P.B.b ^
              5) : ℝ)) (w263.1 w317) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5)
              w234));
          let w335 := (@strongRulesnat_rules P.B.ib).1;
          let w341 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
          let w352 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w341;
          let w357 := step (start w341);
          let w389 := stack ((Nat.cast (P.B.ib + 1) : ℝ)) (stack ((Nat.cast P.B.ib : ℝ)) (stack ((Nat.cast 1 :
              ℝ)) (@Pack.Slots.nil 12)));
          let w402 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w389;
          let w406 := Pack.zeroM w402;
          let w407 := step (start w389);
          let w413 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
          let w422 := @Rules.nat_add P.B.ib 1;
          let w456 := stack w44 (stack w46 (stack w53 (stack ((Nat.cast 1 : ℝ)) (stack w55 (stack w57 (stack w59
              (stack ((Nat.cast (P.B.ib + 1) : ℝ)) (stack w60 (stack w66 (stack 1000 (stack w79 (stack
              ((Nat.cast P.B.ib : ℝ)) (stack 1 (@Pack.Slots.nil 791150616))))))))))))));
          let w545 := step (start w456);
          let w547 := step (step w545);
          let w549 := step (step w547);
          let w551 := step (step w549);
          let w555 := step (step w551);
          let w557 := step (step w555);
          let w562 := plusW (step w551);
          let w566 := step (step w557);
          endW (sumW (sumW (sumW (mulW 199 (testLE (minusW (step w199)) (plusW w197) w206)) (sumW (mulW 199929
              (strongTest (Pack.zeroM (Pack.Env.mk 807200 (Pack.up 807200 (Pack.up 807200 (Pack.up 807200
              (Pack.up 807200 (Pack.up 807200 (Pack.up 807200 (Pack.up 807200 (Pack.up 807200 (Pack.up 807200
              (Pack.up 807200 (Pack.up 807200 (Pack.up 807200 (Pack.up 807200 1))))))))))))) w105)) w213 w214))
              (strongTest (sM 100 (minusW w211)) (sP 70 w213) @strongRuleslog_two_false.2))) (sumW (sumW (mulW
              199 (testRev (minusW w199) (plusW (step w199)) w204.2)) (mulW 99 (testRev (minusW (step w197))
              (plusW w191) w235))) (sumW (mulW 99 (testEq (minusW (start w105)) (plusW (step w195)) w242)) (mulW
              199 (testRev (sM 1000 (minusW (step w211))) (plusW w199) w250))))) (sumW (sumW (mulW 99 (testRev
              (sM 5 (minusW w197)) (plusW (step w197)) w263.2.1)) (sumW (mulW 99 (testEq (minusW (step w193))
              (plusW w193) w271)) (mulW 99 (testEq (minusW (step w195)) (aP (plusW w195) (plusW (step w193)))
              w298)))) (sumW (sumW (mulW 99 (testEq (minusW w193) (aP (plusW w197) (plusW w197)) w319)) (mulW 99
              (strongTest (minusW w191) (plusW (start w105)) w327))) (sumW (mulW 99 (testLE (minusW (step w191))
              (plusW w197) (@Rules.weak_le false ((Nat.cast P.B.ib : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe
              P.B.ib P.B.b hib) w335 (@strongRealTermweaken @RealTerm.zero w60 (@strongchainSW @RealTerm.zero
              w79 w60 (@strongchainSW @RealTerm.zero 1000 w79 (strongEndLT (Pack.zeroP w352) (minusW (start
              w341)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w352) (plusW w357) w214)) (testRev (sM 1000
              (minusW w357)) (plusW (start w341)) w250)) rfl) (@RealTerm.eqGe w79 1000 w204.2)) w206))))) (mulW
              99 (testLE (minusW w195) (aP (plusW (step w191)) (sP 1 (plusW w211))) (@strongRulescompareLe false
              false false 0 1 ((Nat.cast (P.B.ib + 1) : ℝ)) ((Nat.cast P.B.ib : ℝ)) (strongEndLT (Pack.zeroP
              w402) (minusW (start w389)) 0 (sumW (testLE w406 (plusW w407) w335) (sumW (strongTest w406 (plusW
              (step w407)) (@strongchainSW @RealTerm.zero 1 ((Nat.cast 1 : ℝ)) w214 (@RealTerm.eqGe ((Nat.cast 1
              : ℝ)) 1 w413))) (testRev (aM (minusW w407) (minusW (step w407))) (plusW (start w389)) w422))) rfl)
              (endLE (plusW w551) (sM 2 (minusW (step w557))) 0 (sumW (sumW (sumW (mulW 196607 (testLE (minusW
              w557) w562 w206)) (sumW (mulW 195559421 (strongTest (Pack.zeroM (Pack.Env.mk 791150616 (Pack.up
              791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up
              791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up
              791150616 (Pack.up 791150616 (Pack.up 791150616 (Pack.up 791150616 1)))))))))))))) w456)) (plusW
              w566) w214)) (mulW 196607 (testRev (minusW (step w555)) (plusW w557) w204.2)))) (sumW (sumW (mulW
              65535 (testRev (minusW w555) (plusW w545) w235)) (mulW 65535 (testEq (minusW (start w456)) (plusW
              (step w549)) w242))) (sumW (mulW 196607 (testRev (sM 1000 (minusW w566)) (plusW (step w555))
              w250)) (mulW 65535 (testRev (sM 5 (minusW (step w551))) (plusW w555) w263.2.1))))) (sumW (sumW
              (mulW 1 (testEq (minusW w551) (aP (plusW (step w557)) (plusW w547)) w422)) (sumW (mulW 65535
              (testEq (minusW (step w547)) (plusW (step w545)) w271)) (mulW 1 (testEq (minusW w547) (plusW w566)
              w413)))) (sumW (sumW (strongTest (sM 65536 (minusW w549)) (aP (plusW w551) (sP 1048576 (plusW
              w566))) (((@strongRuleslog_rules false ((Nat.cast (P.B.ib + 1) : ℝ))).2).1 ((@strongRulesnat_rules
              (P.B.ib + 1)).1))) (mulW 65535 (testEq (minusW (step w549)) (aP (plusW w549) (plusW (step w547)))
              w298))) (sumW (mulW 65535 (testEq (minusW (step w545)) (aP w562 w562) w319)) (mulW 65535
              (strongTest (minusW w545) (plusW (start w456)) w327)))))) rfl)))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  exact (Classical.byContradiction (fun hyp0 =>
      let w171 := stack (@Rules.L false ((Nat.cast (card P.Key) : ℝ))) (stack (@Rules.L false ((Nat.cast (card
          P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10000))
          (stack (@Rules.L false ((Nat.cast (card P.Key * card P.V) : ℝ))) (stack (@Rules.L false ((Nat.cast
          P.B.r : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.r : ℝ) * (Nat.cast (card P.Key * card P.V) : ℝ)))
          (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10010)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ)))
          (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5)) (stack 1000 (stack (@Rules.L false (rexp 1000))
          (stack (@Rules.Scale.K false 2 1) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 10000) : ℝ))) (stack
          (@Rules.L false ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (P.B.r * (card P.Key * card P.V)) : ℝ))) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 10010) : ℝ)))
          (stack (@Rules.L false ((Nat.cast (P.B.b ^ 5) : ℝ))) (stack (@Rules.L false ((Nat.cast (2 * P.B.b ^
          10000) : ℝ))) (stack (@Rules.L false 2) (stack 1 (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ)))
          (@Pack.Slots.nil 5614000)))))))))))))))))))));
      let w298 := step (start w171);
      let w300 := step (step w298);
      let w302 := step (step w300);
      let w304 := step (step w302);
      let w306 := step (step w304);
      let w308 := step (step w306);
      let w310 := step (step w308);
      let w312 := step (step w310);
      let w314 := step (step w312);
      let w316 := step (step w314);
      let w329 := (((((@strongRulesmul_rules false ((Nat.cast (card P.Key) : ℝ)) ((Nat.cast (card P.V) :
          ℝ))).2).2).2).2).2;
      let w333 := @RealTerm.le ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ)) @RealTerm.zero;
      let w347 := (@strongAsymnatNLe (P.B.r * (card P.Key * card P.V)) (P.B.b ^ 10010) hyp0).1;
      let w349 := @Rules.nat_mul P.B.r (card P.Key * card P.V);
      let w351 := @strongchainSW @RealTerm.zero ((Nat.cast (P.B.r * (card P.Key * card P.V)) : ℝ)) ((Nat.cast
          P.B.r : ℝ) * (Nat.cast (card P.Key * card P.V) : ℝ)) (@strongchainWS @RealTerm.zero ((Nat.cast (P.B.b
          ^ 10010) : ℝ)) ((Nat.cast (P.B.r * (card P.Key * card P.V)) : ℝ)) ((@strongRulesnat_rules (P.B.b ^
          10010)).1) w347) (@RealTerm.eqLe ((Nat.cast (P.B.r * (card P.Key * card P.V)) : ℝ)) ((Nat.cast P.B.r :
          ℝ) * (Nat.cast (card P.Key * card P.V) : ℝ)) w349);
      let w354 := @Rules.nat_mul (card P.Key) (card P.V);
      let w359 := @strongRealTermnotLe ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ)) @RealTerm.zero
          (@strongrevLe w333 ((Nat.cast P.B.r : ℝ) * ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ)))
          @RealTerm.zero (((((((@strongRulesmul_rules false ((Nat.cast P.B.r : ℝ)) ((Nat.cast (card P.Key) : ℝ)
          * (Nat.cast (card P.V) : ℝ))).2).2).2).2).2).1 ((@strongRulesnat_rules P.B.r).1)) (@strongchainSW
          @RealTerm.zero ((Nat.cast P.B.r : ℝ) * (Nat.cast (card P.Key * card P.V) : ℝ)) ((Nat.cast P.B.r : ℝ) *
          ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ))) w351 (@RealTerm.eqLe ((Nat.cast P.B.r : ℝ)
          * (Nat.cast (card P.Key * card P.V) : ℝ)) ((Nat.cast P.B.r : ℝ) * ((Nat.cast (card P.Key) : ℝ) *
          (Nat.cast (card P.V) : ℝ))) (@Monomial.Proof.dist ((Nat.cast P.B.r : ℝ)) ((Nat.cast (card P.Key * card
          P.V) : ℝ)) ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.r : ℝ) * (Nat.cast
          (card P.Key * card P.V) : ℝ)) ((Nat.cast P.B.r : ℝ) * ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card
          P.V) : ℝ))) (@Monomial.Proof.rfl' ((Nat.cast P.B.r : ℝ) * (Nat.cast (card P.Key * card P.V) : ℝ)))
          (@Monomial.Proof.rfl' ((Nat.cast P.B.r : ℝ) * ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) :
          ℝ)))) w354))));
      let w389 := @strongRulesexp_false 1000;
      let w410 := @Rules.nat_pow P.B.b 10010;
      let w449 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10010 rfl).2;
      let w456 := @Rules.nat_pow P.B.b 10000;
      let w470 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10000 rfl).2;
      let w527 := @RealTerm.le ((Nat.cast (card P.Key) : ℝ)) @RealTerm.zero;
      let w540 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w389.1 P.large;
      endW (sumW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step w316)) (plusW w304) (@strongliftLe false
          ((Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V) P.B.b (cardV P))
          (@strongRealTermnotLe ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le
          ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero) ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ))
          @RealTerm.zero (w329.1 ((@strongRulesnat_rules (card P.Key)).1)) w359))))) (mulW 399929 (strongTest
          (Pack.zeroM (Pack.Env.mk 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000
          (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000
          (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000
          (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000 (Pack.up 5614000
          1))))))))))))))))))))) w171)) (plusW w316) @strongRulesone_rule))) (sumW (strongTest (sM 100 (minusW
          (step w314))) (sP 70 (plusW w316)) @strongRuleslog_two_false.2) (sumW (mulW 99 (testEq (minusW (step
          w300)) (plusW w314) (@Rules.compareEq false ((Nat.cast P.B.r : ℝ)) ((Nat.cast (2 * P.B.b ^ 10000) :
          ℝ)) (@Asym.natEq P.B.r (2 * P.B.b ^ 10000) P.valid.r_eq)))) (mulW 399 (testRev (minusW w306) (plusW
          (step w306)) w389.2))))) (sumW (sumW (mulW 99 (testEq (minusW w314) (plusW w310) (@Rules.compareEq
          false ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ))
          (@Rules.nat_mul 2 (P.B.b ^ 10000))))) (sumW (mulW 99 (testEq (minusW (step w312)) (plusW (step w304))
          (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5) (@Rules.nat_pow P.B.b
          5)))) (mulW 99 (testRev (minusW (step w302)) (plusW w312) (@Rules.compareEq false ((Nat.cast (P.B.b ^
          10010) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10010) w410))))) (sumW (mulW 99 (testEq (minusW (step w310))
          (plusW w302) (@Rules.compareEq false ((Nat.cast (P.B.r * (card P.Key * card P.V)) : ℝ)) ((Nat.cast
          P.B.r : ℝ) * (Nat.cast (card P.Key * card P.V) : ℝ)) w349))) (sumW (mulW 399 (testRev (sM 1000 (minusW
          w316)) (plusW w306) (@Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000)))) (mulW 99
          (testEq (minusW (step w304)) (sP 5 (plusW w304)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ))
          5 rfl).2).2).1))))))) (sumW (sumW (sumW (mulW 99 (testRev (sM 10010 (minusW w304)) (plusW (step w302))
          w449.2.1)) (mulW 99 (testEq (minusW (step w308)) (plusW (step w298)) (@Rules.compareEq false
          ((Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000) w456)))) (sumW (mulW 99 (testEq
          (minusW w300) (plusW w298) (@Rules.compareEq false ((Nat.cast (card P.Key * card P.V) : ℝ)) ((Nat.cast
          (card P.Key) : ℝ) * (Nat.cast (card P.V) : ℝ)) w354))) (sumW (mulW 99 (testEq (minusW (step w298)) (sP
          10000 (plusW w304)) w470.2.1)) (mulW 99 (testEq (minusW w308) (plusW (step w314)) (@Rules.Scale.K2
          false)))))) (sumW (sumW (mulW 399 (testLE (minusW (step w306)) (plusW w304) (@strongliftLe false (rexp
          1000) ((Nat.cast P.B.b : ℝ)) P.large w389.1))) (sumW (mulW 99 (testEq (minusW w302) (aP (plusW (step
          w300)) (plusW w300)) ((((((((((((@strongRulesmul_rules false ((Nat.cast P.B.r : ℝ)) ((Nat.cast (card
          P.Key * card P.V) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 w351))) (mulW 99 (testEq (minusW w298) (aP
          (plusW (start w171)) (plusW (step w316))) (w329.2.2.2.2.2.1 w359))))) (sumW (mulW 99 (testLE (minusW
          (start w171)) (plusW (step w312)) (@strongliftLe false ((Nat.cast (card P.Key) : ℝ)) ((Nat.cast (P.B.b
          ^ 5) : ℝ)) (@Asym.natLe (card P.Key) (P.B.b ^ 5) (cardKey P)) (@strongRealTermnotLe ((Nat.cast (card
          P.Key) : ℝ)) @RealTerm.zero (@strongrevLe w527 ((Nat.cast (card P.Key) : ℝ) * (Nat.cast (card P.V) :
          ℝ)) @RealTerm.zero (@skipGuard w527 (@RealTerm.le @RealTerm.zero ((Nat.cast (card P.V) : ℝ))) w333
          w329.2.1 ((@strongRulesnat_rules (card P.V)).1)) w359))))) (sumW (mulW 99 (strongTest (minusW w312)
          (plusW (step w310)) (@strongliftLt false ((Nat.cast (P.B.b ^ 10010) : ℝ)) ((Nat.cast (P.B.r * (card
          P.Key * card P.V)) : ℝ)) w347 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10010) ((Nat.cast
          (P.B.b ^ 10010) : ℝ)) (w449.1 w540) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 10010) : ℝ)) ((Nat.cast P.B.b
          : ℝ) ^ 10010) w410))))) (mulW 99 (testEq (minusW w310) (aP (plusW (step w308)) (plusW w308))
          ((@strongRulesScalelift false ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (P.B.b ^
          10000) : ℝ)) false 2 1 (@Rules.Scale.left ((Nat.cast 2 : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2
          1 (@Rules.Scale.nat 2)) rfl).1 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10000)
          ((Nat.cast (P.B.b ^ 10000) : ℝ)) (w470.1 w540) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 10000) : ℝ))
          ((Nat.cast P.B.b : ℝ) ^ 10000) w456)))))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma powerPage : P.degree = P.pages * P.B.b ^ 50000 := P.degree_eq

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma pages_pos : 0 < P.pages := NeZero.pos _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  exact (Classical.byContradiction (fun hyp0 =>
      let w42 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w48 := @Rules.L false ((Nat.cast (P.B.n ^ card P.B.W) : ℝ));
      let w51 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w59 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 103);
      let w75 := @Rules.L false (rexp 1000);
      let w86 := stack w42 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 101)) (stack (@Rules.L false w48)
          (stack (@Rules.L false w51) (stack (@Rules.L false ((Nat.cast (card P.B.W) : ℝ))) (stack (@Rules.L
          false ((Nat.cast (card P.B.W) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ))) (stack w59 (stack 1000
          (stack 1 (stack w75 (@Pack.Slots.nil 4444))))))))));
      let w138 := step (start w86);
      let w140 := step (step w138);
      let w152 := (((((@strongRulesmul_rules false ((Nat.cast (card P.B.W) : ℝ)) w51).2).2).2).2).2;
      let w157 := @Rules.L false ((Nat.cast P.B.n : ℝ) ^ card P.B.W);
      let w160 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 103 rfl;
      let w163 := w160.1 ((@strongRulesnat_rules P.B.b).1);
      let w165 := @strongAsymrealNLe (log (Nat.cast (P.B.n ^ card P.B.W) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 103)
          hyp0;
      let w167 := @Rules.nat_pow P.B.n (card P.B.W);
      let w168 := @Rules.compareEq false ((Nat.cast (P.B.n ^ card P.B.W) : ℝ)) ((Nat.cast P.B.n : ℝ) ^ card
          P.B.W) w167;
      let w169 := @RealTerm.eqLe w48 w157 w168;
      let w173 := ((@strongRulespow_rules false ((Nat.cast P.B.n : ℝ)) (card P.B.W)).2).2;
      let w176 := @strongchainSW @RealTerm.zero w157 ((Nat.cast (card P.B.W) : ℝ) * Rules.L false (Nat.cast
          P.B.n : ℝ)) (@strongchainSW @RealTerm.zero w48 w157 (@strongchainWS @RealTerm.zero ((Nat.cast P.B.b :
          ℝ) ^ 103) w48 w163 w165) w169) (@RealTerm.eqLe w157 ((Nat.cast (card P.B.W) : ℝ) * Rules.L false
          (Nat.cast P.B.n : ℝ)) w173.1);
      let w183 := step (step w140);
      let w185 := step (step w183);
      let w188 := @strongRulesone_rule;
      let w194 := plusW (start w86);
      let w202 := step (step w185);
      let w204 := @strongRulesexp_false 1000;
      let w218 := @RealTerm.scale 1000 1;
      let w223 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w235 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w204.1;
      let w256 := stack ((Nat.cast P.B.n : ℝ) ^ card P.B.W) (stack 1 (@Pack.Slots.nil 1769251643850756));
      let w270 := step (start w256);
      let w307 := start (stack w157 (stack ((Nat.cast P.B.n : ℝ) ^ card P.B.W) (stack 1 (@Pack.Slots.nil
          1769251648307204))));
      let w309 := step (step w307);
      let w313 := @RealTerm.scale 6749159424 1;
      let w342 := start (stack ((Nat.cast P.B.b : ℝ) ^ 103) (stack w59 (stack 1 (@Pack.Slots.nil
          27001094148))));
      let w344 := step (step w342);
      let w376 := start (stack w42 (stack w59 (stack 1 (@Pack.Slots.nil 412416))));
      let w378 := step (step w376);
      endW (sumW (sumW (sumW (testLE (minusW w140) (plusW w138) (@strongliftLe false w51 ((Nat.cast P.B.b : ℝ) ^
          101) P.valid.n_high (@strongRealTermnotLe w51 @RealTerm.zero (@strongrevLe (@RealTerm.le w51
          @RealTerm.zero) ((Nat.cast (card P.B.W) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ)) @RealTerm.zero
          (w152.1 ((@strongRulesnat_rules (card P.B.W)).1)) w176)))) (mulW 999 (strongTest (Pack.zeroM
          (Pack.Env.mk 4444 (Pack.up 4444 (Pack.up 4444 (Pack.up 4444 (Pack.up 4444 (Pack.up 4444 (Pack.up 4444
          (Pack.up 4444 (Pack.up 4444 (Pack.up 4444 (Pack.up 4444 1)))))))))) w86)) (plusW (step w185)) w188)))
          (sumW (testEq (minusW w138) (sP 101 w194) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 101
          rfl).2).2).1)) (sumW (testRev (minusW w185) (plusW w202) w204.2) (testRev (sM 103 (minusW (start
          w86))) (plusW (step w183)) w160.2.2.1)))) (sumW (sumW (testRev (sM 1000 (minusW (step w185))) (plusW
          w185) w223) (sumW (testEq (minusW (step w138)) (plusW w183) (@Rules.compareEq false w48 ((Nat.cast
          (card P.B.W) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ)) (@eqComp w48 w157 ((Nat.cast (card P.B.W) : ℝ)
          * Rules.L false (Nat.cast P.B.n : ℝ)) (@eqFlip w157 w48 (@eqFlip w48 w157 w168)) w173.1))) (testLE
          (minusW w202) w194 w235))) (sumW (strongTest (minusW (step w183)) (plusW (step w138)) (@strongliftLt
          false ((Nat.cast P.B.b : ℝ) ^ 103) w48 w165 (w160.2.1 (@strongchainSW @RealTerm.zero (rexp 1000)
          ((Nat.cast P.B.b : ℝ)) w204.1 P.large)))) (sumW (testLE (minusW (step w140)) w194 (@strongliftLe false
          ((Nat.cast (card P.B.W) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.B.W) P.B.b (cardW P))
          (@strongRealTermnotLe ((Nat.cast (card P.B.W) : ℝ)) @RealTerm.zero (@strongrevEq (@RealTerm.le
          ((Nat.cast (card P.B.W) : ℝ)) @RealTerm.zero) ((Nat.cast P.B.n : ℝ) ^ card P.B.W) 1 w173.2.1
          (strongEndLT (plusW w270) (minusW (start w256)) 0 (sumW (strongTest (sM 442312910962688 (minusW w270))
          (plusW (start w256)) (strongEndLT (sP 442312910962688 (plusW w309)) (minusW (step w307)) 0 (sumW (mulW
          65535 (strongTest (sM 6749159424 (minusW w309)) (plusW w307) (@strongchainSW w313 w48 w157
          (@strongchainSW w313 ((Nat.cast P.B.b : ℝ) ^ 103) w48 (strongEndLT (sP 6749159424 (plusW w344))
          (minusW w342) 0 (sumW (mulW 65535 (testLE (sM 103000 (minusW w344)) (plusW (step w342)) (endLE (sP
          103000 (plusW w378)) (minusW (step w376)) 0 (sumW (mulW 102 (testLE (sM 1000 (minusW w378)) (plusW
          w376) (@chainWW w218 w75 w42 (@chainWW w218 1000 w75 (@RealTerm.eqGe 1000 w218 w223) (@RealTerm.eqGe
          w75 1000 w204.2)) w235))) (testRev (sM 103 (minusW w376)) (plusW (step w376)) w160.2.2.1)) rfl)))
          (strongTest (sM 65536 (minusW (step w342))) (aP (plusW w342) (sP 1048576 (plusW w344)))
          (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 103)).2).1 w163))) rfl) (@strongRealTermweaken
          ((Nat.cast P.B.b : ℝ) ^ 103) w48 w165)) w169))) (strongTest (sM 65536 (minusW w307)) (aP (plusW (step
          w307)) (sP 1048576 (plusW w309))) (((@strongRuleslog_rules false ((Nat.cast P.B.n : ℝ) ^ card
          P.B.W)).2).1 (@chainWW @RealTerm.zero ((Nat.cast (P.B.n ^ card P.B.W) : ℝ)) ((Nat.cast P.B.n : ℝ) ^
          card P.B.W) ((@strongRulesnat_rules (P.B.n ^ card P.B.W)).1) (@RealTerm.eqLe ((Nat.cast (P.B.n ^ card
          P.B.W) : ℝ)) ((Nat.cast P.B.n : ℝ) ^ card P.B.W) w167))))) rfl)) (mulW 442312910962686 (strongTest
          (Pack.zeroM (Pack.Env.mk 1769251643850756 (Pack.up 1769251643850756 (Pack.up 1769251643850756 1))
          w256)) (plusW w270) w188))) rfl))))) (testEq (minusW w183) (aP (plusW (step w140)) (plusW w140))
          (w152.2.2.2.2.2.1 w176)))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  exact (Classical.byContradiction (fun hyp0 =>
      let w41 := @Rules.L false ((Nat.cast P.pages : ℝ));
      let w43 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 104);
      let w54 := @Rules.L false 2;
      let w67 := @Rules.L false (rexp 1000);
      let w68 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w73 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 103);
      let w74 := @Rules.L false ((Nat.cast P.degree : ℝ) + 1);
      let w75 := @Rules.L false w74;
      let w85 := stack (@Rules.L false w41) (stack w43 (stack w54 (stack 1000 (stack w67 (stack w68 (stack 1
          (stack w73 (stack w75 (@Pack.Slots.nil 222400)))))))));
      let w148 := step (start w85);
      let w150 := step (step w148);
      let w153 := step (step w150);
      let w156 := @strongRulesexp_false 1000;
      let w158 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w156.1;
      let w164 := plusW (step w153);
      let w165 := @strongRulesone_rule;
      let w175 := @strongRuleslog_two_false.2;
      let w178 := step (step w153);
      let w186 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 103 rfl).2).2).1;
      let w202 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 104 rfl).2;
      let w207 := @RealTerm.scale 1000 1;
      let w212 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w220 := @strongAsymrealNLe (log ((Nat.cast P.degree : ℝ) + 1)) ((Nat.cast P.B.b : ℝ) ^ 104) hyp0;
      let w221 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w156.1 P.large;
      let w223 := @strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 104) w74 w220 (w202.1 w221);
      let w229 := @Rules.L false 1;
      let w230 := @Rules.log_one_rule false;
      let w240 := @strongchainWS @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast P.pages : ℝ)) (@RealTerm.eqGe
          ((Nat.cast 0 : ℝ)) @RealTerm.zero (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1
          (@Rules.Scale.nat 0))) ((@strongAsymnatLt 0 P.pages (pages_pos P)).1);
      let w249 := stack w68 (stack w73 (@Pack.Slots.nil 416));
      let w261 := Pack.Env.mk 416 (Pack.up 416 (Pack.up 416 1)) w249;
      let w264 := step (start w249);
      let w273 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w284 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w273;
      let w289 := step (start w273);
      let w299 := @RealTerm.eqGe w67 1000 w156.2;
      let w325 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 104) w74 ((@strongRulespowEvenRules
          ((Nat.cast P.B.b : ℝ)) 104 (@Rules.powEven 52)).1) w220;
      let w371 := stack w74 (stack (@Rules.L false ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ))) (stack (@Rules.L
          false ((Nat.cast P.degree : ℝ))) (stack ((Nat.cast P.B.b : ℝ) ^ 104) (stack (@Rules.L false ((Nat.cast
          P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 50000))
          (stack w41 (stack w43 (stack w54 (stack w68 (stack 1 (stack w75 (@Pack.Slots.nil
          583586729539099658999085900))))))))))));
      let w461 := plusW (start w371);
      let w463 := step (start w371);
      let w465 := step (step w463);
      let w467 := step (step w465);
      let w473 := step (step w467);
      let w475 := step (step w473);
      let w477 := plusW (step w475);
      let w488 := @Asym.natEq P.degree (P.pages * P.B.b ^ 50000) (powerPage P);
      let w507 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 50000 rfl).2;
      let w519 := @Rules.nat_mul P.pages (P.B.b ^ 50000);
      let w525 := @Monomial.Proof.dist ((Nat.cast P.pages : ℝ)) ((Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast
          P.B.b : ℝ) ^ 50000) ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ)
          * (Nat.cast P.B.b : ℝ) ^ 50000) (@Monomial.Proof.rfl' ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^
          50000) : ℝ))) (@Monomial.Proof.rfl' ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000))
          (@Rules.nat_pow P.B.b 50000);
      let w533 := step (step w475);
      let w555 := @strongRulesmul_rules false ((Nat.cast P.pages : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 50000);
      let w567 := w555.1 w240 (w507.1 w221);
      let w571 := @RealTerm.scale 18446744073709551616 1;
      let w589 := stack w43 (stack w54 (stack w229 (stack 1 (@Pack.Slots.nil 4162640))));
      let w623 := Pack.Env.mk 4162640 (Pack.up 4162640 (Pack.up 4162640 (Pack.up 4162640 (Pack.up 4162640 1))))
          w589;
      let w625 := step (start w589);
      let w641 := step (step w625);
      let w660 := start (stack w54 (stack 1 (@Pack.Slots.nil 680)));
      let w702 := start (stack w43 (stack w68 (stack 1 (@Pack.Slots.nil 416420))));
      let w704 := step (step w702);
      let w748 := stack ((Nat.cast P.degree : ℝ) + 1) (stack ((Nat.cast P.degree : ℝ)) (stack 1 (@Pack.Slots.nil
          12)));
      let w761 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w748;
      let w765 := Pack.zeroM w761;
      let w766 := step (start w748);
      let w768 := @strongRulesnat_rules P.degree;
      let w779 := @Rules.add_rule ((Nat.cast P.degree : ℝ)) 1;
      let w804 := start (stack ((Nat.cast P.degree : ℝ) + 1) (stack ((Nat.cast P.degree : ℝ)) (stack 1
          (@Pack.Slots.nil 16))));
      let w811 := plusW (step w804);
      let w812 := step (step w804);
      endW (sumW (sumW (sumW (mulW 49 (testLE (minusW (step w150)) (plusW w153) w158)) (mulW 49929 (strongTest
          (Pack.zeroM (Pack.Env.mk 222400 (Pack.up 222400 (Pack.up 222400 (Pack.up 222400 (Pack.up 222400
          (Pack.up 222400 (Pack.up 222400 (Pack.up 222400 (Pack.up 222400 (Pack.up 222400 1))))))))) w85)) w164
          w165))) (sumW (strongTest (sM 100 (minusW (step w148))) (sP 70 w164) w175) (sumW (mulW 49 (testEq
          (minusW w178) (sP 103 (plusW w153)) w186)) (mulW 49 (testRev (minusW w150) (plusW (step w150))
          w156.2))))) (sumW (sumW (mulW 49 (testRev (sM 104 (minusW w153)) (plusW w148) w202.2.1)) (mulW 49
          (testRev (sM 1000 (minusW (step w153))) (plusW w150) w212))) (sumW (mulW 49 (strongTest (minusW w148)
          (plusW (step w178)) w223)) (sumW (mulW 49 (testLE (minusW (start w85)) (plusW w178) (@Rules.weak_le
          false w41 ((Nat.cast P.B.b : ℝ) ^ 103) (pages_log P) (@chainWW @RealTerm.zero w229 w41 (@RealTerm.eqGe
          w229 @RealTerm.zero w230) (@strongliftLe false 1 ((Nat.cast P.pages : ℝ)) ((@strongRulesnat_rules
          P.pages).2 w240) w165)) (@strongRealTermweaken @RealTerm.zero w73 (strongEndLT (Pack.zeroP w261)
          (minusW w264) 0 (sumW (mulW 102 (strongTest (Pack.zeroM w261) (plusW (start w249)) (@strongchainSW
          @RealTerm.zero w67 w68 (@strongchainSW @RealTerm.zero 1000 w67 (strongEndLT (Pack.zeroP w284) (minusW
          (start w273)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w284) (plusW w289) w165)) (testRev (sM 1000
          (minusW w289)) (plusW (start w273)) w212)) rfl) w299) w158))) (testRev (sM 103 (minusW (start w249)))
          (plusW w264) w186)) rfl))))) (mulW 49 (testLE (minusW (step w178)) (aP (plusW (start w85)) (sP 2
          (plusW (step w148)))) (@strongRulescompareLe false false false 0 2 w74 w41 w325 (endLE w461 (sM 4
          (minusW (step w467))) 2662399 (sumW (sumW (sumW (mulW 145896682384774290019860479 (strongTest
          (Pack.zeroM (Pack.Env.mk 583586729539099658999085900 (Pack.up 583586729539099658999085900 (Pack.up
          583586729539099658999085900 (Pack.up 583586729539099658999085900 (Pack.up 583586729539099658999085900
          (Pack.up 583586729539099658999085900 (Pack.up 583586729539099658999085900 (Pack.up
          583586729539099658999085900 (Pack.up 583586729539099658999085900 (Pack.up 583586729539099658999085900
          (Pack.up 583586729539099658999085900 (Pack.up 583586729539099658999085900 (Pack.up
          583586729539099658999085900 1)))))))))))) w371)) w477 w165)) (sumW (mulW 106495 (strongTest (sM 100
          (minusW (step w473))) (sP 70 w477) w175)) (mulW 10649599 (testEq (minusW (step w463)) (plusW w463)
          (@Rules.compareEq false ((Nat.cast P.degree : ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) w488)))))
          (sumW (mulW 7909074 (strongTest (minusW w465) w461 w220)) (sumW (mulW 5119999999 (testRev (sM 104
          (minusW w475)) (plusW w473) w202.2.1)) (mulW 10649599 (testEq (minusW w467) (sP 50000 (plusW w475))
          w507.2.1))))) (sumW (sumW (mulW 10649599 (testEq (minusW w463) (plusW (step w465)) (@Rules.compareEq
          false ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^
          50000) (@eqComp ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b
          ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000) (@eqFlip ((Nat.cast P.pages :
          ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) (@eqFlip ((Nat.cast
          (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) w519))
          w525)))) (sumW (mulW 78124 (strongTest (sM 65536 (minusW w533)) (aP w461 (sP 1048576 w477))
          (((@strongRuleslog_rules false w74).2).1 (@strongRealTermweaken @RealTerm.zero w74 w325)))) (mulW
          5119999999 (strongTest (minusW w473) (plusW w533) w223)))) (sumW (mulW 10649599 (testEq (minusW (step
          w465)) (aP (plusW (step w467)) (plusW w467)) (w555.2.2.2.2.2.2.2.2.2.2.1 w567))) (sumW (mulW 7909074
          (strongTest (sM 18446744073709551616 (minusW (step w475))) (plusW w465) (@strongRealTermnotLe
          ((Nat.cast P.B.b : ℝ) ^ 104) w571 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 104) w571) w43
          (@RealTerm.add w229 (@RealTerm.scale 64 w54)) (@strongRulescompareLe false false false 0 64 ((Nat.cast
          P.B.b : ℝ) ^ 104) 1 (w202.1 w221)) (strongEndLT (aP (plusW (step w625)) (sP 64 (plusW w625))) (minusW
          (start w589)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step w625)) (Pack.zeroP w623) (@RealTerm.eqLe
          w229 @RealTerm.zero w230))) (mulW 63 (strongTest (sM 10 (minusW w625)) (sP 7 (plusW w641))
          (strongEndLT (sP 10 (plusW w660)) (sM 7 (minusW (step w660))) 9 (strongTest (sM 100 (minusW w660)) (sP
          70 (plusW (step w660))) w175) rfl)))) (sumW (mulW 9 (testLE (sM 104000 (minusW w641)) (plusW (start
          w589)) (endLE (sP 104000 (plusW w704)) (minusW w702) 0 (sumW (mulW 103 (testLE (sM 1000 (minusW w704))
          (plusW (step w702)) (@chainWW w207 w67 w68 (@chainWW w207 1000 w67 (@RealTerm.eqGe 1000 w207 w212)
          w299) w158))) (testRev (sM 104 (minusW (step w702))) (plusW w702) w202.2.1)) rfl))) (mulW 1039551
          (strongTest (Pack.zeroM w623) (plusW w641) w165)))) rfl))))) (mulW 10649599 (testLE (minusW (start
          w371)) (aP (plusW (step w463)) (sP 1 (plusW (step w473)))) (@strongRulescompareLe false false false 0
          1 ((Nat.cast P.degree : ℝ) + 1) ((Nat.cast P.degree : ℝ)) (strongEndLT (Pack.zeroP w761) (minusW
          (start w748)) 0 (sumW (testLE w765 (plusW w766) w768.1) (sumW (strongTest w765 (plusW (step w766))
          w165) (testRev (aM (minusW w766) (minusW (step w766))) (plusW (start w748)) w779))) rfl) (endLE (plusW
          w804) (sM 2 (minusW (step w804))) 0 (sumW (testEq (minusW w804) (aP w811 (plusW w812)) w779) (testLE
          (minusW w812) w811 (w768.2 (@strongchainSW @RealTerm.zero ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ))
          ((Nat.cast P.degree : ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^
          50000) : ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast
          P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000) ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ))
          w567 (@RealTerm.eqGe ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ)
          * (Nat.cast P.B.b : ℝ) ^ 50000) w525)) (@RealTerm.eqGe ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ))
          ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) w519)) (@RealTerm.eqGe ((Nat.cast P.degree :
          ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) w488))))) rfl)))))))) rfl)))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  exact (Classical.byContradiction (fun hyp0 =>
      let w62 := @Rules.L false ((Nat.cast (P.degree + 1) : ℝ));
      let w63 := @Rules.L false w62;
      let w67 := @Rules.L false ((Nat.cast (card P.L.Axis) : ℝ));
      let w71 := @Rules.L false ((Nat.cast (card P.L.Axis) : ℝ) * Rules.L false (Nat.cast (P.degree + 1) : ℝ));
      let w76 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 502);
      let w77 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 610);
      let w90 := @Rules.L false (rexp 1000);
      let w91 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w101 := @Rules.L false ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ));
      let w102 := @Rules.L false w101;
      let w111 := @Rules.L false 2;
      let w119 := @Rules.L false ((Nat.cast P.degree : ℝ) + 1);
      let w127 := @Rules.L false ((Nat.cast (P.B.b ^ 502) : ℝ));
      let w142 := stack w63 (stack w67 (stack w71 (stack w76 (stack w77 (stack 1000 (stack w90 (stack w91 (stack
          (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 104)) (stack w102 (stack w111 (stack (@Rules.L false w119)
          (stack w127 (stack 1 (@Pack.Slots.nil 1851200))))))))))))));
      let w234 := step (start w142);
      let w236 := step (step w234);
      let w238 := step (step w236);
      let w240 := step (step w238);
      let w242 := step (step w240);
      let w244 := step (step w242);
      let w252 := @Rules.L false 1;
      let w253 := @Pack.Slots.nil 12;
      let w256 := stack w119 (stack w111 (stack w252 w253));
      let w271 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w256;
      let w277 := Pack.zeroM w271;
      let w278 := step (start w256);
      let w281 := @Rules.log_one_rule false;
      let w282 := @RealTerm.eqGe w252 @RealTerm.zero w281;
      let w290 := stack w111 (stack 1 (@Pack.Slots.nil 676));
      let w304 := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) w290;
      let w309 := step (start w290);
      let w311 := @strongRulesone_rule;
      let w321 := @strongRuleslog_two_false;
      let w338 := @Pack.Slots.nil 16;
      let w355 := start (stack ((Nat.cast P.degree : ℝ) + 1) (stack ((Nat.cast P.degree : ℝ)) (stack 1 w338)));
      let w357 := step (step w355);
      let w363 := @strongRulesnat_rules P.degree;
      let w366 := stack ((Nat.cast P.degree : ℝ)) w338;
      let w369 := stack ((Nat.cast 1 : ℝ)) (stack ((Nat.cast (P.degree + 1) : ℝ)) (stack 1 w366));
      let w387 := step (start w369);
      let w389 := step (step w387);
      let w394 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
      let w395 := @RealTerm.eqLe ((Nat.cast 1 : ℝ)) 1 w394;
      let w402 := stack ((Nat.cast 1 : ℝ)) (stack ((Nat.cast (P.degree + 1) : ℝ)) (stack ((Nat.cast P.degree :
          ℝ)) w253));
      let w408 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w402;
      let w411 := step (start w402);
      let w413 := Pack.zeroM w408;
      let w427 := @Rules.nat_add P.degree 1;
      let w431 := strongEndLT (Pack.zeroP w408) (minusW w411) 0 (sumW (testLE w413 (plusW (step w411)) w363.1)
          (sumW (strongTest w413 (plusW (start w402)) (@strongchainSW @RealTerm.zero 1 ((Nat.cast 1 : ℝ)) w311
          (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 w394))) (testRev (aM (minusW (step w411)) (minusW (start w402)))
          (plusW w411) w427))) rfl;
      let w440 := (((((@strongRulesmul_rules false ((Nat.cast (card P.L.Axis) : ℝ)) w62).2).2).2).2).2;
      let w445 := @Rules.L false ((Nat.cast (P.degree + 1) : ℝ) ^ card P.L.Axis);
      let w448 := @Rules.L false ((Nat.cast ((P.degree + 1) ^ card P.L.Axis) : ℝ));
      let w452 := (@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 610 (@Rules.powEven 305)).1;
      let w454 := @strongAsymrealNLe (log (Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ)) ((Nat.cast P.B.b : ℝ) ^
          610) hyp0;
      let w455 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 610) w101 w452 w454;
      let w457 := @Asym.natLe (card (Mon P.L.Axis P.degree)) ((P.degree + 1) ^ card P.L.Axis) (Mon.card_le
          P.L.Axis P.degree);
      let w458 := @RealTerm.le ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ)) @RealTerm.zero;
      let w461 := @strongRuleslog_rules false ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ));
      let w464 := (@strongRulesnat_rules (card (Mon P.L.Axis P.degree))).1;
      let w468 := @strongliftLe false ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ)) ((Nat.cast ((P.degree + 1)
          ^ card P.L.Axis) : ℝ)) w457 (@strongRealTermnotLe ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ))
          @RealTerm.zero (@strongrevEq w458 w101 @RealTerm.zero (@skipGuard w458 (@RealTerm.le @RealTerm.zero
          ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ))) (@RealTerm.eq w101 @RealTerm.zero) w461.1 w464)
          w455));
      let w470 := @Rules.nat_pow (P.degree + 1) (card P.L.Axis);
      let w471 := @Rules.compareEq false ((Nat.cast ((P.degree + 1) ^ card P.L.Axis) : ℝ)) ((Nat.cast (P.degree
          + 1) : ℝ) ^ card P.L.Axis) w470;
      let w476 := ((@strongRulespow_rules false ((Nat.cast (P.degree + 1) : ℝ)) (card P.L.Axis)).2).2;
      let w479 := @strongchainSW @RealTerm.zero w445 ((Nat.cast (card P.L.Axis) : ℝ) * Rules.L false (Nat.cast
          (P.degree + 1) : ℝ)) (@strongchainSW @RealTerm.zero w448 w445 (@strongchainSW @RealTerm.zero w101 w448
          w455 w468) (@RealTerm.eqLe w448 w445 w471)) (@RealTerm.eqLe w445 ((Nat.cast (card P.L.Axis) : ℝ) *
          Rules.L false (Nat.cast (P.degree + 1) : ℝ)) w476.1);
      let w481 := @strongRealTermnotLe w62 @RealTerm.zero (@strongrevLe (@RealTerm.le w62 @RealTerm.zero)
          ((Nat.cast (card P.L.Axis) : ℝ) * Rules.L false (Nat.cast (P.degree + 1) : ℝ)) @RealTerm.zero (w440.1
          ((@strongRulesnat_rules (card P.L.Axis)).1)) w479);
      let w493 := strongEndLT (Pack.zeroP (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1))))
          w369)) (minusW w389) 0 (sumW (testLE (minusW (start w369)) (plusW (step w387)) w395) (sumW (strongTest
          (minusW (step w387)) (plusW w387) (@strongRealTermnotLe ((Nat.cast (P.degree + 1) : ℝ)) 1
          (@strongrevLe (@RealTerm.le ((Nat.cast (P.degree + 1) : ℝ)) 1) w62 w252 (@strongRulescompareLe false
          false false 0 0 ((Nat.cast (P.degree + 1) : ℝ)) 1 w431) (@strongchainWS w252 @RealTerm.zero w62
          (@RealTerm.eqLe w252 @RealTerm.zero w281) w481)))) (testEq (minusW w387) (aP (plusW w389) (plusW
          (start w369))) w427))) rfl;
      let w500 := @Rules.add_rule ((Nat.cast P.degree : ℝ)) 1;
      let w514 := step (step w244);
      let w529 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 502)
          (@Rules.nat_pow P.B.b 502);
      let w545 := @strongRulesexp_false 1000;
      let w554 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 610 rfl).2;
      let w568 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 502 rfl).2).2).1;
      let w571 := @RealTerm.scale 1000 1;
      let w576 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w583 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w545.1;
      let w590 := @strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 610) w101 w454 (w554.1 (@strongchainSW
          @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w545.1 P.large));
      let w605 := w440.2.2.2.2.2.1 w479;
      let w620 := stack ((Nat.cast (P.degree + 1) : ℝ) ^ card P.L.Axis) (stack 1 (@Pack.Slots.nil
          10479445320138756));
      let w634 := step (start w620);
      let w638 := @RealTerm.scale 2619861330034688 1;
      let w671 := start (stack w101 (stack ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ)) (stack 1
          (@Pack.Slots.nil 10479445324595204))));
      let w673 := step (step w671);
      let w706 := start (stack ((Nat.cast P.B.b : ℝ) ^ 610) (stack w77 (stack 1 (@Pack.Slots.nil
          159908102148))));
      let w708 := step (step w706);
      let w740 := start (stack w77 (stack w91 (stack 1 (@Pack.Slots.nil 2442444))));
      let w742 := step (step w740);
      let w804 := @strongliftLe false ((Nat.cast (card P.L.Axis) : ℝ)) ((Nat.cast (P.B.b ^ 502) : ℝ))
          (@Asym.natLe (card P.L.Axis) (P.B.b ^ 502) (cardAxis P)) (@strongRealTermnotLe ((Nat.cast (card
          P.L.Axis) : ℝ)) @RealTerm.zero (@strongrevEq (@RealTerm.le ((Nat.cast (card P.L.Axis) : ℝ))
          @RealTerm.zero) ((Nat.cast (P.degree + 1) : ℝ) ^ card P.L.Axis) 1 w476.2.1 (strongEndLT (plusW w634)
          (minusW (start w620)) 0 (sumW (strongTest (sM 2619861330034688 (minusW w634)) (plusW (start w620))
          (@strongchainSW w638 ((Nat.cast ((P.degree + 1) ^ card P.L.Axis) : ℝ)) ((Nat.cast (P.degree + 1) : ℝ)
          ^ card P.L.Axis) (@strongchainSW w638 ((Nat.cast (card (Mon P.L.Axis P.degree)) : ℝ)) ((Nat.cast
          ((P.degree + 1) ^ card P.L.Axis) : ℝ)) (strongEndLT (sP 2619861330034688 (plusW w673)) (minusW (step
          w671)) 0 (sumW (mulW 65535 (strongTest (sM 39975911424 (minusW w673)) (plusW w671) (@strongchainSW
          (@RealTerm.scale 39975911424 1) ((Nat.cast P.B.b : ℝ) ^ 610) w101 (strongEndLT (sP 39975911424 (plusW
          w708)) (minusW w706) 0 (sumW (mulW 65535 (testLE (sM 610000 (minusW w708)) (plusW (step w706)) (endLE
          (sP 610000 (plusW w742)) (minusW w740) 0 (sumW (mulW 609 (testLE (sM 1000 (minusW w742)) (plusW (step
          w740)) (@chainWW w571 w90 w91 (@chainWW w571 1000 w90 (@RealTerm.eqGe 1000 w571 w576) (@RealTerm.eqGe
          w90 1000 w545.2)) w583))) (testRev (sM 610 (minusW (step w740))) (plusW w740) w554.2.1)) rfl)))
          (strongTest (sM 65536 (minusW (step w706))) (aP (plusW w706) (sP 1048576 (plusW w708)))
          (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 610)).2).1 w452))) rfl) (@strongRealTermweaken
          ((Nat.cast P.B.b : ℝ) ^ 610) w101 w454)))) (strongTest (sM 65536 (minusW w671)) (aP (plusW (step
          w671)) (sP 1048576 (plusW w673))) (w461.2.1 w464))) rfl) w457) (@RealTerm.eqLe ((Nat.cast ((P.degree +
          1) ^ card P.L.Axis) : ℝ)) ((Nat.cast (P.degree + 1) : ℝ) ^ card P.L.Axis) w470))) (mulW
          2619861330034686 (strongTest (Pack.zeroM (Pack.Env.mk 10479445320138756 (Pack.up 10479445320138756
          (Pack.up 10479445320138756 1)) w620)) (plusW w634) w311))) rfl)));
      let w818 := start (stack w101 (stack ((Nat.cast (card P.L.Axis) : ℝ) * Rules.L false (Nat.cast (P.degree +
          1) : ℝ)) (stack w445 (stack w448 w338))));
      let w823 := step (step w818);
      let w837 := @strongRulescompareLe false false false 0 0 w101 ((Nat.cast (card P.L.Axis) : ℝ) * Rules.L
          false (Nat.cast (P.degree + 1) : ℝ)) w455 (endLE (plusW w818) (minusW (step w818)) 0 (sumW (testEq
          (minusW (step w823)) (plusW w823) w471) (sumW (testEq (minusW w823) (plusW (step w818)) w476.1)
          (testLE (minusW w818) (plusW (step w823)) w468))) rfl);
      let w878 := stack w63 (stack w67 (stack w71 (stack w62 (stack w76 (stack w77 (stack 1000 (stack w90 (stack
          w91 (stack w119 (stack (@Rules.L false ((Nat.cast P.degree : ℝ))) (stack w102 (stack w111 (stack w127
          (stack 1 (@Pack.Slots.nil 1426495899200)))))))))))))));
      let w974 := step (start w878);
      let w976 := step (step w974);
      let w980 := step (step w976);
      let w982 := step (step w980);
      let w984 := step (step w982);
      let w989 := step (step w984);
      let w991 := step (step w989);
      let w993 := plusW (step w991);
      let w1017 := plusW (step w982);
      let w1068 := stack ((Nat.cast P.degree : ℝ) + 1) (stack ((Nat.cast P.degree : ℝ)) (stack 1 w253));
      let w1074 := step (start w1068);
      let w1091 := stack 1 (@Pack.Slots.nil 4);
      let w1098 := Pack.zeroM (Pack.Env.mk 4 (Pack.up 4 1) w1091);
      let w1123 := start (stack ((Nat.cast 1 : ℝ)) (stack ((Nat.cast (P.degree + 1) : ℝ)) w366));
      let w1127 := step (step w1123);
      endW (sumW (sumW (sumW (mulW 99 (testLE (minusW w244) (plusW (step w240)) (@strongliftLe false w119
          ((Nat.cast P.B.b : ℝ) ^ 104) (degree_log P) (strongEndLT (Pack.zeroP w271) (minusW (start w256)) 0
          (sumW (testLE w277 (plusW (step w278)) w282) (sumW (strongTest w277 (plusW w278) (strongEndLT
          (Pack.zeroP w304) (minusW (start w290)) 99 (sumW (mulW 68 (testLE (Pack.zeroM w304) (plusW w309)
          (@strongRealTermweaken @RealTerm.zero 1 w311))) (strongTest (sM 69 (minusW w309)) (sP 100 (plusW
          (start w290))) w321.1)) rfl)) (testLE (aM (minusW (step w278)) (sM 1 (minusW w278))) (plusW (start
          w256)) (@strongRulescompareLe false false false 1 0 1 ((Nat.cast P.degree : ℝ) + 1) w311 (endLE (sP 2
          (plusW w357)) (minusW w355) 0 (sumW (testLE (minusW w357) (plusW (step w355)) (w363.2 w493)) (testRev
          (aM (minusW (step w355)) (minusW w357)) (plusW w355) w500)) rfl))))) rfl)))) (sumW (mulW 399929
          (strongTest (Pack.zeroM (Pack.Env.mk 1851200 (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200
          (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200
          (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200 (Pack.up 1851200 1))))))))))))))
          w142)) (plusW w514) w311)) (strongTest (sM 100 (minusW (step w242))) (sP 70 (plusW w514)) w321.2)))
          (sumW (sumW (mulW 99 (testEq (minusW (step w244)) (plusW w236) w529)) (mulW 99 (testEq (minusW (step
          w240)) (sP 104 (plusW w240)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 104 rfl).2).2).1))))
          (sumW (mulW 399 (testRev (minusW w238) (plusW (step w238)) w545.2)) (mulW 99 (testRev (sM 610 (minusW
          w240)) (plusW (step w236)) w554.2.1))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW w236) (sP 502
          (plusW w240)) w568)) (mulW 399 (testRev (sM 1000 (minusW w514)) (plusW w238) w576))) (sumW (mulW 399
          (testLE (minusW (step w238)) (plusW w240) w583)) (mulW 99 (strongTest (minusW (step w236)) (plusW
          w242) w590)))) (sumW (sumW (mulW 99 (testEq (minusW (step w234)) (aP (plusW w234) (plusW (start
          w142))) w605)) (mulW 99 (testLE (minusW w234) (plusW (step w244)) w804))) (sumW (mulW 99 (testLE
          (minusW w242) (plusW (step w234)) w837)) (mulW 99 (testLE (minusW (start w142)) (aP (plusW w244) (sP 1
          (plusW (step w242)))) (@strongRulescompareLe false false false 0 1 w62 w119 w481 (endLE (plusW w976)
          (sM 2 (minusW w984)) 49 (sumW (sumW (sumW (mulW 353841971129 (strongTest (Pack.zeroM (Pack.Env.mk
          1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up
          1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up
          1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up
          1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 (Pack.up 1426495899200 1)))))))))))))))
          w878)) w993 w311)) (sumW (strongTest (sM 100 (minusW (step w989))) (sP 70 w993) w321.2) (mulW 3276799
          (testEq (minusW w991) (plusW (step w976)) w529)))) (sumW (sumW (mulW 353894399 (testRev (minusW (step
          w980)) (plusW w982) w545.2)) (mulW 3276799 (testRev (sM 610 (minusW (step w982))) (plusW w980)
          w554.2.1))) (sumW (mulW 3276799 (testEq (minusW (step w976)) (sP 502 w1017) w568)) (mulW 353894399
          (testRev (sM 1000 (minusW (step w991))) (plusW (step w980)) w576))))) (sumW (sumW (sumW (mulW
          353894399 (testLE (minusW w982) w1017 w583)) (mulW 3276799 (strongTest (minusW w980) (plusW w989)
          w590))) (sumW (mulW 49 (strongTest (sM 65536 (minusW (start w878))) (aP (plusW w976) (sP 1048576
          w993)) (((@strongRuleslog_rules false w62).2).1 (@chainWW @RealTerm.zero w252 w62 w282 (@strongliftLe
          false 1 ((Nat.cast (P.degree + 1) : ℝ)) ((@strongRulesnat_rules (P.degree + 1)).2 w431) w311)))))
          (mulW 3276799 (testEq (minusW (step w974)) (aP (plusW w974) (plusW (start w878))) w605)))) (sumW (sumW
          (mulW 3276799 (testLE (minusW w974) (plusW w991) w804)) (mulW 99 (testLE (minusW (step w984)) (plusW
          w984) (@strongRulescompareLe false false false 0 0 ((Nat.cast P.degree : ℝ)) ((Nat.cast P.degree : ℝ)
          + 1) w493 (endLE (plusW w1074) (minusW (start w1068)) 0 (sumW (testRev (aM (minusW w1074) (minusW
          (step w1074))) (plusW (start w1068)) w500) (testLE (nM (plusW (step w1074))) (Pack.zeroP (Pack.Env.mk
          12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w1068)) (endLE (minusW (start w1091)) w1098 0 (strongTest
          w1098 (plusW (start w1091)) w311) rfl))) rfl))))) (sumW (mulW 99 (testLE (minusW w976) (aP (plusW
          (step w984)) (sP 1 (plusW (step w989)))) (@strongRulescompareLe false false false 0 1 ((Nat.cast
          (P.degree + 1) : ℝ)) ((Nat.cast P.degree : ℝ)) w431 (endLE (plusW (step w1123)) (sM 2 (minusW w1127))
          0 (sumW (testEq (minusW (step w1123)) (aP (plusW w1127) (plusW w1123)) w427) (testLE (minusW w1123)
          (plusW w1127) (@chainWW ((Nat.cast 1 : ℝ)) 1 ((Nat.cast P.degree : ℝ)) w395 (w363.2 w493)))) rfl))))
          (mulW 3276799 (testLE (minusW w989) (plusW (step w974)) w837)))))) rfl)))))))) rfl))

end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
