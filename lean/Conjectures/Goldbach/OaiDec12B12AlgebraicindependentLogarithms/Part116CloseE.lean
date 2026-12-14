import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseD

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

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

variable (P : Config)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))

section
variable (d : P.Addr) (a : d.Arg) (b : Bool)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  exact (Classical.byContradiction (fun hyp0 =>
      let w62 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w75 := @Rules.L false (rexp 1000);
      let w76 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 40);
      let w87 := @Rules.L false 2;
      let w88 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 8);
      let w96 := stack w62 (stack 1000 (stack w75 (stack w76 (stack w87 (stack 1 (stack w88 (@Pack.Slots.nil
          6421600)))))));
      let w151 := step (start w96);
      let w154 := plusW (start w96);
      let w156 := @strongRulesexp_false 1000;
      let w158 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w156.1;
      let w163 := step (step w151);
      let w165 := step (step w163);
      let w167 := @strongRulesone_rule;
      let w177 := @strongRuleslog_two_false.2;
      let w186 := @RealTerm.scale 1000 1;
      let w191 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w201 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 40 rfl).2;
      let w212 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 8 rfl).2;
      let w224 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w156.1 P.large;
      let w267 := stack ((Nat.cast P.B.b : ℝ) ^ 8) (stack (@Rules.L false ((Nat.cast P.B.U : ℝ) * 1)) (stack
          (@Rules.L false ((Nat.cast (card (P.B.I d.i)) : ℝ))) (stack w62 (stack w76 (stack (@Rules.L false
          (rexp ((Nat.cast P.B.b : ℝ) ^ 8))) (stack (@Rules.L false ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          ((Nat.cast P.B.U : ℝ) * 1))) (stack ((Nat.cast P.B.b : ℝ) ^ 40) (stack (@Rules.L false ((Nat.cast
          (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8))) (stack
          (@Rules.L false ((Nat.cast (card P.V) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ) *
          ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8))))
          (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 40))) (stack (@Rules.L false ((Nat.cast P.B.U :
          ℝ))) (stack (@Rules.L false ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 40))) (stack 1
          (@Pack.Slots.nil 290141901559605822666047472)))))))))))))));
      let w362 := step (start w267);
      let w364 := step (step w362);
      let w366 := step (step w364);
      let w368 := step (step w366);
      let w378 := @RealTerm.le ((Nat.cast (card (P.B.I d.i)) : ℝ)) @RealTerm.zero;
      let w380 := @RealTerm.le ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1)) @RealTerm.zero;
      let w385 := ((((@strongRulesmul_rules false ((Nat.cast (card (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.U : ℝ) *
          1)).2).2).2).2;
      let w390 := (@strongRulesnat_rules P.B.U).1;
      let w393 := @Rules.Scale.linear ((Nat.cast P.B.U : ℝ) * 1) ((Nat.cast P.B.U : ℝ)) false 1 0
          (@Rules.Scale.right ((Nat.cast P.B.U : ℝ)) 1 false 1 1 @Rules.Scale.one);
      let w395 := @chainWW @RealTerm.zero ((Nat.cast P.B.U : ℝ)) ((Nat.cast P.B.U : ℝ) * 1) w390 (@RealTerm.eqGe
          ((Nat.cast P.B.U : ℝ) * 1) ((Nat.cast P.B.U : ℝ)) w393);
      let w398 := @RealTerm.le ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast
          P.B.b : ℝ) ^ 8)) @RealTerm.zero;
      let w403 := ((((@strongRulesmul_rules false ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) *
          1)) (rexp ((Nat.cast P.B.b : ℝ) ^ 8))).2).2).2).2;
      let w407 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 8);
      let w409 := @strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) w407.1;
      let w416 := (((((@strongRulesmul_rules false ((Nat.cast (card P.V) : ℝ)) ((Nat.cast (card (P.B.I d.i)) :
          ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8))).2).2).2).2).2;
      let w420 := @strongRulesmul_rules false ((Nat.cast P.B.U : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 40));
      let w425 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 40);
      let w430 := @strongAsymrealNLe ((Nat.cast (card P.V) : ℝ) * ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8))) ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast
          P.B.b : ℝ) ^ 40)) hyp0;
      let w431 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 40))
          ((Nat.cast (card P.V) : ℝ) * ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 8))) (w420.2.2.2.2.1 w390 (@strongRealTermweaken @RealTerm.zero (rexp
          ((Nat.cast P.B.b : ℝ) ^ 40)) w425.1)) w430;
      let w433 := @strongRealTermnotLe ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 8)) @RealTerm.zero (@strongrevLe w398 ((Nat.cast (card P.V) : ℝ) * ((Nat.cast
          (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8)))
          @RealTerm.zero (w416.1 ((@strongRulesnat_rules (card P.V)).1)) w431);
      let w435 := @strongRealTermnotLe ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1))
          @RealTerm.zero (@strongrevLe w380 ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) *
          rexp ((Nat.cast P.B.b : ℝ) ^ 8)) @RealTerm.zero (@skipGuard w380 (@RealTerm.le @RealTerm.zero (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8))) w398 w403.2.2.1 w409) w433);
      let w443 := step (step w368);
      let w445 := step (step w443);
      let w447 := step (step w445);
      let w449 := plusW (step w447);
      let w465 := plusW (start w267);
      let w521 := @RealTerm.le ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero;
      let w526 := (@strongRulesnat_rules (card (P.B.I d.i))).1;
      let w574 := @Monomial.Proof.single ((Nat.cast (card (P.B.I d.i)) : ℝ));
      let w575 := @Monomial.Proof.single (rexp ((Nat.cast P.B.b : ℝ) ^ 8));
      let w579 := @Monomial.Proof.single ((Nat.cast P.B.U : ℝ) * 1);
      let w580 := @Monomial.Proof.left ((Nat.cast P.B.U : ℝ) * 1 * 1);
      let w598 := w420.1 (@strongRealTermnotLe ((Nat.cast P.B.U : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le
          ((Nat.cast P.B.U : ℝ)) @RealTerm.zero) ((Nat.cast (card (P.B.I d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ)
          ^ 8) * (Nat.cast P.B.U : ℝ)) @RealTerm.zero (((((((@strongRulesmul_rules false ((Nat.cast (card (P.B.I
          d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast P.B.U : ℝ))).2).2).2).2).2).1
          ((((((@strongRulesmul_rules false ((Nat.cast (card (P.B.I d.i)) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^
          8))).2).2).2).2).1 w526 w409)) (@strongchainSW @RealTerm.zero ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.B.U : ℝ)) w433 (@RealTerm.eqLe ((Nat.cast (card (P.B.I
          d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast (card (P.B.I
          d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.B.U : ℝ)) (@Monomial.Proof.dist ((Nat.cast
          (card (P.B.I d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast P.B.U : ℝ) * 1) ((Nat.cast P.B.U
          : ℝ)) ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^
          8)) ((Nat.cast (card (P.B.I d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.B.U : ℝ))
          (@Monomial.Proof.join ((Nat.cast (card (P.B.I d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 8) *
          ((Nat.cast P.B.U : ℝ) * 1)) ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) *
          ((Nat.cast P.B.U : ℝ) * 1 * 1))) (@Monomial.Proof.merge ((Nat.cast (card (P.B.I d.i)) : ℝ) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast P.B.U : ℝ) * 1) ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) ((Nat.cast P.B.U : ℝ) * 1 * 1) ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * ((Nat.cast P.B.U : ℝ) * 1 * 1))) (@Monomial.Proof.merge ((Nat.cast
          (card (P.B.I d.i)) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast (card (P.B.I d.i)) : ℝ) * 1)
          (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1) ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ)
          ^ 8) * 1)) w574 w575 (@Monomial.Proof.takeL ((Nat.cast (card (P.B.I d.i)) : ℝ)) 1 (rexp ((Nat.cast
          P.B.b : ℝ) ^ 8) * 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1) (@Monomial.Proof.left (rexp ((Nat.cast
          P.B.b : ℝ) ^ 8) * 1)))) w579 (@Monomial.Proof.takeL ((Nat.cast (card (P.B.I d.i)) : ℝ)) (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * 1) ((Nat.cast P.B.U : ℝ) * 1 * 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 8) *
          ((Nat.cast P.B.U : ℝ) * 1 * 1)) (@Monomial.Proof.takeL (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) 1 ((Nat.cast
          P.B.U : ℝ) * 1 * 1) ((Nat.cast P.B.U : ℝ) * 1 * 1) w580))) (@Monomial.Proof.merge ((Nat.cast (card
          (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1)) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast (card
          (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1 * 1)) (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1) ((Nat.cast
          (card (P.B.I d.i)) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * ((Nat.cast P.B.U : ℝ) * 1 * 1)))
          (@Monomial.Proof.merge ((Nat.cast (card (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.U : ℝ) * 1) ((Nat.cast (card
          (P.B.I d.i)) : ℝ) * 1) ((Nat.cast P.B.U : ℝ) * 1 * 1) ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast
          P.B.U : ℝ) * 1 * 1)) w574 w579 (@Monomial.Proof.takeL ((Nat.cast (card (P.B.I d.i)) : ℝ)) 1 ((Nat.cast
          P.B.U : ℝ) * 1 * 1) ((Nat.cast P.B.U : ℝ) * 1 * 1) w580)) w575 (@Monomial.Proof.takeL ((Nat.cast (card
          (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.U : ℝ) * 1 * 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1) (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * ((Nat.cast P.B.U : ℝ) * 1 * 1)) (@Monomial.Proof.takeR (rexp ((Nat.cast
          P.B.b : ℝ) ^ 8)) ((Nat.cast P.B.U : ℝ) * 1 * 1) 1 ((Nat.cast P.B.U : ℝ) * 1 * 1)
          (@Monomial.Proof.right ((Nat.cast P.B.U : ℝ) * 1 * 1)))))) (@Monomial.Proof.rfl' ((Nat.cast (card
          (P.B.I d.i)) : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.B.U : ℝ))) w393))))) w425.1;
      let w617 := @RealTerm.scale 18446744073709551616 1;
      let w621 := @Rules.L false 1;
      let w636 := stack w87 (stack w621 (stack 1 (stack w88 (@Pack.Slots.nil 322640))));
      let w670 := Pack.Env.mk 322640 (Pack.up 322640 (Pack.up 322640 (Pack.up 322640 (Pack.up 322640 1)))) w636;
      let w672 := step (start w636);
      let w678 := step (step w672);
      let w690 := plusW (step w672);
      let w708 := start (stack w87 (stack 1 (@Pack.Slots.nil 680)));
      let w750 := start (stack w62 (stack 1 (stack w88 (@Pack.Slots.nil 32036))));
      let w754 := step (step w750);
      endW (sumW (sumW (sumW (mulW 1599 (testLE (minusW (step w151)) w154 w158)) (mulW 1599929 (strongTest
          (Pack.zeroM (Pack.Env.mk 6421600 (Pack.up 6421600 (Pack.up 6421600 (Pack.up 6421600 (Pack.up 6421600
          (Pack.up 6421600 (Pack.up 6421600 (Pack.up 6421600 1))))))) w96)) (plusW w165) w167))) (sumW
          (strongTest (sM 100 (minusW (step w163))) (sP 70 (plusW w165)) w177) (mulW 1599 (testRev (minusW w151)
          (plusW (step w151)) w156.2)))) (sumW (sumW (mulW 1599 (testRev (sM 1000 (minusW w165)) (plusW w151)
          w191)) (mulW 49 (testRev (sM 40 (minusW (start w96))) (plusW w163) w201.2.1))) (sumW (mulW 49 (testEq
          (minusW (step w165)) (sP 8 w154) w212.2.1)) (mulW 49 (testLE (minusW w163) (aP (plusW (step w165)) (sP
          2 (plusW (step w163)))) (@strongRulescompareLe false false false 0 2 ((Nat.cast P.B.b : ℝ) ^ 40)
          ((Nat.cast P.B.b : ℝ) ^ 8) (w201.1 w224) (endLE (plusW w368) (sM 4 (minusW (start w267))) 1310718
          (sumW (sumW (sumW (mulW 1310719 (testLE (minusW (step w362)) (plusW w364) (@strongliftLe false
          ((Nat.cast (card (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card (P.B.I d.i)) P.B.b
          (cardI P d.i)) (@strongRealTermnotLe ((Nat.cast (card (P.B.I d.i)) : ℝ)) @RealTerm.zero (@strongrevLe
          w378 ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1)) @RealTerm.zero (@skipGuard w378
          (@RealTerm.le @RealTerm.zero ((Nat.cast P.B.U : ℝ) * 1)) w380 w385.2.2.1 w395) w435))))) (sumW (mulW
          72535475389901455643115519 (strongTest (Pack.zeroM (Pack.Env.mk 290141901559605822666047472 (Pack.up
          290141901559605822666047472 (Pack.up 290141901559605822666047472 (Pack.up 290141901559605822666047472
          (Pack.up 290141901559605822666047472 (Pack.up 290141901559605822666047472 (Pack.up
          290141901559605822666047472 (Pack.up 290141901559605822666047472 (Pack.up 290141901559605822666047472
          (Pack.up 290141901559605822666047472 (Pack.up 290141901559605822666047472 (Pack.up
          290141901559605822666047472 (Pack.up 290141901559605822666047472 (Pack.up 290141901559605822666047472
          (Pack.up 290141901559605822666047472 (Pack.up 290141901559605822666047472 1))))))))))))))) w267)) w449
          w167)) (mulW 1310719 (testRev (minusW w368) (plusW w445) w425.2)))) (sumW (sumW (mulW 65535 (testRev
          (sM 40 (minusW w364)) (plusW (step w364)) w201.2.1)) (mulW 1310719 (testEq (minusW w366) w465
          w407.2))) (sumW (mulW 1310719 (testEq (minusW w362) (plusW (step w445)) (@Rules.compareEq false
          ((Nat.cast P.B.U : ℝ) * 1) ((Nat.cast P.B.U : ℝ)) w393))) (strongTest (sM 65536 (minusW (step w364)))
          (aP (plusW w368) (sP 1048576 w449)) (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 40)).2).1
          ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 40 (@Rules.powEven 20)).1)))))) (sumW (sumW (mulW
          1310719 (testEq (minusW (step w443)) (aP (plusW w443) (plusW (step w368))) (w416.2.2.2.2.2.1 w431)))
          (sumW (mulW 1310719 (testEq (minusW (step w368)) (aP (plusW (step w366)) (plusW w366))
          (w403.2.2.2.2.2.2.1 w433))) (mulW 1310719 (testLE (minusW w443) (plusW w364) (@strongliftLe false
          ((Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V) P.B.b (cardV P))
          (@strongRealTermnotLe ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero (@strongrevLe w521 ((Nat.cast (card
          P.V) : ℝ) * ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b :
          ℝ) ^ 8))) @RealTerm.zero (@skipGuard w521 (@RealTerm.le @RealTerm.zero ((Nat.cast (card (P.B.I d.i)) :
          ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8))) (@RealTerm.le ((Nat.cast (card
          P.V) : ℝ) * ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b :
          ℝ) ^ 8))) @RealTerm.zero) w416.2.1 (w403.1 (w385.1 w526 w395) w409)) w431))))))) (sumW (sumW (mulW
          1310719 (testEq (minusW (step w366)) (aP (plusW (step w362)) (plusW w362)) (w385.2.2.2.2.2.2.1 w435)))
          (mulW 1310719 (strongTest (minusW w447) (plusW (step w443)) (@strongliftLt false ((Nat.cast P.B.U : ℝ)
          * rexp ((Nat.cast P.B.b : ℝ) ^ 40)) ((Nat.cast (card P.V) : ℝ) * ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          ((Nat.cast P.B.U : ℝ) * 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 8))) w430 w598)))) (sumW (mulW 1310719
          (testRev (aM (minusW (step w445)) (minusW w445)) (plusW w447) (w420.2.2.2.2.2.2.2.2.2.2.1 w598)))
          (mulW 3932155 (strongTest (sM 18446744073709551616 (minusW (step w447))) w465 (@strongRealTermnotLe
          ((Nat.cast P.B.b : ℝ) ^ 8) w617 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 8) w617) w88
          (@RealTerm.add w621 (@RealTerm.scale 64 w87)) (@strongRulescompareLe false false false 0 64 ((Nat.cast
          P.B.b : ℝ) ^ 8) 1 (w212.1 w224)) (strongEndLT (aP (plusW w672) (sP 64 (plusW (start w636)))) (minusW
          w678) 9 (sumW (sumW (mulW 9 (testLE (minusW w672) (Pack.zeroP w670) (@RealTerm.eqLe w621
          @RealTerm.zero (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW (start w636))) (sP 7
          w690) (strongEndLT (sP 10 (plusW w708)) (sM 7 (minusW (step w708))) 9 (strongTest (sM 100 (minusW
          w708)) (sP 70 (plusW (step w708))) w177) rfl)))) (sumW (mulW 9 (testLE (sM 8000 (minusW (step w672)))
          (plusW w678) (endLE (sP 8000 (plusW (step w750))) (minusW w754) 0 (sumW (mulW 7 (testLE (sM 1000
          (minusW (step w750))) (plusW w750) (@chainWW w186 w75 w62 (@chainWW w186 1000 w75 (@RealTerm.eqGe 1000
          w186 w191) (@RealTerm.eqGe w75 1000 w156.2)) w158))) (testRev (sM 8 (minusW w750)) (plusW w754)
          w212.2.1)) rfl))) (mulW 79551 (strongTest (Pack.zeroM w670) w690 w167)))) rfl))))))))) rfl)))))))
          rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  exact (Classical.byContradiction (fun hyp0 =>
      let w66 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 8);
      let w79 := @Rules.L false (rexp 1000);
      let w80 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w93 := @Rules.L false 2;
      let w101 := stack w66 (stack 1000 (stack w79 (stack w80 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^
          20)) (stack w93 (stack 1 (@Pack.Slots.nil 1205400)))))));
      let w158 := step (start w101);
      let w161 := step (step w158);
      let w164 := @strongRulesexp_false 1000;
      let w166 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w164.1;
      let w172 := step (step w161);
      let w174 := plusW (step w172);
      let w175 := @strongRulesone_rule;
      let w185 := @strongRuleslog_two_false.2;
      let w195 := @RealTerm.scale 1000 1;
      let w200 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w210 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 20 rfl).2;
      let w220 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 8 rfl).2;
      let w232 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w164.1 P.large;
      let w283 := stack w66 (stack ((Nat.cast P.B.b : ℝ) ^ 8) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ)
          ^ 8))) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) (stack (@Rules.L false ((Nat.cast
          (card P.V) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8)
          * 1))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30000)) (stack w80 (stack (@Rules.L false
          ((Nat.cast P.window : ℝ))) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (@Rules.L
          false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.window : ℝ))) (stack ((Nat.cast P.B.b : ℝ) ^ 20)
          (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 20))) (stack (rexp 1000) (stack (@Rules.Scale.K
          false 3 1) (stack w93 (stack (@Rules.L false (3 * ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b
          : ℝ) ^ 8) * 1)))) (stack 1 (@Pack.Slots.nil 63120774431869136802455175142400))))))))))))))))));
      let w411 := step (start w283);
      let w413 := step (step w411);
      let w415 := step (step w413);
      let w417 := step (step w415);
      let w419 := step (step w417);
      let w421 := step (step w419);
      let w430 := @RealTerm.le ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero;
      let w439 := ((((((@strongRulesmul_rules false ((Nat.cast (card P.V) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)
          * 1)).2).2).2).2).2).2;
      let w441 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 8);
      let w445 := @Rules.Scale.linear (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 8))
          false 1 0 (@Rules.Scale.right (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) 1 false 1 1 @Rules.Scale.one);
      let w455 := stack (3 * ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1))) (stack
          ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) (@Pack.Slots.nil 16));
      let w464 := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) w455;
      let w467 := step (start w455);
      let w471 := @strongRulesmul_rules false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) ((Nat.cast P.window : ℝ));
      let w476 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 30000);
      let w489 := @strongAsymrealNLe (3 * ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)))
          (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.window : ℝ)) hyp0;
      let w497 := @Rules.Scale.left 3 ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) false
          3 1 (@Rules.Scale.nat 3);
      let w501 := strongEndLT (Pack.zeroP w464) (minusW w467) 2 (sumW (strongTest (Pack.zeroM w464) (plusW
          (start w455)) (@strongchainWS @RealTerm.zero (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.window :
          ℝ)) (3 * ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1))) (w471.2.2.2.2.1
          (w476.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 30000 (@Rules.powEven 15000)).1))
          ((@strongRulesnat_rules P.window).1)) w489)) (testEq (minusW (start w455)) (sP 3 (plusW w467))
          (@Rules.Scale.linear (3 * ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)))
          ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) false 3 0 w497))) rfl;
      let w509 := step (step w421);
      let w511 := step (step w509);
      let w513 := step (step w511);
      let w525 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 20);
      let w542 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30000 rfl).2;
      let w625 := w471.1 (w476.2.1 (w542.1 w232)) (@strongchainSW @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^
          20)) ((Nat.cast P.window : ℝ)) w525.1 ((window_bounds P).left));
      let w658 := @RealTerm.scale 18446744073709551616 1;
      let w663 := @Rules.L false 1;
      let w677 := stack w79 (stack w93 (stack w663 (stack 1 (@Pack.Slots.nil 42640))));
      let w710 := Pack.Env.mk 42640 (Pack.up 42640 (Pack.up 42640 (Pack.up 42640 (Pack.up 42640 1)))) w677;
      let w712 := step (start w677);
      let w729 := step (step w712);
      let w748 := start (stack w93 (stack 1 (@Pack.Slots.nil 680)));
      let w759 := strongEndLT (sP 10 (plusW w748)) (sM 7 (minusW (step w748))) 9 (strongTest (sM 100 (minusW
          w748)) (sP 70 (plusW (step w748))) w185) rfl;
      let w768 := @chainWW w195 1000 w79 (@RealTerm.eqGe 1000 w195 w200) (@RealTerm.eqGe w79 1000 w164.2);
      let w781 := @RealTerm.scale 256 (rexp 1000);
      let w797 := stack w66 (stack w79 (stack w93 (stack 1 (@Pack.Slots.nil 320400))));
      let w829 := step (start w797);
      let w837 := step (step w829);
      let w877 := start (stack w66 (stack w80 (stack 1 (@Pack.Slots.nil 32036))));
      let w879 := step (step w877);
      endW (sumW (sumW (sumW (mulW 299 (testLE (minusW (step w158)) (plusW w161) w166)) (mulW 299859 (strongTest
          (Pack.zeroM (Pack.Env.mk 1205400 (Pack.up 1205400 (Pack.up 1205400 (Pack.up 1205400 (Pack.up 1205400
          (Pack.up 1205400 (Pack.up 1205400 (Pack.up 1205400 1))))))) w101)) w174 w175))) (sumW (mulW 1
          (strongTest (sM 100 (minusW w172)) (sP 70 w174) w185)) (mulW 299 (testRev (minusW w158) (plusW (step
          w158)) w164.2)))) (sumW (sumW (mulW 299 (testRev (sM 1000 (minusW (step w172))) (plusW w158) w200))
          (mulW 24 (testRev (sM 20 (minusW w161)) (plusW (step w161)) w210.2.1))) (sumW (mulW 24 (testEq (minusW
          (start w101)) (sP 8 (plusW w161)) w220.2.1)) (mulW 24 (testLE (minusW (step w161)) (aP (plusW (start
          w101)) (sP 8 (plusW w172))) (@strongRulescompareLe false false false 0 8 ((Nat.cast P.B.b : ℝ) ^ 20)
          ((Nat.cast P.B.b : ℝ) ^ 8) (w210.1 w232) (endLE (plusW w421) (sM 256 (minusW w411)) 13107199 (sumW
          (sumW (sumW (sumW (mulW 13107199 (testLE (minusW (step w413)) (plusW w417) (@strongliftLe false
          ((Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V) P.B.b (cardV P))
          (@strongRealTermnotLe ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero (@strongrevLe w430 ((Nat.cast (card
          P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) @RealTerm.zero (@skipGuard w430 (@RealTerm.le
          @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) (@RealTerm.le ((Nat.cast (card P.V) : ℝ) * (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * 1)) @RealTerm.zero) w439.1 (@strongRealTermweaken @RealTerm.zero (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * 1) (@strongchainSW @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * 1) w441.1 (@RealTerm.eqGe (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1) (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8)) w445)))) w501))))) (mulW 15780193607967284198525958748159 (strongTest
          (Pack.zeroM (Pack.Env.mk 63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400
          (Pack.up 63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 (Pack.up 63120774431869136802455175142400 (Pack.up
          63120774431869136802455175142400 1)))))))))))))))))) w283)) (plusW w513) w175))) (sumW (mulW 207871
          (strongTest (sM 100 (minusW w511)) (sP 70 (plusW w513)) w185)) (mulW 13107199 (testRev (minusW w421)
          (plusW (step w421)) w525.2)))) (sumW (sumW (mulW 13107199 (testRev (nM (plusW (step w415))) (plusW
          w419) w476.1)) (mulW 13107199 (testEq (minusW (step w415)) (sP 30000 (plusW w417)) w542.2.1))) (sumW
          (mulW 13107199 (testEq (minusW w413) (plusW (step w411)) (@Rules.compareEq false (rexp ((Nat.cast
          P.B.b : ℝ) ^ 8) * 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) w445))) (sumW (mulW 13107199 (testEq (minusW
          (step w411)) (plusW w411) w441.2)) (mulW 49153638399 (testRev (sM 8 (minusW w417)) (plusW (start
          w283)) w220.2.1)))))) (sumW (sumW (sumW (mulW 51199 (testLE (sM 256 (minusW (step w509))) (sP 406
          (plusW w511)) ((@Rules.Scale.enclose false 3 256 405 406 rfl rfl).2))) (mulW 13107199 (testLE (minusW
          (step w421)) (plusW (step w417)) (@strongliftLe false (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) ((Nat.cast
          P.window : ℝ)) ((window_bounds P).left) w525.1)))) (sumW (mulW 750024 (strongTest (sM 65536 (minusW
          (start w283))) (aP (plusW w411) (sP 1048576 (plusW w513))) (((@strongRuleslog_rules false ((Nat.cast
          P.B.b : ℝ) ^ 8)).2).1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 8 (@Rules.powEven 4)).1))))
          (mulW 13107199 (testRev (aM (minusW w419) (minusW (step w417))) (plusW (step w419))
          (w471.2.2.2.2.2.2.2.2.2.2.1 w625))))) (sumW (sumW (mulW 13107199 (testEq (minusW w415) (aP (plusW
          (step w413)) (plusW w413)) (w439.2.2.2.2.1 w501))) (mulW 13107199 (testEq (minusW (step w511)) (aP
          (plusW w415) (plusW (step w509))) ((@strongRulesScalelift false (3 * ((Nat.cast (card P.V) : ℝ) *
          (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1))) ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8)
          * 1)) false 3 1 w497 rfl).1 w501)))) (sumW (mulW 13107199 (strongTest (minusW (step w419)) (plusW
          (step w511)) (@strongliftLt false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.window : ℝ)) (3 *
          ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * 1))) w489 w625))) (sumW (mulW
          855446009599 (strongTest (sM 18446744073709551616 (minusW w513)) (plusW w509) (@strongRealTermnotLe
          (rexp 1000) w658 (@strongrevLe (@RealTerm.le (rexp 1000) w658) w79 (@RealTerm.add w663
          (@RealTerm.scale 64 w93)) (@strongRulescompareLe false false false 0 64 (rexp 1000) 1 w164.1)
          (strongEndLT (aP (plusW (step w712)) (sP 64 (plusW w712))) (minusW (start w677)) 9 (sumW (sumW (mulW 9
          (testLE (minusW (step w712)) (Pack.zeroP w710) (@RealTerm.eqLe w663 @RealTerm.zero
          (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w712)) (sP 7 (plusW w729)) w759)))
          (sumW (mulW 9 (testLE (sM 1000 (minusW w729)) (plusW (start w677)) w768)) (mulW 9551 (strongTest
          (Pack.zeroM w710) (plusW w729) w175)))) rfl))))) (mulW 3341585974 (strongTest (sM 256 (minusW w509))
          (plusW w411) (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 8) w781 (@strongrevLe (@RealTerm.le
          ((Nat.cast P.B.b : ℝ) ^ 8) w781) w66 (@RealTerm.add w79 (@RealTerm.scale 8 w93))
          (@strongRulescompareLe false false false 0 8 ((Nat.cast P.B.b : ℝ) ^ 8) (rexp 1000) (w220.1 w232))
          (strongEndLT (aP (plusW w829) (sP 8 (plusW (step w829)))) (minusW (start w797)) 9 (sumW (sumW (mulW 9
          (testLE (minusW w829) (sP 1000 (plusW w837)) (@chainWW w79 1000 w195 (@RealTerm.eqLe w79 1000 w164.2)
          (@RealTerm.eqLe 1000 w195 w200)))) (mulW 7 (strongTest (sM 10 (minusW (step w829))) (sP 7 (plusW
          w837)) w759))) (sumW (mulW 9 (testLE (sM 8000 (minusW w837)) (plusW (start w797)) (endLE (sP 8000
          (plusW w879)) (minusW w877) 0 (sumW (mulW 7 (testLE (sM 1000 (minusW w879)) (plusW (step w877))
          (@chainWW w195 w79 w80 w768 w166))) (testRev (sM 8 (minusW (step w877))) (plusW w877) w220.2.1))
          rfl))) (mulW 69943 (strongTest (Pack.zeroM (Pack.Env.mk 320400 (Pack.up 320400 (Pack.up 320400
          (Pack.up 320400 (Pack.up 320400 1)))) w797)) (plusW w837) w175)))) rfl)))))))))) rfl))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp ((P.B.b : ℝ)^25) := by
  have hl (k) : ‖P.baseChart.lo (xy,h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy,h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  exact (Classical.byContradiction (fun hyp0 =>
      let w62 := @Rules.L false (rexp 1000);
      let w63 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 25);
      let w64 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w80 := @Rules.L false 2;
      let w91 := stack 1000 (stack w62 (stack w63 (stack w64 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 21))
          (stack w80 (stack 1 (@Pack.Slots.nil 807400)))))));
      let w146 := step (start w91);
      let w149 := step (step w146);
      let w152 := @strongRulesexp_false 1000;
      let w154 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w152.1;
      let w160 := step (step w149);
      let w162 := plusW (step w160);
      let w163 := @strongRulesone_rule;
      let w173 := @strongRuleslog_two_false.2;
      let w182 := @RealTerm.scale 1000 1;
      let w187 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w207 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 25 rfl).2;
      let w219 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w152.1 P.large;
      let w235 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 8);
      let w257 := stack w235 (stack ((Nat.cast P.B.b : ℝ) ^ 8) (stack (@Rules.L false ((Nat.cast P.window : ℝ)))
          (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 8))) (stack w64 (stack (@Rules.L false (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V) :
          ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast
          P.window : ℝ)))) (stack ((Nat.cast P.B.b : ℝ) ^ 25) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ)
          ^ 25))) (stack ((Nat.cast P.B.b : ℝ) ^ 21) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 21)))
          (stack 1 (@Pack.Slots.nil 77371178668359972370513920)))))))))))));
      let w346 := step (start w257);
      let w348 := step (step w346);
      let w350 := step (step w348);
      let w352 := step (step w350);
      let w354 := plusW (step w352);
      let w356 := step (step w352);
      let w362 := step (step w356);
      let w364 := plusW (step w362);
      let w375 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 25);
      let w383 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 8);
      let w392 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 8 rfl).2;
      let w400 := @strongAsymrealNLe ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast
          P.window : ℝ))) (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) hyp0;
      let w432 := (((((@strongRulesmul_rules false ((Nat.cast (card P.V) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)
          * (Nat.cast P.window : ℝ))).2).2).2).2).2;
      let w439 := @strongchainWS @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) ((Nat.cast (card P.V) : ℝ) *
          (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))) (@strongRealTermweaken @RealTerm.zero
          (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) w375.1) w400;
      let w452 := ((((@strongRulesmul_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((Nat.cast P.window :
          ℝ))).2).2).2).2;
      let w464 := @strongRealTermnotLe (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))
          @RealTerm.zero (@strongrevLe (@RealTerm.le (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))
          @RealTerm.zero) ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window :
          ℝ))) @RealTerm.zero (w432.1 ((@strongRulesnat_rules (card P.V)).1)) w439);
      let w474 := @RealTerm.le ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero;
      let w479 := @strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) w383.1;
      let w509 := @RealTerm.scale 18446744073709551616 1;
      let w513 := @Rules.L false 1;
      let w528 := stack w235 (stack w80 (stack w513 (stack 1 (@Pack.Slots.nil 322640))));
      let w562 := Pack.Env.mk 322640 (Pack.up 322640 (Pack.up 322640 (Pack.up 322640 (Pack.up 322640 1)))) w528;
      let w564 := step (start w528);
      let w581 := step (step w564);
      let w600 := start (stack w80 (stack 1 (@Pack.Slots.nil 680)));
      let w642 := start (stack w235 (stack w64 (stack 1 (@Pack.Slots.nil 32036))));
      let w644 := step (step w642);
      let w675 := @RealTerm.scale 4 ((Nat.cast P.B.b : ℝ) ^ 8);
      let w696 := stack 1000 (stack w235 (stack w62 (stack w63 (stack w64 (stack w80 (stack 1 (@Pack.Slots.nil
          3412600)))))));
      let w743 := step (start w696);
      let w746 := step (step w743);
      let w748 := step (step w746);
      let w754 := plusW (step w746);
      let w759 := plusW (step w748);
      endW (sumW (sumW (sumW (mulW 199 (testLE (minusW w146) (plusW w149) w154)) (mulW 199929 (strongTest
          (Pack.zeroM (Pack.Env.mk 807400 (Pack.up 807400 (Pack.up 807400 (Pack.up 807400 (Pack.up 807400
          (Pack.up 807400 (Pack.up 807400 (Pack.up 807400 1))))))) w91)) w162 w163))) (sumW (strongTest (sM 100
          (minusW w160)) (sP 70 w162) w173) (mulW 199 (testRev (minusW (start w91)) (plusW w146) w152.2))))
          (sumW (sumW (mulW 199 (testRev (sM 1000 (minusW (step w160))) (plusW (start w91)) w187)) (mulW 49
          (testEq (minusW (step w149)) (sP 21 (plusW w149)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ))
          21 rfl).2).2).1)))) (sumW (mulW 49 (testRev (sM 25 (minusW w149)) (plusW (step w146)) w207.2.1)) (mulW
          49 (testLE (minusW (step w146)) (aP (plusW (step w149)) (sP 2 (plusW w160))) (@strongRulescompareLe
          false false false 0 2 ((Nat.cast P.B.b : ℝ) ^ 25) ((Nat.cast P.B.b : ℝ) ^ 21) (w207.1 w219) (endLE
          w354 (sM 4 (minusW (step w356))) 131071 (sumW (sumW (sumW (mulW 19342794667089993084698623 (strongTest
          (Pack.zeroM (Pack.Env.mk 77371178668359972370513920 (Pack.up 77371178668359972370513920 (Pack.up
          77371178668359972370513920 (Pack.up 77371178668359972370513920 (Pack.up 77371178668359972370513920
          (Pack.up 77371178668359972370513920 (Pack.up 77371178668359972370513920 (Pack.up
          77371178668359972370513920 (Pack.up 77371178668359972370513920 (Pack.up 77371178668359972370513920
          (Pack.up 77371178668359972370513920 (Pack.up 77371178668359972370513920 (Pack.up
          77371178668359972370513920 (Pack.up 77371178668359972370513920 1))))))))))))) w257)) w364 w163)) (sumW
          (mulW 524287 (testEq (minusW w362) (plusW (step w356)) ((@strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^
          21)).2))) (mulW 524287 (testRev (minusW (step w352)) (plusW w356) w375.2)))) (sumW (mulW 524287
          (testEq (minusW w348) (plusW w346) w383.2)) (sumW (mulW 65535 (testRev (sM 8 (minusW (step w348)))
          (plusW (start w257)) w392.2.1)) (mulW 524287 (strongTest (minusW w356) (plusW w352) (@strongliftLt
          false (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) ((Nat.cast (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8)
          * (Nat.cast P.window : ℝ))) w400 w375.1)))))) (sumW (sumW (strongTest (sM 65536 (minusW (start w257)))
          (aP (plusW w346) (sP 1048576 w364)) (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 8)).2).1
          ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 8 (@Rules.powEven 4)).1))) (sumW (mulW 524287
          (testEq (minusW w352) (aP (plusW (step w350)) (plusW w350)) (w432.2.2.2.2.2.1 w439))) (mulW 524287
          (testEq (minusW w350) (aP (plusW w348) (plusW (step w346))) (w452.2.2.2.2.2.2.1 w464))))) (sumW (sumW
          (mulW 524287 (testLE (minusW (step w350)) (plusW (step w348)) (@strongliftLe false ((Nat.cast (card
          P.V) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V) P.B.b (cardV P)) (@strongRealTermnotLe
          ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero (@strongrevLe w474 ((Nat.cast (card P.V) : ℝ) * (rexp
          ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))) @RealTerm.zero (@skipGuard w474 (@RealTerm.le
          @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))) (@RealTerm.le ((Nat.cast
          (card P.V) : ℝ) * (rexp ((Nat.cast P.B.b : ℝ) ^ 8) * (Nat.cast P.window : ℝ))) @RealTerm.zero)
          w432.2.1 (w452.1 w479 ((@strongRulesnat_rules P.window).1))) w439))))) (mulW 524287 (testLE (minusW
          (step w346)) (plusW w362) (@strongliftLe false ((Nat.cast P.window : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^
          21)) ((window_bounds P).right) (@strongRealTermnotLe ((Nat.cast P.window : ℝ)) @RealTerm.zero
          (@strongrevLe (@RealTerm.le ((Nat.cast P.window : ℝ)) @RealTerm.zero) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)
          * (Nat.cast P.window : ℝ)) @RealTerm.zero (w452.2.1 w479) w464)))))) (sumW (mulW 1048574 (strongTest
          (sM 18446744073709551616 (minusW (step w362))) (plusW w346) (@strongRealTermnotLe ((Nat.cast P.B.b :
          ℝ) ^ 8) w509 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 8) w509) w235 (@RealTerm.add w513
          (@RealTerm.scale 64 w80)) (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 8) 1
          (w392.1 w219)) (strongEndLT (aP (plusW (step w564)) (sP 64 (plusW w564))) (minusW (start w528)) 9
          (sumW (sumW (mulW 9 (testLE (minusW (step w564)) (Pack.zeroP w562) (@RealTerm.eqLe w513 @RealTerm.zero
          (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w564)) (sP 7 (plusW w581))
          (strongEndLT (sP 10 (plusW w600)) (sM 7 (minusW (step w600))) 9 (strongTest (sM 100 (minusW w600)) (sP
          70 (plusW (step w600))) w173) rfl)))) (sumW (mulW 9 (testLE (sM 8000 (minusW w581)) (plusW (start
          w528)) (endLE (sP 8000 (plusW w644)) (minusW w642) 0 (sumW (mulW 7 (testLE (sM 1000 (minusW w644))
          (plusW (step w642)) (@chainWW w182 w62 w64 (@chainWW w182 1000 w62 (@RealTerm.eqGe 1000 w182 w187)
          (@RealTerm.eqGe w62 1000 w152.2)) w154))) (testRev (sM 8 (minusW (step w642))) (plusW w642) w392.2.1))
          rfl))) (mulW 79551 (strongTest (Pack.zeroM w562) (plusW w581) w163)))) rfl))))) (mulW 393215
          (strongTest (sM 4 (minusW w346)) w354 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 25) w675
          (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 25) w675) w63 (@RealTerm.add w235 (@RealTerm.scale
          2 w80)) (@strongRulescompareLe false false false 0 2 ((Nat.cast P.B.b : ℝ) ^ 25) ((Nat.cast P.B.b : ℝ)
          ^ 8) (w207.1 w219)) (strongEndLT (aP (plusW w743) (sP 2 (plusW w748))) (minusW w746) 49 (sumW (sumW
          (mulW 849 (testLE (minusW (step w743)) w754 w154)) (sumW (mulW 849929 (strongTest (Pack.zeroM
          (Pack.Env.mk 3412600 (Pack.up 3412600 (Pack.up 3412600 (Pack.up 3412600 (Pack.up 3412600 (Pack.up
          3412600 (Pack.up 3412600 (Pack.up 3412600 1))))))) w696)) w759 w163)) (strongTest (sM 100 (minusW
          w748)) (sP 70 w759) w173))) (sumW (sumW (mulW 849 (testRev (minusW (start w696)) (plusW (step w743))
          w152.2)) (mulW 849 (testRev (sM 1000 (minusW (step w748))) (plusW (start w696)) w187))) (sumW (mulW 49
          (testRev (sM 25 (minusW (step w746))) (plusW w746) w207.2.1)) (mulW 49 (testEq (minusW w743) (sP 8
          w754) w392.2.1))))) rfl))))))))) rfl))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp ((P.B.b : ℝ)^25) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    exact (Classical.byContradiction (fun hyp0 =>
        let w33 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 25);
        let w46 := @Rules.L false (rexp 1000);
        let w47 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w66 := stack w33 (stack 1000 (stack w46 (stack (@Rules.L false w47) (stack (@Rules.L false
            ((Nat.cast P.s.d : ℝ))) (stack (@Rules.L false ((Nat.cast P.s.d : ℝ) * Rules.L false (Nat.cast P.B.b
            : ℝ))) (stack w47 (stack 1 (@Pack.Slots.nil 6311637080))))))));
        let w129 := step (start w66);
        let w131 := step (step w129);
        let w135 := step (step w131);
        let w137 := plusW (step w135);
        let w138 := step (step w135);
        let w150 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let w161 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w150;
        let w168 := step (start w150);
        let w170 := @strongRulesone_rule;
        let w173 := @RealTerm.scale 1000 1;
        let w178 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w182 := @strongRulesexp_false 1000;
        let w184 := @RealTerm.eqGe w46 1000 w182.2;
        let w188 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w182.1;
        let w212 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 25 rfl;
        let w238 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ P.s.d);
        let w239 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 25));
        let w242 := w212.1 ((@strongRulesnat_rules P.B.b).1);
        let w243 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 25);
        let w245 := @RealTerm.eqGe w239 ((Nat.cast P.B.b : ℝ) ^ 25) w243.2;
        let w248 := @strongAsymrealNLe ((Nat.cast P.B.b : ℝ) ^ P.s.d) (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) hyp0;
        let w250 := @strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) ((Nat.cast P.B.b : ℝ) ^ P.s.d) w248
            w243.1;
        let w254 := ((@strongRulespow_rules false ((Nat.cast P.B.b : ℝ)) P.s.d).2).2;
        let w272 := stack ((Nat.cast P.B.b : ℝ) ^ P.s.d) (stack 1 (@Pack.Slots.nil 429221847498756));
        let w286 := step (start w272);
        let w319 := start (stack w239 (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 25)) (stack 1 (@Pack.Slots.nil
            429221851955204))));
        let w321 := step (step w319);
        let w354 := start (stack w33 (stack ((Nat.cast P.B.b : ℝ) ^ 25) (stack 1 (@Pack.Slots.nil
            6553862148))));
        let w356 := step (step w354);
        let w388 := start (stack w33 (stack w47 (stack 1 (@Pack.Slots.nil 100104))));
        let w390 := step (step w388);
        let w480 := start (stack ((Nat.cast P.s.d : ℝ) * Rules.L false (Nat.cast P.B.b : ℝ)) (stack w238 (stack
            ((Nat.cast P.B.b : ℝ) ^ 25) (stack w239 (@Pack.Slots.nil 16)))));
        let w482 := step (step w480);
        endW (sumW (sumW (sumW (strongTest (sM 65536 (minusW w131)) (aP w137 (sP 1048576 (plusW w138)))
            (((@strongRuleslog_rules false w47).2).1 (@strongRealTermweaken @RealTerm.zero w47 (@strongchainSW
            @RealTerm.zero w46 w47 (@strongchainSW @RealTerm.zero 1000 w46 (strongEndLT (Pack.zeroP w161)
            (minusW (start w150)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w161) (plusW w168) w170)) (testRev
            (sM 1000 (minusW w168)) (plusW (start w150)) w178)) rfl) w184) w188)))) (mulW 1571814423 (strongTest
            (Pack.zeroM (Pack.Env.mk 6311637080 (Pack.up 6311637080 (Pack.up 6311637080 (Pack.up 6311637080
            (Pack.up 6311637080 (Pack.up 6311637080 (Pack.up 6311637080 (Pack.up 6311637080 (Pack.up 6311637080
            1)))))))) w66)) (plusW w138) w170))) (sumW (mulW 1572862 (testRev (minusW w129) (plusW (step w129))
            w182.2)) (mulW 1572862 (testRev (sM 1000 (minusW w138)) (plusW w129) w178)))) (sumW (sumW (mulW
            65535 (testRev (sM 25 (minusW (step w135))) (plusW (start w66)) w212.2.2.1)) (mulW 1572862 (testLE
            (minusW (step w129)) w137 w188))) (sumW (mulW 65535 (testEq (minusW w135) (aP (plusW (step w131))
            (plusW w131)) ((((((((((((@strongRulesmul_rules false ((Nat.cast P.s.d : ℝ))
            w47).2).2).2).2).2).2).2).2).2).2).1 (@strongchainSW @RealTerm.zero w238 ((Nat.cast P.s.d : ℝ) *
            Rules.L false (Nat.cast P.B.b : ℝ)) (@strongchainWS @RealTerm.zero w239 w238 (@chainWW
            @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 25) w239 w242 w245) w250) (@RealTerm.eqLe w238 ((Nat.cast
            P.s.d : ℝ) * Rules.L false (Nat.cast P.B.b : ℝ)) w254.1))))) (sumW (mulW 65535 (testLE (minusW (step
            w131)) w137 (@strongliftLe false ((Nat.cast P.s.d : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.s.d
            P.B.b P.s.d_le) (@strongRealTermnotLe ((Nat.cast P.s.d : ℝ)) @RealTerm.zero (@strongrevEq
            (@RealTerm.le ((Nat.cast P.s.d : ℝ)) @RealTerm.zero) ((Nat.cast P.B.b : ℝ) ^ P.s.d) 1 w254.2.1
            (strongEndLT (plusW w286) (minusW (start w272)) 0 (sumW (strongTest (sM 107305461874688 (minusW
            w286)) (plusW (start w272)) (@strongchainSW (@RealTerm.scale 107305461874688 1) (rexp ((Nat.cast
            P.B.b : ℝ) ^ 25)) ((Nat.cast P.B.b : ℝ) ^ P.s.d) (strongEndLT (sP 107305461874688 (plusW w321))
            (minusW (step w319)) 0 (sumW (mulW 65535 (strongTest (sM 1637351424 (minusW w321)) (plusW w319)
            (@strongchainSW (@RealTerm.scale 1637351424 1) ((Nat.cast P.B.b : ℝ) ^ 25) w239 (strongEndLT (sP
            1637351424 (plusW w356)) (minusW (step w354)) 0 (sumW (mulW 65535 (testLE (sM 25000 (minusW w356))
            (plusW w354) (endLE (sP 25000 (plusW w390)) (minusW w388) 0 (sumW (mulW 24 (testLE (sM 1000 (minusW
            w390)) (plusW (step w388)) (@chainWW w173 w46 w47 (@chainWW w173 1000 w46 (@RealTerm.eqGe 1000 w173
            w178) w184) w188))) (testRev (sM 25 (minusW (step w388))) (plusW w388) w212.2.2.1)) rfl)))
            (strongTest (sM 65536 (minusW w354)) (aP (plusW (step w354)) (sP 1048576 (plusW w356)))
            (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 25)).2).1 w242))) rfl) w245))) (strongTest
            (sM 65536 (minusW w319)) (aP (plusW (step w319)) (sP 1048576 (plusW w321))) (((@strongRuleslog_rules
            false (rexp ((Nat.cast P.B.b : ℝ) ^ 25))).2).1 (@strongRealTermweaken @RealTerm.zero (rexp
            ((Nat.cast P.B.b : ℝ) ^ 25)) w243.1)))) rfl) (@strongRealTermweaken (rexp ((Nat.cast P.B.b : ℝ) ^
            25)) ((Nat.cast P.B.b : ℝ) ^ P.s.d) w248))) (mulW 107305461874686 (strongTest (Pack.zeroM
            (Pack.Env.mk 429221847498756 (Pack.up 429221847498756 (Pack.up 429221847498756 1)) w272)) (plusW
            w286) w170))) rfl)))))) (mulW 65535 (testLE (minusW (start w66)) (plusW w135) (@strongRulescompareLe
            false false false 0 0 ((Nat.cast P.B.b : ℝ) ^ 25) ((Nat.cast P.s.d : ℝ) * Rules.L false (Nat.cast
            P.B.b : ℝ)) (w212.2.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w182.1
            P.large)) (endLE (plusW w482) (minusW w480) 0 (sumW (testRev (minusW w482) (plusW (step w482))
            w243.2) (sumW (testEq (minusW (step w480)) (plusW w480) w254.1) (strongTest (minusW (step w482))
            (plusW (step w480)) w250))) rfl)))))))) rfl))
  · rw [norm_zero]; exact exp_nonneg _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp ((P.B.b : ℝ)^25)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp ((P.B.b : ℝ)^30) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    exact (Classical.byContradiction (fun hyp0 =>
        let w71 := @Rules.L false (rexp 1000);
        let w72 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w73 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30);
        let w84 := @Rules.L false 2;
        let w94 := stack 1000 (stack w71 (stack w72 (stack w73 (stack w84 (stack 1 (@Pack.Slots.nil
            5818200))))));
        let w143 := step (start w94);
        let w146 := plusW (step w143);
        let w148 := @strongRulesexp_false 1000;
        let w150 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w148.1;
        let w155 := step (step w143);
        let w157 := step (step w155);
        let w159 := @strongRulesone_rule;
        let w168 := @strongRuleslog_two_false.2;
        let w177 := @RealTerm.scale 1000 1;
        let w182 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w193 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30 rfl).2;
        let w204 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w148.1 P.large;
        let w234 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 25);
        let w253 := stack (@Rules.L false (rexp (Nat.cast P.B.b : ℝ))) (stack (@Rules.L false (rexp (Nat.cast
            P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ)))
            (stack w72 (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp
            ((Nat.cast P.B.b : ℝ) ^ 25)))) (stack ((Nat.cast P.B.b : ℝ) ^ 30) (stack (@Rules.L false ((Nat.cast
            P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^
            25))))) (stack (@Rules.L false ((Nat.cast (card (P.B.I d.i)) : ℝ))) (stack (@Rules.L false
            ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp
            (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25)))))) (stack (@Rules.L false (rexp ((Nat.cast
            P.B.b : ℝ) ^ 30))) (stack (@Rules.L false ((Nat.cast P.B.U : ℝ))) (stack (@Rules.L false ((Nat.cast
            P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30))) (stack ((Nat.cast P.B.b : ℝ)) (stack w234 (stack
            ((Nat.cast P.B.b : ℝ) ^ 25) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 25))) (stack 1
            (@Pack.Slots.nil 120892508174486622691655680)))))))))))))))));
        let w362 := step (start w253);
        let w364 := step (step w362);
        let w366 := step (step w364);
        let w370 := step (step w366);
        let w372 := step (step w370);
        let w374 := step (step w372);
        let w380 := step (step w374);
        let w382 := step (step w380);
        let w384 := plusW (step w382);
        let w389 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 30);
        let w396 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ));
        let w401 := plusW (step w380);
        let w402 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 25);
        let w412 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 25 rfl;
        let w423 := @strongRulesmul_rules false (rexp (Nat.cast P.B.b : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 25));
        let w436 := w423.1 w396.1 w402.1;
        let w465 := (((((@strongRulesmul_rules false ((Nat.cast (card (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.U : ℝ) *
            ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^
            25))))).2).2).2).2).2;
        let w471 := @strongRulesmul_rules false ((Nat.cast P.B.U : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 30));
        let w477 := (@strongRulesnat_rules P.B.U).1;
        let w482 := @strongAsymrealNLe ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast
            (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) ((Nat.cast P.B.U
            : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)) hyp0;
        let w483 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30))
            ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp
            (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) (w471.2.2.2.2.1 w477
            (@strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 30)) w389.1)) w482;
        let w499 := ((((@strongRulesmul_rules false ((Nat.cast (card P.V) : ℝ)) (rexp (Nat.cast P.B.b : ℝ) *
            rexp ((Nat.cast P.B.b : ℝ) ^ 25))).2).2).2).2;
        let w506 := @RealTerm.le ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b
            : ℝ) ^ 25))) @RealTerm.zero;
        let w512 := (((((@strongRulesmul_rules false ((Nat.cast P.B.U : ℝ)) ((Nat.cast (card P.V) : ℝ) * (rexp
            (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25)))).2).2).2).2).2;
        let w514 := @RealTerm.le ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ)
            * rexp ((Nat.cast P.B.b : ℝ) ^ 25)))) @RealTerm.zero;
        let w519 := @strongRealTermnotLe ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast
            P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25)))) @RealTerm.zero (@strongrevLe w514 ((Nat.cast (card
            (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ)
            * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) @RealTerm.zero (w465.1 ((@strongRulesnat_rules (card (P.B.I
            d.i))).1)) w483);
        let w521 := @strongRealTermnotLe ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp
            ((Nat.cast P.B.b : ℝ) ^ 25))) @RealTerm.zero (@strongrevLe w506 ((Nat.cast P.B.U : ℝ) * ((Nat.cast
            (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25)))) @RealTerm.zero
            (w512.1 w477) w519);
        let w529 := @RealTerm.le ((Nat.cast (card (P.B.I d.i)) : ℝ)) @RealTerm.zero;
        let w544 := @RealTerm.le ((Nat.cast (card P.V) : ℝ)) @RealTerm.zero;
        let w547 := @strongRealTermweaken @RealTerm.zero (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ)
            ^ 25)) w436;
        let w565 := @RealTerm.le ((Nat.cast P.B.U : ℝ)) @RealTerm.zero;
        let w575 := w471.1 (@strongRealTermnotLe ((Nat.cast P.B.U : ℝ)) @RealTerm.zero (@strongrevLe w565
            ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast
            P.B.b : ℝ) ^ 25)))) @RealTerm.zero (@skipGuard w565 (@RealTerm.le @RealTerm.zero ((Nat.cast (card
            P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25)))) w514 w512.2.1 (w499.1
            ((@strongRulesnat_rules (card P.V)).1) w547)) w519)) w389.1;
        let w599 := @RealTerm.scale 18446744073709551616 1;
        let w603 := @Rules.L false 1;
        let w618 := stack w84 (stack w234 (stack w603 (stack 1 (@Pack.Slots.nil 1002640))));
        let w652 := Pack.Env.mk 1002640 (Pack.up 1002640 (Pack.up 1002640 (Pack.up 1002640 (Pack.up 1002640
            1)))) w618;
        let w654 := step (start w618);
        let w671 := step (step w654);
        let w690 := start (stack w84 (stack 1 (@Pack.Slots.nil 680)));
        let w733 := start (stack w72 (stack w234 (stack 1 (@Pack.Slots.nil 100104))));
        let w735 := step (step w733);
        let w766 := @RealTerm.scale 4 ((Nat.cast P.B.b : ℝ) ^ 25);
        let w787 := stack 1000 (stack w71 (stack w72 (stack w73 (stack w84 (stack w234 (stack 1 (@Pack.Slots.nil
            1008800)))))));
        let w834 := step (start w787);
        let w836 := step (step w834);
        let w838 := step (step w836);
        let w845 := plusW (step w834);
        let w850 := plusW (step w838);
        endW (sumW (sumW (mulW 1449 (testLE (minusW w143) w146 w150)) (sumW (mulW 1449929 (strongTest
            (Pack.zeroM (Pack.Env.mk 5818200 (Pack.up 5818200 (Pack.up 5818200 (Pack.up 5818200 (Pack.up 5818200
            (Pack.up 5818200 (Pack.up 5818200 1)))))) w94)) (plusW w157) w159)) (strongTest (sM 100 (minusW
            (step w155))) (sP 70 (plusW w157)) w168))) (sumW (sumW (mulW 1449 (testRev (minusW (start w94))
            (plusW w143) w148.2)) (mulW 1449 (testRev (sM 1000 (minusW w157)) (plusW (start w94)) w182))) (sumW
            (mulW 49 (testRev (sM 30 (minusW (step w143))) (plusW w155) w193.2.1)) (mulW 49 (testLE (minusW
            w155) (aP w146 (sP 2 (plusW (step w155)))) (@strongRulescompareLe false false false 0 2 ((Nat.cast
            P.B.b : ℝ) ^ 30) ((Nat.cast P.B.b : ℝ)) (w193.1 w204) (endLE (plusW w366) (sM 4 (minusW (step
            w374))) 204799 (sumW (sumW (sumW (sumW (mulW 30223127043621655657054207 (strongTest (Pack.zeroM
            (Pack.Env.mk 120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 (Pack.up
            120892508174486622691655680 (Pack.up 120892508174486622691655680 1))))))))))))))))) w253)) w384
            w159)) (mulW 819199 (testRev (minusW w366) (plusW w372) w389.2))) (sumW (mulW 819199 (testEq (minusW
            (start w253)) (plusW (step w374)) w396.2)) (mulW 819199 (testEq (minusW w382) w401 w402.2)))) (sumW
            (sumW (mulW 65535 (testRev (sM 25 (minusW w364)) (plusW w380) w412.2.2.1)) (mulW 819199 (testEq
            (minusW w362) (aP (plusW (start w253)) (plusW w382)) (w423.2.2.2.2.2.2.2.2.2.2.1 w436)))) (sumW
            (strongTest (sM 65536 (minusW w380)) (aP w401 (sP 1048576 w384)) (((@strongRuleslog_rules false
            ((Nat.cast P.B.b : ℝ) ^ 25)).2).1 (w412.1 ((@strongRulesnat_rules P.B.b).1)))) (mulW 819199 (testEq
            (minusW (step w370)) (aP (plusW w370) (plusW (step w366))) (w465.2.2.2.2.2.1 w483)))))) (sumW (sumW
            (sumW (mulW 819199 (testEq (minusW (step w364)) (aP (plusW (step w362)) (plusW w362))
            (w499.2.2.2.2.2.2.1 w521))) (mulW 819199 (testLE (minusW w370) (plusW w364) (@strongliftLe false
            ((Nat.cast (card (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card (P.B.I d.i)) P.B.b
            (cardI P d.i)) (@strongRealTermnotLe ((Nat.cast (card (P.B.I d.i)) : ℝ)) @RealTerm.zero
            (@strongrevLe w529 ((Nat.cast (card (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card
            P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) @RealTerm.zero
            (@skipGuard w529 (@RealTerm.le @RealTerm.zero ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) *
            (rexp (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) (@RealTerm.le ((Nat.cast (card
            (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ)
            * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) @RealTerm.zero) w465.2.1 (@strongRealTermweaken
            @RealTerm.zero ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) *
            rexp ((Nat.cast P.B.b : ℝ) ^ 25)))) w519)) w483)))))) (sumW (mulW 819199 (testLE (minusW (step
            w362)) (plusW w364) (@strongliftLe false ((Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.b : ℝ))
            (@Asym.natLe (card P.V) P.B.b (cardV P)) (@strongRealTermnotLe ((Nat.cast (card P.V) : ℝ))
            @RealTerm.zero (@strongrevLe w544 ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * rexp
            ((Nat.cast P.B.b : ℝ) ^ 25))) @RealTerm.zero (@skipGuard w544 (@RealTerm.le @RealTerm.zero (rexp
            (Nat.cast P.B.b : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 25))) w506 w499.2.2.1 w547) w521))))) (mulW
            819199 (testRev (aM (minusW (step w372)) (minusW w372)) (plusW w374) (w471.2.2.2.2.2.2.2.2.2.2.1
            w575))))) (sumW (sumW (mulW 819199 (testEq (minusW (step w366)) (aP (plusW (step w372)) (plusW (step
            w364))) (w512.2.2.2.2.2.1 w519))) (mulW 819199 (strongTest (minusW w374) (plusW (step w370))
            (@strongliftLt false ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)) ((Nat.cast (card
            (P.B.I d.i)) : ℝ) * ((Nat.cast P.B.U : ℝ) * ((Nat.cast (card P.V) : ℝ) * (rexp (Nat.cast P.B.b : ℝ)
            * rexp ((Nat.cast P.B.b : ℝ) ^ 25))))) w482 w575)))) (sumW (mulW 1638398 (strongTest (sM
            18446744073709551616 (minusW (step w382))) w401 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 25)
            w599 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 25) w599) w234 (@RealTerm.add w603
            (@RealTerm.scale 64 w84)) (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 25)
            1 (w412.2.1 w204)) (strongEndLT (aP (plusW (step w654)) (sP 64 (plusW (start w618)))) (minusW w654)
            9 (sumW (sumW (mulW 9 (testLE (minusW (step w654)) (Pack.zeroP w652) (@RealTerm.eqLe w603
            @RealTerm.zero (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW (start w618))) (sP
            7 (plusW w671)) (strongEndLT (sP 10 (plusW w690)) (sM 7 (minusW (step w690))) 9 (strongTest (sM 100
            (minusW w690)) (sP 70 (plusW (step w690))) w168) rfl)))) (sumW (mulW 9 (testLE (sM 25000 (minusW
            w671)) (plusW w654) (endLE (sP 25000 (plusW w735)) (minusW (step w733)) 0 (sumW (mulW 24 (testLE (sM
            1000 (minusW w735)) (plusW w733) (@chainWW w177 w71 w72 (@chainWW w177 1000 w71 (@RealTerm.eqGe 1000
            w177 w182) (@RealTerm.eqGe w71 1000 w148.2)) w150))) (testRev (sM 25 (minusW w733)) (plusW (step
            w733)) w412.2.2.1)) rfl))) (mulW 249551 (strongTest (Pack.zeroM w652) (plusW w671) w159)))) rfl)))))
            (mulW 614399 (strongTest (sM 4 (minusW (step w380))) (plusW w366) (@strongRealTermnotLe ((Nat.cast
            P.B.b : ℝ) ^ 30) w766 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 30) w766) w73
            (@RealTerm.add w234 (@RealTerm.scale 2 w84)) (@strongRulescompareLe false false false 0 2 ((Nat.cast
            P.B.b : ℝ) ^ 30) ((Nat.cast P.B.b : ℝ) ^ 25) (w193.1 w204)) (strongEndLT (aP (plusW w838) (sP 2
            (plusW (step w836)))) (minusW w836) 49 (sumW (sumW (mulW 249 (testLE (minusW w834) w845 w150)) (sumW
            (mulW 249929 (strongTest (Pack.zeroM (Pack.Env.mk 1008800 (Pack.up 1008800 (Pack.up 1008800 (Pack.up
            1008800 (Pack.up 1008800 (Pack.up 1008800 (Pack.up 1008800 (Pack.up 1008800 1))))))) w787)) w850
            w159)) (strongTest (sM 100 (minusW (step w836))) (sP 70 w850) w168))) (sumW (sumW (mulW 249 (testRev
            (minusW (start w787)) (plusW w834) w148.2)) (mulW 249 (testRev (sM 1000 (minusW (step w838))) (plusW
            (start w787)) w182))) (sumW (mulW 49 (testRev (sM 30 (minusW (step w834))) (plusW w836) w193.2.1))
            (mulW 49 (testEq (minusW w838) (sP 25 w845) w412.2.2.1))))) rfl))))))))) rfl))))))) rfl))
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  exact (Classical.byContradiction (fun hyp0 =>
      let w49 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w62 := @Rules.L false (rexp 1000);
      let w63 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 40);
      let w74 := @Rules.L false 2;
      let w84 := stack w49 (stack 1000 (stack w62 (stack w63 (stack w74 (stack 1 (@Pack.Slots.nil 7824200))))));
      let w133 := step (start w84);
      let w136 := plusW (start w84);
      let w138 := @strongRulesexp_false 1000;
      let w140 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w138.1;
      let w145 := step (step w133);
      let w147 := step (step w145);
      let w149 := @strongRulesone_rule;
      let w158 := @strongRuleslog_two_false.2;
      let w167 := @RealTerm.scale 1000 1;
      let w172 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w183 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 40 rfl).2;
      let w194 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w138.1 P.large;
      let w212 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30);
      let w237 := stack w212 (stack ((Nat.cast P.B.b : ℝ) ^ 30) (stack (@Rules.L false (rexp ((Nat.cast P.B.b :
          ℝ) ^ 30))) (stack w49 (stack (@Rules.L false ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^
          30))) (stack (@Rules.L false (rexp (Nat.cast P.B.b : ℝ))) (stack ((Nat.cast P.B.b : ℝ) ^ 40) (stack
          (@Rules.L false (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^
          30)))) (stack (@Rules.L false ((Nat.cast (card (P.B.I d.i)) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (card (P.B.I d.i)) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b :
          ℝ) ^ 30))))) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 40))) (stack (@Rules.L false
          ((Nat.cast P.B.U : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^
          40))) (stack ((Nat.cast P.B.b : ℝ)) (stack 1 (@Pack.Slots.nil
          290142122920534707209502720)))))))))))))));
      let w335 := step (start w237);
      let w337 := step (step w335);
      let w339 := step (step w337);
      let w341 := plusW (step w339);
      let w343 := step (step w339);
      let w345 := step (step w343);
      let w347 := step (step w345);
      let w349 := step (step w347);
      let w355 := plusW (step w349);
      let w360 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 40);
      let w366 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ));
      let w374 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 30);
      let w383 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30 rfl).2;
      let w414 := (((((@strongRulesmul_rules false ((Nat.cast (card (P.B.I d.i)) : ℝ)) (rexp (Nat.cast P.B.b :
          ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)))).2).2).2).2).2;
      let w420 := @strongRulesmul_rules false ((Nat.cast P.B.U : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 40));
      let w426 := (@strongRulesnat_rules P.B.U).1;
      let w431 := @strongAsymrealNLe ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) *
          ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)))) ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast
          P.B.b : ℝ) ^ 40)) hyp0;
      let w432 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 40))
          ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 30)))) (w420.2.2.2.2.1 w426 (@strongRealTermweaken @RealTerm.zero (rexp
          ((Nat.cast P.B.b : ℝ) ^ 40)) w360.1)) w431;
      let w448 := ((((@strongRulesmul_rules false (rexp (Nat.cast P.B.b : ℝ)) ((Nat.cast P.B.U : ℝ) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 30))).2).2).2).2;
      let w460 := @strongRealTermnotLe (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast
          P.B.b : ℝ) ^ 30))) @RealTerm.zero (@strongrevLe (@RealTerm.le (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast
          P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30))) @RealTerm.zero) ((Nat.cast (card (P.B.I d.i)) : ℝ) *
          (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30))))
          @RealTerm.zero (w414.1 ((@strongRulesnat_rules (card (P.B.I d.i))).1)) w432);
      let w468 := @RealTerm.le ((Nat.cast (card (P.B.I d.i)) : ℝ)) @RealTerm.zero;
      let w473 := @strongRealTermweaken @RealTerm.zero (rexp (Nat.cast P.B.b : ℝ)) w366.1;
      let w478 := ((((@strongRulesmul_rules false ((Nat.cast P.B.U : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^
          30))).2).2).2).2;
      let w480 := @strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 30)) w374.1;
      let w500 := @RealTerm.le ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)) @RealTerm.zero;
      let w503 := @strongRealTermnotLe ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)) @RealTerm.zero
          (@strongrevLe w500 (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^
          30))) @RealTerm.zero (w448.2.1 w473) w460);
      let w520 := @RealTerm.le ((Nat.cast P.B.U : ℝ)) @RealTerm.zero;
      let w526 := w420.1 (@strongRealTermnotLe ((Nat.cast P.B.U : ℝ)) @RealTerm.zero (@strongrevLe w520
          ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)) @RealTerm.zero (@skipGuard w520
          (@RealTerm.le @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 30))) w500 w478.2.2.1 w480) w503)) w360.1;
      let w536 := @RealTerm.scale 18446744073709551616 1;
      let w540 := @Rules.L false 1;
      let w555 := stack w212 (stack w74 (stack w540 (stack 1 (@Pack.Slots.nil 1202640))));
      let w589 := Pack.Env.mk 1202640 (Pack.up 1202640 (Pack.up 1202640 (Pack.up 1202640 (Pack.up 1202640 1))))
          w555;
      let w591 := step (start w555);
      let w608 := step (step w591);
      let w627 := start (stack w74 (stack 1 (@Pack.Slots.nil 680)));
      let w670 := start (stack w212 (stack w49 (stack 1 (@Pack.Slots.nil 120124))));
      let w672 := step (step w670);
      let w703 := @RealTerm.scale 4 ((Nat.cast P.B.b : ℝ) ^ 30);
      let w724 := stack w212 (stack w49 (stack 1000 (stack w62 (stack w63 (stack w74 (stack 1 (@Pack.Slots.nil
          2012800)))))));
      let w772 := step (start w724);
      let w774 := step (step w772);
      let w776 := step (step w774);
      let w787 := plusW (step w776);
      endW (sumW (sumW (mulW 1949 (testLE (minusW (step w133)) w136 w140)) (sumW (mulW 1949929 (strongTest
          (Pack.zeroM (Pack.Env.mk 7824200 (Pack.up 7824200 (Pack.up 7824200 (Pack.up 7824200 (Pack.up 7824200
          (Pack.up 7824200 (Pack.up 7824200 1)))))) w84)) (plusW w147) w149)) (strongTest (sM 100 (minusW (step
          w145))) (sP 70 (plusW w147)) w158))) (sumW (sumW (mulW 1949 (testRev (minusW w133) (plusW (step w133))
          w138.2)) (mulW 1949 (testRev (sM 1000 (minusW w147)) (plusW w133) w172))) (sumW (mulW 49 (testRev (sM
          40 (minusW (start w84))) (plusW w145) w183.2.1)) (mulW 49 (testLE (minusW w145) (aP w136 (sP 2 (plusW
          (step w145)))) (@strongRulescompareLe false false false 0 2 ((Nat.cast P.B.b : ℝ) ^ 40) ((Nat.cast
          P.B.b : ℝ)) (w183.1 w194) (endLE w341 (sM 4 (minusW w349)) 491519 (sumW (sumW (sumW (mulW
          72535530730133676771770367 (strongTest (Pack.zeroM (Pack.Env.mk 290142122920534707209502720 (Pack.up
          290142122920534707209502720 (Pack.up 290142122920534707209502720 (Pack.up 290142122920534707209502720
          (Pack.up 290142122920534707209502720 (Pack.up 290142122920534707209502720 (Pack.up
          290142122920534707209502720 (Pack.up 290142122920534707209502720 (Pack.up 290142122920534707209502720
          (Pack.up 290142122920534707209502720 (Pack.up 290142122920534707209502720 (Pack.up
          290142122920534707209502720 (Pack.up 290142122920534707209502720 (Pack.up 290142122920534707209502720
          (Pack.up 290142122920534707209502720 (Pack.up 290142122920534707209502720 1))))))))))))))) w237)) w355
          w149)) (sumW (mulW 1966079 (testRev (minusW (step w339)) (plusW (step w345)) w360.2)) (mulW 1966079
          (testEq (minusW w339) (plusW w349) w366.2)))) (sumW (sumW (mulW 1966079 (testEq (minusW (step w335))
          (plusW w335) w374.2)) (mulW 65535 (testRev (sM 30 (minusW w337)) (plusW (start w237)) w383.2.1)))
          (sumW (strongTest (sM 65536 (minusW (start w237))) (aP (plusW w335) (sP 1048576 w355))
          (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 30)).2).1 ((@strongRulespowEvenRules ((Nat.cast
          P.B.b : ℝ)) 30 (@Rules.powEven 15)).1))) (mulW 1966079 (testEq (minusW w345) (aP (plusW (step w343))
          (plusW w343)) (w414.2.2.2.2.2.1 w432)))))) (sumW (sumW (mulW 1966079 (testEq (minusW w343) (aP (plusW
          w339) (plusW (step w337))) (w448.2.2.2.2.2.2.1 w460))) (sumW (mulW 1966079 (testLE (minusW (step
          w343)) (plusW w337) (@strongliftLe false ((Nat.cast (card (P.B.I d.i)) : ℝ)) ((Nat.cast P.B.b : ℝ))
          (@Asym.natLe (card (P.B.I d.i)) P.B.b (cardI P d.i)) (@strongRealTermnotLe ((Nat.cast (card (P.B.I
          d.i)) : ℝ)) @RealTerm.zero (@strongrevLe w468 ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp (Nat.cast
          P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)))) @RealTerm.zero (@skipGuard
          w468 (@RealTerm.le @RealTerm.zero (rexp (Nat.cast P.B.b : ℝ) * ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast
          P.B.b : ℝ) ^ 30)))) (@RealTerm.le ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) *
          ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)))) @RealTerm.zero) w414.2.1 (w448.1 w473
          (w478.1 w426 w480))) w432))))) (mulW 1966079 (testEq (minusW (step w337)) (aP (plusW w347) (plusW
          (step w335))) (w478.2.2.2.2.2.2.1 w503))))) (sumW (sumW (mulW 1966079 (testRev (aM (minusW w347)
          (minusW (step w345))) (plusW (step w347)) (w420.2.2.2.2.2.2.2.2.2.2.1 w526))) (mulW 1966079
          (strongTest (minusW (step w347)) (plusW w345) (@strongliftLt false ((Nat.cast P.B.U : ℝ) * rexp
          ((Nat.cast P.B.b : ℝ) ^ 40)) ((Nat.cast (card (P.B.I d.i)) : ℝ) * (rexp (Nat.cast P.B.b : ℝ) *
          ((Nat.cast P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 30)))) w431 w526)))) (sumW (mulW 3932158
          (strongTest (sM 18446744073709551616 (minusW (step w349))) (plusW w335) (@strongRealTermnotLe
          ((Nat.cast P.B.b : ℝ) ^ 30) w536 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 30) w536) w212
          (@RealTerm.add w540 (@RealTerm.scale 64 w74)) (@strongRulescompareLe false false false 0 64 ((Nat.cast
          P.B.b : ℝ) ^ 30) 1 (w383.1 w194)) (strongEndLT (aP (plusW (step w591)) (sP 64 (plusW w591))) (minusW
          (start w555)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step w591)) (Pack.zeroP w589) (@RealTerm.eqLe
          w540 @RealTerm.zero (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w591)) (sP 7
          (plusW w608)) (strongEndLT (sP 10 (plusW w627)) (sM 7 (minusW (step w627))) 9 (strongTest (sM 100
          (minusW w627)) (sP 70 (plusW (step w627))) w158) rfl)))) (sumW (mulW 9 (testLE (sM 30000 (minusW
          w608)) (plusW (start w555)) (endLE (sP 30000 (plusW w672)) (minusW w670) 0 (sumW (mulW 29 (testLE (sM
          1000 (minusW w672)) (plusW (step w670)) (@chainWW w167 w62 w49 (@chainWW w167 1000 w62 (@RealTerm.eqGe
          1000 w167 w172) (@RealTerm.eqGe w62 1000 w138.2)) w140))) (testRev (sM 30 (minusW (step w670))) (plusW
          w670) w383.2.1)) rfl))) (mulW 299551 (strongTest (Pack.zeroM w589) (plusW w608) w149)))) rfl)))))
          (mulW 1474559 (strongTest (sM 4 (minusW w335)) w341 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 40)
          w703 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 40) w703) w63 (@RealTerm.add w212
          (@RealTerm.scale 2 w74)) (@strongRulescompareLe false false false 0 2 ((Nat.cast P.B.b : ℝ) ^ 40)
          ((Nat.cast P.B.b : ℝ) ^ 30) (w183.1 w194)) (strongEndLT (aP (plusW (start w724)) (sP 2 (plusW w776)))
          (minusW (step w774)) 49 (sumW (sumW (mulW 499 (testLE (minusW w774) (plusW w772) w140)) (sumW (mulW
          499929 (strongTest (Pack.zeroM (Pack.Env.mk 2012800 (Pack.up 2012800 (Pack.up 2012800 (Pack.up 2012800
          (Pack.up 2012800 (Pack.up 2012800 (Pack.up 2012800 (Pack.up 2012800 1))))))) w724)) w787 w149))
          (strongTest (sM 100 (minusW w776)) (sP 70 w787) w158))) (sumW (sumW (mulW 499 (testRev (minusW (step
          w772)) (plusW w774) w138.2)) (mulW 499 (testRev (sM 1000 (minusW (step w776))) (plusW (step w772))
          w172))) (sumW (mulW 49 (testRev (sM 40 (minusW w772)) (plusW (step w774)) w183.2.1)) (mulW 49 (testEq
          (minusW (start w724)) (sP 30 (plusW w772)) w383.2.1))))) rfl))))))))) rfl))))))) rfl))

end

end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
