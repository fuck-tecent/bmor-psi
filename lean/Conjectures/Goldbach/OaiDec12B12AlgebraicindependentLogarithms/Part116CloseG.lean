import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseF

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
/-! ### Jet length -/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ)))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) i j)] with m h
  exact MatSmall.route (fun _ => h) _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  filter_upwards [P.grad_small, P.std_small, P.y_small, eventually_gt_atTop 0,
      Asym.natTop true (Asym.costOf 1048576 1000) 3 ℕ atTop (fun x => x) (Asym.idTendsto ℕ atTop),
      Asym.natTop false (Asym.envelope (Asym.costOf 1048576 P.staticCost) (Asym.costOf 1048576 (Rules.Scale.K false 1 1000))) 3 ℕ atTop (fun x => x) (Asym.idTendsto ℕ atTop),
      Asym.natTop false (Asym.envelope (Asym.costOf 1048576 1) (Asym.envelope (Asym.costOf 1048576 (rexp 1000)) (Asym.costOf 1048576 P.staticCost))) 3 ℕ atTop (fun x => x) (Asym.idTendsto ℕ atTop),
      Asym.natTop false (Asym.envelope (Asym.costOf 1048576 1) (Asym.costOf 1048576 ((Nat.cast P.B.b : ℝ) ^ 1200))) 3 ℕ atTop (fun x => x) (Asym.idTendsto ℕ atTop)]
      with m hg hs hy hm event14320 event14392 event14446 event14548
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
  · exact (Classical.byContradiction (fun hyp0 =>
      let w115 := stack (@Rules.Scale.K false 2 1) (stack (@Rules.Scale.K false 16 1) (stack (@Rules.L false (16
          * ((Nat.cast P.A : ℝ))⁻¹)) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ))) (stack (@Rules.L
          false ((Nat.cast P.A : ℝ))) (stack (@Rules.L false (((Nat.cast P.A : ℝ))⁻¹)) (stack (@Rules.L false
          ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000)) (stack (@Rules.L false
          ((Nat.cast P.B.b : ℝ) ^ 600)) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 600)⁻¹)) (stack 1000
          (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false 2) (stack 1 (@Pack.Slots.nil
          441381600))))))))))))));
      let w210 := step (start w115);
      let w212 := step (step w210);
      let w214 := step (step w212);
      let w216 := step (step w214);
      let w218 := step (step w216);
      let w220 := step (step w218);
      let w224 := step (step w220);
      let w246 := @strongRulesexp_false 1000;
      let w261 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 600);
      let w290 := plusW (step w214);
      let w293 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 600 rfl).2;
      let w333 := @Rules.Scale.left 16 (((Nat.cast P.A : ℝ))⁻¹) false 16 1 (@Rules.Scale.nat 16);
      let w340 := stack (16 * ((Nat.cast P.A : ℝ))⁻¹) (stack (((Nat.cast P.A : ℝ))⁻¹) (@Pack.Slots.nil 68));
      let w349 := Pack.Env.mk 68 (Pack.up 68 (Pack.up 68 1)) w340;
      let w352 := step (start w340);
      let w365 := @strongAsymrealNLe (16 * ((Nat.cast P.A : ℝ))⁻¹) (((Nat.cast P.B.b : ℝ) ^ 600)⁻¹) hyp0;
      endW (sumW (sumW (sumW (strongTest (sM 100 (minusW (step w220))) (sP 70 (plusW w224))
          @strongRuleslog_two_false.2) (sumW (mulW 109999929 (strongTest (Pack.zeroM (Pack.Env.mk 441381600
          (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600
          (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600
          (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600 (Pack.up 441381600 1)))))))))))))) w115))
          (plusW w224) @strongRulesone_rule)) (mulW 24 (testRev (minusW w212) (plusW (step w212))
          (@Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) (@Asym.natEq P.A (P.B.b ^
          5000) P.Aeq)))))) (sumW (sumW (mulW 109999 (testRev (minusW (step w218)) (plusW w220) w246.2)) (mulW
          24 (testRev (minusW w216) (plusW w212) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ))
          ((Nat.cast P.B.b : ℝ) ^ 5000) (@Rules.nat_pow P.B.b 5000))))) (sumW (mulW 24 (testRev (nM (plusW (step
          w216))) (plusW w218) w261.1)) (mulW 109999 (testRev (sM 1000 (minusW w224)) (plusW (step w218))
          (@Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))))))) (sumW (sumW (sumW (mulW 24
          (testRev (sM 5000 (minusW (step w214))) (plusW w216) ((((@strongRulesnpowLit false ((Nat.cast P.B.b :
          ℝ)) 5000 rfl).2).2).1))) (mulW 24 (testEq (minusW (step w216)) (sP 600 w290) w293.2.1))) (sumW (mulW
          24 (testEq (minusW w214) (minusW (step w212)) ((@strongRulesinv_rules false ((Nat.cast P.A : ℝ))).1)))
          (mulW 24 (testEq (minusW w210) (sP 4 (plusW (start w115))) (@Rules.Scale.Kpower false 16 4 2 rfl)))))
          (sumW (sumW (mulW 99 (testEq (minusW (start w115)) (plusW (step w220)) (@Rules.Scale.K2 false))) (mulW
          109999 (testLE (minusW w220) w290 (@strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large
          w246.1)))) (sumW (mulW 24 (testEq (minusW (step w210)) (aP (plusW w214) (plusW w210))
          ((@strongRulesScalelift false (16 * ((Nat.cast P.A : ℝ))⁻¹) (((Nat.cast P.A : ℝ))⁻¹) false 16 1 w333
          rfl).1 (strongEndLT (Pack.zeroP w349) (minusW w352) 15 (sumW (strongTest (Pack.zeroM w349) (plusW
          (start w340)) (@strongchainWS @RealTerm.zero (((Nat.cast P.B.b : ℝ) ^ 600)⁻¹) (16 * ((Nat.cast P.A :
          ℝ))⁻¹) (w261.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 600 (@Rules.powEven 300)).1))
          w365)) (testEq (minusW (start w340)) (sP 16 (plusW w352)) (@Rules.Scale.linear (16 * ((Nat.cast P.A :
          ℝ))⁻¹) (((Nat.cast P.A : ℝ))⁻¹) false 16 0 w333))) rfl)))) (mulW 24 (strongTest (minusW w218) (plusW
          (step w210)) (@strongliftLt false (((Nat.cast P.B.b : ℝ) ^ 600)⁻¹) (16 * ((Nat.cast P.A : ℝ))⁻¹) w365
          (w261.2.1 (w293.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w246.1
          P.large)))))))))) rfl))
  · exact (Classical.byContradiction (fun hyp0 =>
      let w25 := @Asym.costOf 1048576 1000;
      let w32 := stack w25 (stack ((Nat.cast m : ℝ)) (stack 1 (@Pack.Slots.nil 4194304008)));
      let w56 := @RealTerm.scale 1000 1;
      let w58 := step (start w32);
      let w61 := plusW (step w58);
      let w66 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w98 := start (stack w25 (stack 1000 (stack 1 (@Pack.Slots.nil 4198498308))));
      let w100 := step (step w98);
      endW (sumW (sumW (strongTest (minusW w58) (sP 1000 w61) (@strongchainSW ((Nat.cast m : ℝ)) 1000 w56
          (@strongAsymrealNLe 1000 ((Nat.cast m : ℝ)) hyp0) (@RealTerm.eqLe 1000 w56 w66))) (testLE (sM
          1048576000 (minusW (step w58))) (plusW (start w32)) (endLE (sP 1048576000 (plusW w100)) (minusW w98) 0
          (sumW (mulW 1048575 (testLE (sM 1000 (minusW w100)) (plusW (step w98)) (@RealTerm.eqGe 1000 w56 w66)))
          (testLE (sM 1048576 (minusW (step w98))) (plusW w98) ((@Asym.costSpecs w25 1048576 1000
          (@RealTerm.reflex w25)).1))) rfl))) (sumW (mulW 1048574999 (strongTest (Pack.zeroM (Pack.Env.mk
          4194304008 (Pack.up 4194304008 (Pack.up 4194304008 (Pack.up 4194304008 1))) w32)) w61
          @strongRulesone_rule)) (strongTest (minusW (start w32)) (plusW w58) (@strongAsymwideHead true w25 3
          ((Nat.cast m : ℝ)) event14320)))) rfl))
  · rw [← logCard_eq_log_fintype_card, P.state_log]
    exact (Classical.byContradiction (fun hyp0 =>
        let w44 := @Rules.Scale.K false 1 1000;
        let w45 := @Rules.L false ((Nat.cast m : ℝ));
        let w47 := @Asym.costOf 1048576 P.staticCost;
        let w48 := @Asym.costOf 1048576 w44;
        let w49 := @Asym.envelope w47 w48;
        let w82 := stack (@Rules.Scale.K false 5 1) (stack (@Rules.Scale.K false 125 1) (stack (@Rules.Scale.K
            false 2 1) (stack (@Rules.Scale.K false 1000 1) (stack w44 (stack P.staticCost (stack w45 (stack
            ((Nat.cast m : ℝ)) (stack w49 (stack (P.staticCost + log (Nat.cast m : ℝ)) (stack ((Nat.cast m : ℝ)
            * 1000⁻¹) (stack (@Rules.L false 2) (stack 1 (@Pack.Slots.nil 916565052356042752)))))))))))));
        let w194 := step (start w82);
        let w196 := step (step w194);
        let w198 := step (step w196);
        let w202 := step (step w198);
        let w204 := plusW (step w202);
        let w205 := @RealTerm.reflex w49;
        let w213 := step (step w202);
        let w215 := step (step w213);
        let w217 := plusW (step w215);
        let w240 := plusW (step w198);
        endW (sumW (sumW (sumW (mulW 124 (testLE (sM 1048576 (minusW w198)) w204 ((@Asym.costSpecs w49 1048576
            P.staticCost (@Asym.envelopeLeft w49 w47 w48 w205)).1))) (sumW (mulW 60962139980818431 (strongTest
            (Pack.zeroM (Pack.Env.mk 916565052356042752 (Pack.up 916565052356042752 (Pack.up 916565052356042752
            (Pack.up 916565052356042752 (Pack.up 916565052356042752 (Pack.up 916565052356042752 (Pack.up
            916565052356042752 (Pack.up 916565052356042752 (Pack.up 916565052356042752 (Pack.up
            916565052356042752 (Pack.up 916565052356042752 (Pack.up 916565052356042752 (Pack.up
            916565052356042752 (Pack.up 916565052356042752 1))))))))))))) w82)) w217 @strongRulesone_rule))
            (mulW 883511266953215 (strongTest (sM 69 (minusW (step w215))) (sP 100 (plusW w215))
            @strongRuleslog_two_false.1)))) (sumW (sumW (mulW 131071999 (strongTest (minusW (step w213)) (plusW
            w213) (@strongAsymrealNLe (P.staticCost + log (Nat.cast m : ℝ)) ((Nat.cast m : ℝ) / 1000) hyp0)))
            (mulW 8458862591 (strongTest (minusW (step w202)) w240 (@strongAsymwideHead false w49 2 w45
            (@Asym.wideTail false w49 2 ((Nat.cast m : ℝ)) (id event14392)))))) (sumW (mulW 131071 (testRev
            (minusW w202) (sP 1000 (plusW (step w213))) (@Rules.Scale.linear ((Nat.cast m : ℝ) * 1000⁻¹)
            ((Nat.cast m : ℝ)) false 1 999 (@Rules.Scale.right ((Nat.cast m : ℝ)) (1000⁻¹) false 1 1000
            (@Rules.Scale.inv 1000 false 1000 1 (@Rules.Scale.nat 1000)))))) (mulW 131071999 (testEq (minusW
            w213) (aP (plusW w198) w240) (@Rules.add_rule P.staticCost (log (Nat.cast m : ℝ)))))))) (sumW (sumW
            (mulW 8869760170196991 (testEq (minusW (step w196)) (minusW w196) (@Rules.Scale.Kinv false 1000)))
            (sumW (mulW 8869760170196991 (testRev (aM (sM 3 (minusW (step w194))) (minusW w194)) (plusW w196)
            (@Rules.Scale.Kproduct false 1000 3 2 125 rfl rfl))) (mulW 26609280510590975 (testRev (minusW w215)
            (plusW (step w194)) (@Rules.Scale.K2 false))))) (sumW (sumW (mulW 8869760170196991 (testRev (sM 3
            (minusW (start w82))) (plusW w194) (@Rules.Scale.Kpower false 125 3 5 rfl))) (mulW 103942501994495
            (testLE (sM 594 (minusW w215)) (sP 256 (plusW (start w82))) ((@Rules.Scale.enclose false 5 256 594
            595 rfl rfl).1)))) (sumW (mulW 8458862466 (testLE (sM 1048576 (nM (plusW (step w196)))) w204
            ((@Asym.costSpecs w49 1048576 w44 (@Asym.envelopeRight w49 w47 w48 w205)).2))) (mulW 131071
            (strongTest (sM 65536 (minusW (step w198))) (aP (plusW w202) (sP 1048576 w217))
            (((@strongRuleslog_rules false ((Nat.cast m : ℝ))).2).1 ((@strongRulesnat_rules m).1)))))))) rfl))
  · rw [P.state_log]
    exact (Classical.byContradiction (fun hyp0 =>
        let w56 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ));
        let w61 := @Rules.L false ((Nat.cast m : ℝ));
        let w62 := @Rules.L false w61;
        let w63 := @Rules.L false w62;
        let w68 := @Asym.costOf 1048576 1;
        let w81 := @Asym.costOf 1048576 (rexp 1000);
        let w82 := @Asym.costOf 1048576 P.staticCost;
        let w83 := @Asym.envelope w81 w82;
        let w84 := @Asym.envelope w68 w83;
        let w98 := @Rules.L false 2;
        let w116 := stack (@Rules.Scale.K false 1 100000) (stack (@Rules.L false w56) (stack (@Rules.L false
            (1e-5 * Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)))) (stack (1e-5 * Rules.L
            false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))) (stack (@Rules.L false (((Nat.cast P.B.b :
            ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^ 1e-5)) (stack w63 (stack w62 (stack w84 (stack (rexp 1000) (stack
            (@Rules.Scale.K false 3125 1) (stack (@Rules.Scale.K false 5 1) (stack w98 (stack (@Rules.Scale.K
            false 100000 1) (stack (@Rules.Scale.K false 2 1) (stack 1 (@Pack.Slots.nil
            33230192834382805532635993625660519600)))))))))))))));
        let w239 := step (start w116);
        let w241 := step (step w239);
        let w244 := step (step w241);
        let w246 := plusW (step w244);
        let w247 := step (step w244);
        let w249 := step (step w247);
        let w251 := step (step w249);
        let w256 := (@strongRulesrpow_rules false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) (1e-5)).2;
        let w257 := @strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200) ((Nat.cast m : ℝ));
        let w261 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 1200 rfl).2;
        let w263 := @strongRulesexp_false 1000;
        let w273 := stack w84 (stack 1 (@Pack.Slots.nil 4194308));
        let w285 := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) w273;
        let w290 := step (start w273);
        let w292 := @strongRulesone_rule;
        let w299 := @RealTerm.reflex w84;
        let w306 := @strongRealTermweaken @RealTerm.zero w84 (strongEndLT (Pack.zeroP w285) (minusW (start
            w273)) 0 (sumW (mulW 1048575 (strongTest (Pack.zeroM w285) (plusW w290) w292)) (testLE (sM 1048576
            (minusW w290)) (plusW (start w273)) ((@Asym.costSpecs w84 1048576 1 (@Asym.envelopeLeft w84 w68 w83
            w299)).1))) rfl);
        let w331 := w257.1 (w261.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w263.1
            P.large)) (@strongchainWS @RealTerm.zero w84 ((Nat.cast m : ℝ)) w306 (@strongAsymwideHead false w84
            3 ((Nat.cast m : ℝ)) (id event14446)));
        let w348 := stack w61 (stack w84 (stack (P.staticCost + log (Nat.cast m : ℝ)) (stack (((Nat.cast P.B.b :
            ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^ 1e-5) (stack (rexp 1000) (stack P.staticCost (stack 1
            (@Pack.Slots.nil 81129561043354226363919891431424)))))));
        let w395 := step (start w348);
        let w397 := step (step w395);
        let w403 := plusW (start w348);
        let w404 := @Asym.wideTail false w84 2 ((Nat.cast m : ℝ)) (id event14446);
        let w405 := @strongAsymwideHead false w84 2 w61 w404;
        let w410 := step (step w397);
        let w433 := @Asym.envelopeRight w84 w68 w83 w299;
        let w436 := (@Asym.costSpecs w84 1048576 (rexp 1000) (@Asym.envelopeLeft w84 w81 w82 w433)).1;
        let w447 := @RealTerm.scale 18446744073709551616 1;
        let w452 := @Rules.L false (rexp 1000);
        let w453 := @Rules.L false 1;
        let w467 := stack w452 (stack w98 (stack w453 (stack 1 (@Pack.Slots.nil 42640))));
        let w500 := Pack.Env.mk 42640 (Pack.up 42640 (Pack.up 42640 (Pack.up 42640 (Pack.up 42640 1)))) w467;
        let w502 := step (start w467);
        let w519 := step (step w502);
        let w538 := start (stack w98 (stack 1 (@Pack.Slots.nil 680)));
        let w551 := @strongRuleslog_two_false.2;
        let w557 := @RealTerm.scale 1000 1;
        let w562 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w565 := @RealTerm.eqGe w452 1000 w263.2;
        let w566 := @chainWW w557 1000 w452 (@RealTerm.eqGe 1000 w557 w562) w565;
        let w576 := @strongRealTermnotLe (rexp 1000) w447 (@strongrevLe (@RealTerm.le (rexp 1000) w447) w452
            (@RealTerm.add w453 (@RealTerm.scale 64 w98)) (@strongRulescompareLe false false false 0 64 (rexp
            1000) 1 w263.1) (strongEndLT (aP (plusW (step w502)) (sP 64 (plusW w502))) (minusW (start w467)) 9
            (sumW (sumW (mulW 9 (testLE (minusW (step w502)) (Pack.zeroP w500) (@RealTerm.eqLe w453
            @RealTerm.zero (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w502)) (sP 7
            (plusW w519)) (strongEndLT (sP 10 (plusW w538)) (sM 7 (minusW (step w538))) 9 (strongTest (sM 100
            (minusW w538)) (sP 70 (plusW (step w538))) w551) rfl)))) (sumW (mulW 9 (testLE (sM 1000 (minusW
            w519)) (plusW (start w467)) w566)) (mulW 9551 (strongTest (Pack.zeroM w500) (plusW w519) w292))))
            rfl));
        let w588 := step (step w251);
        let w590 := plusW (step w588);
        let w601 := @Asym.wideTail false w84 1 w61 w404;
        let w677 := sP 1048576 w590;
        let w695 := @Rules.Scale.left (1e-5) w56 false 1 100000 (@Rules.Scale.decimal 1 5);
        let w701 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200);
        let w705 := stack w61 (stack w701 (stack w56 (@Pack.Slots.nil 12)));
        let w718 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w705;
        let w719 := Pack.zeroP w718;
        let w721 := step (start w705);
        let w723 := minusW (step w721);
        let w724 := Pack.zeroM w718;
        let w729 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w732 := stack w729 (stack w701 (@Pack.Slots.nil 4804));
        let w744 := Pack.Env.mk 4804 (Pack.up 4804 (Pack.up 4804 1)) w732;
        let w747 := step (start w732);
        let w756 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let w767 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w756;
        let w772 := step (start w756);
        let w783 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w263.1;
        let w797 := plusW (start w705);
        let w798 := @strongchainWS @RealTerm.zero w84 w61 w306 w405;
        let w813 := testRev (aM (minusW w721) (minusW (start w705))) (plusW (step w721))
            (w257.2.2.2.2.2.2.2.2.2.2.1 w331);
        let w816 := strongEndLT w719 w723 0 (sumW (strongTest w724 (plusW w721) (strongEndLT (Pack.zeroP w744)
            (minusW w747) 0 (sumW (mulW 1199 (strongTest (Pack.zeroM w744) (plusW (start w732)) (@strongchainSW
            @RealTerm.zero w452 w729 (@strongchainSW @RealTerm.zero 1000 w452 (strongEndLT (Pack.zeroP w767)
            (minusW (start w756)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w767) (plusW w772) w292)) (testRev
            (sM 1000 (minusW w772)) (plusW (start w756)) w562)) rfl) w565) w783))) (testRev (sM 1200 (minusW
            (start w732))) (plusW w747) w261.2.1)) rfl)) (sumW (testLE w724 w797 (@strongRealTermweaken
            @RealTerm.zero w61 w798)) w813)) rfl;
        let w833 := stack w56 (stack (1e-5 * Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)))
            (@Pack.Slots.nil 400004));
        let w842 := Pack.Env.mk 400004 (Pack.up 400004 (Pack.up 400004 1)) w833;
        let w845 := step (start w833);
        let w880 := stack w701 (stack 1 (@Pack.Slots.nil 4800004));
        let w896 := Pack.zeroM (Pack.Env.mk 4800004 (Pack.up 4800004 (Pack.up 4800004 1)) w880);
        let w898 := step (start w880);
        let w924 := start (stack w729 (stack w701 (stack 1 (@Pack.Slots.nil 4804804))));
        let w926 := step (step w924);
        endW (sumW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step w241)) (aP w246 (sP 1 (plusW w251)))
            (@strongRulescompareLe false false false 0 1 (((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^
            1e-5) w61 (w256.1 w331) (endLE (plusW w397) (sM 2 (minusW (start w348))) 1048575 (sumW (sumW (mulW
            1048575 (strongTest (minusW w395) w403 w405)) (sumW (mulW 20282390260838556589880455987199
            (strongTest (Pack.zeroM (Pack.Env.mk 81129561043354226363919891431424 (Pack.up
            81129561043354226363919891431424 (Pack.up 81129561043354226363919891431424 (Pack.up
            81129561043354226363919891431424 (Pack.up 81129561043354226363919891431424 (Pack.up
            81129561043354226363919891431424 (Pack.up 81129561043354226363919891431424 (Pack.up
            81129561043354226363919891431424 1))))))) w348)) (plusW (step w410)) w292)) (mulW 1048575
            (strongTest (minusW w397) (plusW (step w395)) (@strongAsymrealNLe (P.staticCost + log (Nat.cast m :
            ℝ)) (((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^ 1e-5) hyp0))))) (sumW (sumW (mulW 1048575
            (testEq (minusW (step w395)) (aP (plusW w410) w403) (@Rules.add_rule P.staticCost (log (Nat.cast m :
            ℝ))))) (mulW 1048574 (testLE (sM 1048576 (minusW (step w397))) (plusW w395) w436))) (sumW (testLE
            (sM 1048576 (minusW w410)) (plusW w395) ((@Asym.costSpecs w84 1048576 P.staticCost
            (@Asym.envelopeRight w84 w81 w82 w433)).1)) (mulW 1099510579199 (strongTest (sM 18446744073709551616
            (minusW (step w410))) (plusW (step w397)) w576))))) rfl)))) (mulW
            8307548208595701382708637584407692729 (strongTest (Pack.zeroM (Pack.Env.mk
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600 (Pack.up
            33230192834382805532635993625660519600 (Pack.up 33230192834382805532635993625660519600
            1))))))))))))))) w116)) w590 w292))) (sumW (mulW 1089280 (strongTest (sM 100 (minusW w251)) (sP 70
            w590) w551)) (mulW 429490175999 (strongTest (minusW w247) (plusW w244) (@strongAsymwideHead false
            w84 0 w63 (@Asym.wideTail false w84 0 w62 w601)))))) (sumW (sumW (mulW 6553599 (testRev (nM (plusW
            (step w251))) (plusW (start w116)) (@Rules.Scale.Kinv false 100000))) (mulW 32767999 (testEq (minusW
            w588) (plusW w251) (@Rules.Scale.K2 false)))) (sumW (mulW 6553599 (testEq (minusW (step w251)) (aP
            (sP 5 (plusW w588)) (plusW w249)) (@Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl))) (mulW
            127999 (testLE (sM 256 (minusW (step w249))) (sP 595 (plusW w251)) ((@Rules.Scale.enclose false 5
            256 594 595 rfl rfl).2)))))) (sumW (sumW (sumW (mulW 6553599 (testEq (minusW w249) (sP 5 (plusW
            (step w249))) (@Rules.Scale.Kpower false 3125 5 5 rfl))) (mulW 429490175999 (testLE (sM 1048576
            (minusW (step w247))) (plusW w247) w436))) (sumW (mulW 99 (testRev (minusW w241) (plusW (step w241))
            (w256.2.1 (w257.2.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 1200 (@Rules.powEven
            600)).1) ((@strongRulesnat_rules m).1))))) (mulW 6553499 (strongTest (sM 65536 (minusW w244)) (aP
            w246 w677) (((@strongRuleslog_rules false w62).2).1 (@strongRealTermweaken @RealTerm.zero w62
            (@strongchainWS @RealTerm.zero w84 w62 w306 (@strongAsymwideHead false w84 1 w62 w601)))))))) (sumW
            (sumW (mulW 6553599 (testRev (aM (minusW w239) (minusW (start w116))) (plusW (step w239))
            ((@strongRulesScalelift false (1e-5 * Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m :
            ℝ))) w56 false 1 100000 w695 rfl).1 w816))) (mulW 99 (strongTest (sM 65536 (minusW (step w239))) (aP
            (plusW w241) w677) (((@strongRuleslog_rules false (1e-5 * Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200
            * (Nat.cast m : ℝ)))).2).1 (@strongRealTermweaken @RealTerm.zero (1e-5 * Rules.L false ((Nat.cast
            P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))) (strongEndLT (Pack.zeroP w842) (minusW w845) 99999 (sumW
            (strongTest (Pack.zeroM w842) (plusW (start w833)) w816) (testRev (minusW (start w833)) (sP 100000
            (plusW w845)) (@Rules.Scale.linear (1e-5 * Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m
            : ℝ))) w56 false 1 99999 w695))) rfl)))))) (sumW (mulW 450353090789375999 (strongTest (sM
            18446744073709551616 (minusW (step w588))) (plusW (step w247)) w576)) (mulW 6553599 (testLE (minusW
            (step w244)) (plusW w239) (@strongRulescompareLe false false false 0 0 w61 w56 w798 (endLE w797 w723
            0 (sumW w813 (testLE (nM (plusW w721)) w719 (endLE (minusW (start w880)) w896 0 (sumW (testLE (sM
            1200000 (minusW w898)) (plusW (start w880)) (endLE (sP 1200000 (plusW w926)) (minusW (step w924)) 0
            (sumW (mulW 1199 (testLE (sM 1000 (minusW w926)) (plusW w924) (@chainWW w557 w452 w729 w566 w783)))
            (testRev (sM 1200 (minusW w924)) (plusW (step w924)) w261.2.1)) rfl)) (mulW 1199999 (strongTest w896
            (plusW w898) w292))) rfl))) rfl)))))))) rfl))
  · exact (Classical.byContradiction (fun hyp0 =>
      let w80 := stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 600)⁻¹)) (stack (@Rules.L false ((Nat.cast P.B.b
          : ℝ) ^ 1200 * (Nat.cast m : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m :
          ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹)) (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L
          false ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 600)) (stack (@Rules.L
          false ((Nat.cast m : ℝ))) (stack 1 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200))
          (@Pack.Slots.nil 2409624))))))))));
      let w138 := step (start w80);
      let w144 := @strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) (((Nat.cast P.B.b
          : ℝ) ^ 600)⁻¹);
      let w155 := @strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200) ((Nat.cast m : ℝ));
      let w159 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 1200 rfl).2;
      let w161 := @strongRulesexp_false 1000;
      let w164 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w161.1 P.large;
      let w176 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 600);
      let w187 := @strongAsymrealNLe ((Nat.cast m : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) /
          (Nat.cast P.B.b : ℝ) ^ 600) hyp0;
      let w189 := w155.1 (w159.1 w164) (@strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m
          : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹) ((Nat.cast m : ℝ)) (w144.2.2.2.2.1 (w155.2.2.2.2.1
          ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 1200 (@Rules.powEven 600)).1)
          ((@strongRulesnat_rules m).1)) (w176.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 600
          (@Rules.powEven 300)).1))) w187);
      let w191 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 600 rfl).2;
      let w194 := w144.1 w189 (w176.2.1 (w191.1 w164));
      let w198 := step (step w138);
      let w200 := step (step w198);
      let w202 := step (step w200);
      let w234 := step (step w202);
      endW (sumW (sumW (sumW (testRev (aM (minusW w138) (minusW (start w80))) (plusW (step w138))
          (w144.2.2.2.2.2.2.2.2.2.2.1 w194)) (mulW 599999 (strongTest (Pack.zeroM (Pack.Env.mk 2409624 (Pack.up
          2409624 (Pack.up 2409624 (Pack.up 2409624 (Pack.up 2409624 (Pack.up 2409624 (Pack.up 2409624 (Pack.up
          2409624 (Pack.up 2409624 (Pack.up 2409624 (Pack.up 2409624 1)))))))))) w80)) (plusW (step w202))
          @strongRulesone_rule))) (sumW (mulW 599 (testRev (minusW w198) (plusW (step w198)) w161.2)) (sumW
          (mulW 599 (testRev (sM 1000 (minusW (step w202))) (plusW w198) (@Rules.Scale.linear 1000 1 false 1000
          0 (@Rules.Scale.nat 1000)))) (testRev (nM (plusW (step w200))) (plusW (start w80)) w176.1)))) (sumW
          (sumW (testRev (sM 1200 (minusW w200)) (plusW w234) w159.2.1) (testEq (minusW (step w200)) (sP 600
          (plusW w200)) w191.2.1)) (sumW (mulW 599 (testLE (minusW (step w198)) (plusW w200) (@strongliftLe
          false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w161.1))) (sumW (testRev (aM (minusW w234) (minusW
          w202)) (plusW w138) (w155.2.2.2.2.2.2.2.2.2.2.1 w189)) (strongTest (minusW (step w138)) (plusW w202)
          (@strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹)
          ((Nat.cast m : ℝ)) w187 w194)))))) rfl))
  · exact (Classical.byContradiction (fun hyp0 =>
      let w73 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ));
      let w89 := @Rules.L false ((Nat.cast m : ℝ));
      let w90 := @Rules.L false w89;
      let w91 := @Rules.L false w90;
      let w96 := @Asym.costOf 1048576 1;
      let w97 := @Asym.costOf 1048576 ((Nat.cast P.B.b : ℝ) ^ 1200);
      let w98 := @Asym.envelope w96 w97;
      let w117 := stack (@Rules.Scale.K false 2 1) (stack (@Rules.Scale.K false 1 2) (stack (@Rules.L false
          ((Nat.cast m : ℝ) * 2⁻¹)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L false
          ((Nat.cast P.B.b : ℝ) ^ 1200)) (stack w73 (stack ((Nat.cast P.B.b : ℝ) ^ 1200) (stack (0.99 * Rules.L
          false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ)
          ^ 1200 * (Nat.cast m : ℝ)) ^ 0.99)) (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack w91 (stack
          w90 (stack w89 (stack w98 (stack (@Rules.L false 2) (stack 1 (@Pack.Slots.nil
          1420961255305111394605289916)))))))))))))))));
      let w239 := step (start w117);
      let w241 := step (step w239);
      let w243 := step (step w241);
      let w245 := plusW (step w241);
      let w247 := step (step w243);
      let w249 := step (step w247);
      let w251 := step (step w249);
      let w253 := step (step w251);
      let w260 := ((((@strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200) ((Nat.cast m : ℝ))).2).2).2).2;
      let w268 := @RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) @RealTerm.zero;
      let w273 := ((@strongRulesrpow_rules false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) 0.99).2).2;
      let w279 := (@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 1200 (@Rules.powEven 600)).1;
      let w282 := w260.1 w279 ((@strongRulesnat_rules m).1);
      let w289 := stack 0.99 (stack 1 (@Pack.Slots.nil 796));
      let w300 := Pack.Env.mk 796 (Pack.up 796 (Pack.up 796 1)) w289;
      let w307 := step (start w289);
      let w309 := @strongRulesone_rule;
      let w318 := @Rules.Scale.decimal 99 2;
      let w329 := stack ((Nat.cast m : ℝ)) (stack ((Nat.cast m : ℝ) * 2⁻¹) (@Pack.Slots.nil 12));
      let w338 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w329;
      let w341 := step (start w329);
      let w350 := stack w98 (stack 1 (@Pack.Slots.nil 4194308));
      let w362 := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) w350;
      let w367 := step (start w350);
      let w375 := @RealTerm.reflex w98;
      let w382 := @strongRealTermweaken @RealTerm.zero w98 (strongEndLT (Pack.zeroP w362) (minusW (start w350))
          0 (sumW (mulW 1048575 (strongTest (Pack.zeroM w362) (plusW w367) w309)) (testLE (sM 1048576 (minusW
          w367)) (plusW (start w350)) ((@Asym.costSpecs w98 1048576 1 (@Asym.envelopeLeft w98 w96 w97
          w375)).1))) rfl);
      let w406 := @strongchainWS @RealTerm.zero w98 ((Nat.cast m : ℝ)) w382 (@strongAsymwideHead false w98 3
          ((Nat.cast m : ℝ)) (id event14548));
      let w414 := @Rules.Scale.right ((Nat.cast m : ℝ)) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1
          (@Rules.Scale.nat 2));
      let w418 := strongEndLT (Pack.zeroP w338) (minusW w341) 1 (sumW (strongTest (Pack.zeroM w338) (plusW
          (start w329)) w406) (testRev (minusW (start w329)) (sP 2 (plusW w341)) (@Rules.Scale.linear ((Nat.cast
          m : ℝ) * 2⁻¹) ((Nat.cast m : ℝ)) false 1 1 w414))) rfl;
      let w420 := @strongAsymrealNLe (((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^ 0.99) ((Nat.cast m : ℝ)
          / 2) hyp0;
      let w429 := step (step w253);
      let w431 := plusW (step w429);
      let w445 := @Asym.wideTail false w98 2 ((Nat.cast m : ℝ)) (id event14548);
      let w446 := @Asym.wideTail false w98 1 w89 w445;
      let w455 := @strongRulesexp_false 1000;
      let w524 := sP 1048576 w431;
      endW (sumW (sumW (sumW (sumW (mulW 98 (testEq (minusW w243) (aP w245 (plusW w253)) (w260.2.2.2.2.2.2.1
          (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) @RealTerm.zero (@strongrevEq
          w268 (((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^ 0.99) @RealTerm.zero (@skipGuard w268
          (@StrongLT @RealTerm.zero 0.99) (@RealTerm.eq (((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^
          0.99) @RealTerm.zero) (w273.2.2.2 w282) (strongEndLT (Pack.zeroP w300) (minusW (start w289)) 99 (sumW
          (mulW 98 (strongTest (Pack.zeroM w300) (plusW w307) w309)) (testRev (sM 99 (minusW w307)) (sP 100
          (plusW (start w289))) (@Rules.Scale.linear 0.99 1 false 99 99 w318))) rfl)) (@strongchainWS
          @RealTerm.zero ((Nat.cast m : ℝ) * 2⁻¹) (((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) ^ 0.99)
          (@strongRealTermweaken @RealTerm.zero ((Nat.cast m : ℝ) * 2⁻¹) w418) w420)))))) (mulW
          354172763848740452542660921 (strongTest (Pack.zeroM (Pack.Env.mk 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 (Pack.up 1420961255305111394605289916 (Pack.up
          1420961255305111394605289916 1))))))))))))))))) w117)) w431 w309))) (sumW (strongTest (sM 100 (minusW
          w429)) (sP 70 w431) @strongRuleslog_two_false.2) (mulW 4294967295 (strongTest (minusW (step w253))
          (plusW w251) (@strongAsymwideHead false w98 0 w91 (@Asym.wideTail false w98 0 w90 w446)))))) (sumW
          (sumW (mulW 354177486215223390908399 (testRev (minusW w249) (plusW (step w249)) w455.2)) (mulW
          354177486215223390908399 (testRev (sM 1000 (minusW (step w429))) (plusW w249) (@Rules.Scale.linear
          1000 1 false 1000 0 (@Rules.Scale.nat 1000))))) (sumW (testEq (sM 100 (minusW w247)) (sP 99 (plusW
          w243)) (@Rules.Scale.linear (0.99 * Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)))
          w73 false 99 99 (@Rules.Scale.left 0.99 w73 false 99 100 w318))) (sumW (mulW 295147905179352825756
          (testRev (sM 1200 (minusW w241)) w245 ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 1200
          rfl).2).2).1))) (mulW 99 (testRev (nM (plusW (start w117))) (plusW w239) (@Rules.Scale.Kinv false
          2))))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW (start w117)) (plusW w429) (@Rules.Scale.K2
          false))) (mulW 4294967295 (testLE (sM 1048576 (minusW (step w243))) (plusW (step w253))
          ((@Asym.costSpecs w98 1048576 ((Nat.cast P.B.b : ℝ) ^ 1200) (@Asym.envelopeRight w98 w96 w97
          w375)).1)))) (sumW (mulW 354177486215223390908399 (testLE (minusW (step w249)) (plusW w241)
          (@strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w455.1))) (mulW 4503599627370495
          (strongTest (sM 65536 (minusW (step w241))) (aP (plusW (step w243)) w524) (((@strongRuleslog_rules
          false ((Nat.cast P.B.b : ℝ) ^ 1200)).2).1 w279))))) (sumW (sumW (mulW 99 (strongTest (minusW (step
          w239)) (plusW (step w247)) (@strongliftLt false ((Nat.cast m : ℝ) * 2⁻¹) (((Nat.cast P.B.b : ℝ) ^ 1200
          * (Nat.cast m : ℝ)) ^ 0.99) w420 w418))) (mulW 99 (testEq (minusW (step w247)) (plusW w247) (w273.1
          w282)))) (sumW (strongTest (sM 65536 (minusW (step w251))) (aP (plusW w253) w524)
          (((@strongRuleslog_rules false w89).2).1 (@strongRealTermweaken @RealTerm.zero w89 (@strongchainWS
          @RealTerm.zero w98 w89 w382 (@strongAsymwideHead false w98 2 w89 w445))))) (sumW (mulW 65535
          (strongTest (sM 65536 (minusW w251)) (aP (plusW (step w251)) w524) (((@strongRuleslog_rules false
          w90).2).1 (@strongRealTermweaken @RealTerm.zero w90 (@strongchainWS @RealTerm.zero w98 w90 w382
          (@strongAsymwideHead false w98 1 w90 w446)))))) (mulW 99 (testRev (aM (minusW w253) (minusW w239))
          (plusW (step w239)) ((@strongRulesScalelift false ((Nat.cast m : ℝ) * 2⁻¹) ((Nat.cast m : ℝ)) false 1
          2 w414 rfl).1 w406)))))))) rfl))
  · exact (Classical.byContradiction (fun hyp0 =>
      let w124 := stack (@Rules.Scale.K false 1 2) (stack (@Rules.L false ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ)
          * 2⁻¹)) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ))) (stack (@Rules.L false ((Nat.cast
          P.B.b : ℝ) ^ 1200)) (stack (@Rules.L false ((Nat.cast m : ℝ))) (stack (@Rules.L false ((Nat.cast P.A :
          ℝ))) (stack (@Rules.L false ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ))) (stack (@Rules.L false ((Nat.cast
          P.B.b : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000)) (stack (@Rules.L false ((Nat.cast
          P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1000)) (stack
          (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1000 * ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))))
          (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false 2) (stack (@Rules.Scale.K false
          2 1) (stack 1 (@Pack.Slots.nil 1124245200)))))))))))))))));
      let w229 := step (start w124);
      let w232 := step (step w229);
      let w234 := step (step w232);
      let w236 := step (step w234);
      let w238 := step (step w236);
      let w240 := step (step w238);
      let w243 := @strongAsymrealNLe ((Nat.cast P.B.b : ℝ) ^ 1000 * ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m :
          ℝ))) ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ) / 2) hyp0;
      let w249 := stack ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ)) (stack ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ) *
          2⁻¹) (@Pack.Slots.nil 12));
      let w259 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w249;
      let w260 := Pack.zeroP w259;
      let w262 := step (start w249);
      let w266 := Pack.zeroM w259;
      let w267 := plusW (start w249);
      let w268 := @strongRulesmul_rules false ((Nat.cast P.A : ℝ)) ((Nat.cast m : ℝ));
      let w270 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
      let w271 := @strongRulesexp_false 1000;
      let w276 := @Rules.nat_pow P.B.b 5000;
      let w280 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
      let w289 := (((((@strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200) ((Nat.cast m :
          ℝ))).2).2).2).2).2;
      let w301 := (((((@strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1000) ((Nat.cast P.B.b : ℝ) ^ 1200 *
          (Nat.cast m : ℝ))).2).2).2).2).2;
      let w323 := @Rules.Scale.right ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ)) (2⁻¹) false 1 2 (@Rules.Scale.inv 2
          false 2 1 (@Rules.Scale.nat 2));
      let w325 := testRev (minusW (start w249)) (sP 2 (plusW w262)) (@Rules.Scale.linear ((Nat.cast P.A : ℝ) *
          (Nat.cast m : ℝ) * 2⁻¹) ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ)) false 1 1 w323);
      let w328 := @strongchainWS @RealTerm.zero ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ) * 2⁻¹) ((Nat.cast P.B.b :
          ℝ) ^ 1000 * ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))) (endLE w260 (minusW w262) 1 (sumW
          (testLE w266 w267 (w268.2.2.2.2.1 ((@strongRulesnat_rules P.A).1) ((@strongRulesnat_rules m).1)))
          w325) rfl) w243;
      let w330 := @strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) @RealTerm.zero
          (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) @RealTerm.zero)
          ((Nat.cast P.B.b : ℝ) ^ 1000 * ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ))) @RealTerm.zero
          (w301.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 1000 (@Rules.powEven 500)).1)) w328);
      let w333 := w268.1 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.A : ℝ))
          (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000) ((Nat.cast (P.B.b ^ 5000) : ℝ)) (w270.1
          (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w271.1 P.large)) (@RealTerm.eqGe
          ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w276)) (@RealTerm.eqGe ((Nat.cast P.A :
          ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w280)) (@strongRealTermnotLe ((Nat.cast m : ℝ)) @RealTerm.zero
          (@strongrevLe (@RealTerm.le ((Nat.cast m : ℝ)) @RealTerm.zero) ((Nat.cast P.B.b : ℝ) ^ 1200 *
          (Nat.cast m : ℝ)) @RealTerm.zero (w289.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 1200
          (@Rules.powEven 600)).1)) w330));
      let w342 := step (step w240);
      let w344 := step (step w342);
      let w346 := plusW (step w344);
      endW (sumW (sumW (sumW (sumW (mulW 99 (strongTest (minusW w229) (plusW w240) (@strongliftLt false
          ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ) * 2⁻¹) ((Nat.cast P.B.b : ℝ) ^ 1000 * ((Nat.cast P.B.b : ℝ) ^
          1200 * (Nat.cast m : ℝ))) w243 (strongEndLT w260 (minusW w262) 1 (sumW (strongTest w266 w267 w333)
          w325) rfl)))) (mulW 279999929 (strongTest (Pack.zeroM (Pack.Env.mk 1124245200 (Pack.up 1124245200
          (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200
          (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200
          (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200 (Pack.up 1124245200
          (Pack.up 1124245200 1))))))))))))))))) w124)) w346 @strongRulesone_rule))) (sumW (strongTest (sM 100
          (minusW (step w342))) (sP 70 w346) @strongRuleslog_two_false.2) (mulW 99 (testRev (minusW (step w229))
          (plusW w234) (@Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w280)))))
          (sumW (sumW (mulW 279999 (testRev (minusW (step w240)) (plusW w342) w271.2)) (mulW 99 (testRev (minusW
          (step w236)) (plusW (step w229)) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast
          P.B.b : ℝ) ^ 5000) w276)))) (sumW (mulW 279999 (testRev (sM 1000 (minusW (step w344))) (plusW (step
          w240)) (@Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000)))) (mulW 99 (testRev (sM 5000
          (minusW w236)) (plusW (step w236)) w270.2.1))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW (step
          w238)) (sP 1000 (plusW w236)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 1000
          rfl).2).2).1))) (mulW 99 (testEq (minusW w232) (sP 1200 (plusW w236)) ((((@strongRulesnpowLit false
          ((Nat.cast P.B.b : ℝ)) 1200 rfl).2).2).1)))) (sumW (mulW 99 (testRev (nM (plusW w344)) (plusW (start
          w124)) (@Rules.Scale.Kinv false 2))) (mulW 99 (testEq (minusW w344) (plusW (step w342))
          (@Rules.Scale.K2 false))))) (sumW (sumW (mulW 279999 (testLE (minusW w342) (plusW w236) (@strongliftLe
          false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w271.1))) (mulW 99 (testEq (minusW w240) (aP (plusW
          (step w238)) (plusW w238)) (w301.2.2.2.2.2.1 w328)))) (sumW (mulW 99 (testEq (minusW w238) (aP (plusW
          w232) (plusW (step w232))) (w289.2.2.2.2.2.1 w330))) (sumW (mulW 99 (testRev (aM (minusW w234) (minusW
          (step w232))) (plusW (step w234)) (w268.2.2.2.2.2.2.2.2.2.2.1 w333))) (mulW 99 (testRev (aM (minusW
          (step w234)) (minusW (start w124))) (plusW w229) ((@strongRulesScalelift false ((Nat.cast P.A : ℝ) *
          (Nat.cast m : ℝ) * 2⁻¹) ((Nat.cast P.A : ℝ) * (Nat.cast m : ℝ)) false 1 2 w323 rfl).1 w333))))))))
          rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩

end Config

open Probe Instructions Filter

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
/-- Construct column instructions from a hypothetical lift,
contradicting the column obstruction. -/
theorem NoLift.assemblyStep (stop : NoColumn) : NoLift := by
  have big : ∀ᶠ s : ℕ in atTop, Real.exp 1000 ≤ s :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [stop, big] with s stop hb
  intro B he v S κ ha pad href hs
  have large : Real.exp 1000 ≤ B.b := by
    rw [← he] at hb
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_self_pow (by decide) _).trans v.b_low))
  have hn : 2 ≤ B.n := v.m_low.trans (v.m_lt_U.trans v.U_lt_n).le
  obtain ⟨cost,hcost,hdeck⟩ := S.decks
  let A := B.b ^ 5000
  have hA : 2 ≤ A := by exact (Classical.byContradiction (fun hyp0 =>
      let w26 := @Rules.L false ((Nat.cast B.b : ℝ));
      let w32 := @Rules.L false ((Nat.cast B.b : ℝ) ^ 5000);
      let w39 := stack w26 (stack w32 (stack 1 (@Pack.Slots.nil 1312030982144)));
      let w72 := @RealTerm.scale 1000 1;
      let w74 := step (start w39);
      let w90 := @Rules.L false (Real.exp 1000);
      let w94 := @strongRulesexp_false 1000;
      let w108 := plusW (step w74);
      let w134 := start (stack w32 (stack ((Nat.cast B.b : ℝ) ^ 5000) (stack 1 (@Pack.Slots.nil 4456456))));
      let w138 := step (step w134);
      let w175 := start (stack ((Nat.cast (B.b ^ 5000) : ℝ)) (stack 2 (stack 1 (@Pack.Slots.nil 16))));
      let w178 := step (step w175);
      endW (sumW (sumW (mulW 327679999 (testLE (sM 1000 (minusW (step w74))) (plusW (start w39)) (@chainWW w72
          w90 w26 (@chainWW w72 1000 w90 (@RealTerm.eqGe 1000 w72 (@Rules.Scale.linear 1000 1 false 1000 0
          (@Rules.Scale.nat 1000))) (@RealTerm.eqGe w90 1000 w94.2)) (@strongliftLe false (Real.exp 1000)
          ((Nat.cast B.b : ℝ)) large w94.1)))) (strongTest (sM 65536 (minusW w74)) (sP 1048577 w108)
          (strongEndLT (sP 65536 (plusW w134)) (sM 1048577 (minusW w138)) 0 (sumW (testLE (minusW (step w134))
          (plusW w138) (@chainWW ((Nat.cast B.b : ℝ) ^ 5000) ((Nat.cast (B.b ^ 5000) : ℝ)) 1 (@RealTerm.eqGe
          ((Nat.cast (B.b ^ 5000) : ℝ)) ((Nat.cast B.b : ℝ) ^ 5000) (@Rules.nat_pow B.b 5000)) (endLE (plusW
          w175) (minusW w178) 0 (sumW (testLE (minusW (step w175)) (sP 2 (plusW w178)) (@RealTerm.eqLe 2
          (@RealTerm.scale 2 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)))) (testLE (aM (minusW
          w175) (minusW w178)) (plusW (step w175)) ((@strongAsymnatNLe 2 (B.b ^ 5000) hyp0).2))) rfl)))
          (strongTest (sM 65536 (minusW w134)) (aP (plusW (step w134)) (sP 1048576 (plusW w138)))
          (((@strongRuleslog_rules false ((Nat.cast B.b : ℝ) ^ 5000)).2).1 ((@strongRulespowEvenRules ((Nat.cast
          B.b : ℝ)) 5000 (@Rules.powEven 2500)).1)))) rfl))) (sumW (mulW 327678951422 (strongTest (Pack.zeroM
          (Pack.Env.mk 1312030982144 (Pack.up 1312030982144 (Pack.up 1312030982144 (Pack.up 1312030982144 1)))
          w39)) w108 @strongRulesone_rule)) (mulW 65535 (testRev (sM 5000 (minusW (start w39))) (plusW w74)
          ((((@strongRulesnpowLit false ((Nat.cast B.b : ℝ)) 5000 rfl).2).2).1))))) rfl))
  obtain ⟨deck,works⟩ := hdeck hn hA
  let P : Config := ⟨B,v,large,S,κ,ha,pad,href,hs,A,rfl,hA,cost,hcost,deck,works,_,rfl⟩
  obtain ⟨_, ⟨C,hC⟩, bad⟩ :=
    (P.issues.frequent.and_eventually (stop P.B he.symm P.valid P.s.β P.wtMax)).exists
  exact bad C hC

end OAI.NumberTheory.Transcendence.Exponential.Lift

end
end
