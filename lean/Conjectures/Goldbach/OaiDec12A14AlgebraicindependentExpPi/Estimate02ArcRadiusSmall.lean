import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part014Lindemann

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
-- Arithmetic certificate for arcRadiusSmall. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n



set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_arcRadiusSmall
    (z : ℕ)
    (evt270 : Asym.Wide true (@Asym.costOf 1048576 (@Rules.Scale.K true 8 1)) 3 (rc z)) :
    ((rc (z ^ 40)))⁻¹ ≤ 1 / 8 := by
  exact (
    let raa := (rc (z ^ 40));
    let rab := (rc z);
    let waa := @Rules.L true (1 * 8⁻¹);
    let wab := stack 1 (stack (@Rules.L true ((raa)⁻¹)) (@Pack.Slots.nil 503316488));
    let wac := stack waa wab;
    let wad := step (start wac);
    let wae := @Rules.L true (raa);
    let waf := start (stack wae wab);
    let wag := step (step waf);
    let wah := @Rules.L true (rab ^ 40);
    let wai := @Rules.L true (rab);
    let waj := start (stack wai (stack wah (stack 1 (@Pack.Slots.nil 503316644))));
    let wak := step (step waj);
    let wal := @Rules.Scale.K true 8 1;
    let wam := @Asym.costOf 1048576 wal;
    let wan := start (stack wal (stack wam (stack 1 (@Pack.Slots.nil 16777220))));
    let wao := step (step wan);
    let wap := @Rules.Scale.K true 2 1;
    let waq := start (stack wap (stack wal (stack 1 (@Pack.Slots.nil 28))));
    let war := step (step waq);
    let was := minusW (step waq);
    let wat := @Rules.L true 2;
    let wau := @Rules.Scale.linear wat 1 false 1 0 @Rules.Scale.logTwo;
    let wav := @Rules.Scale.K2 true;
    let waw := plusW (step waq);
    let wax := @Rules.Scale.Kpower true 8 3 2 rfl;
    let way := @Rules.Scale.K true 1 8;
    let waz := start (stack wal (stack way (stack 1 (@Pack.Slots.nil 20))));
    let waA := step (step waz);
    let waB := @Rules.Scale.mul 1 (8⁻¹) false 1 1 false 1 8 @Rules.Scale.one (@Rules.Scale.inv 8 false 8 1 (@Rules.Scale.nat 8));
    let waC := @Rules.one_rule;
    let waD := stack (1 * 8⁻¹) (stack 1 (@Pack.Slots.nil 36));
    let waE := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) waD;
    let waF := step (start waD);
    Classical.byContradiction (fun hB414 => endW (sumW (sumW (testLT (minusW (step wad)) (sM 125829120 (minusW wad)) (endLT (plusW wag) (nM (sP 125829120 (plusW (step waf)))) 0 (sumW (testLT (sM 125829120 (minusW (step waf))) (plusW waf) (@chainSW
       (@RealTerm.scale 125829120 1) wah wae (endLT (sP 125829120 (plusW wak)) (minusW (step waj)) 0 (sumW (mulW 39 (testLT (sM 3145728 (minusW wak)) (plusW waj) (@chainWS (@RealTerm.scale 3145728 1) wam wai (endLE (sP 3145728 (plusW wao)) (minusW (step wan))
       0 (sumW (mulW 1048575 (testLE (sM 3 (minusW wao)) (plusW wan) (endLE (sP 3 (plusW war)) was 0 (sumW (mulW 2 (testLE (minusW war) (plusW waq) (@chainWW 1 wat wap (@RealTerm.eqGe wat 1 wau) (@RealTerm.eqGe wap wat wav)))) (testRev (sM 3 (minusW waq)) waw
       wax)) rfl))) (testLE (sM 1048576 (minusW wan)) (plusW (step wan)) ((@Asym.costSpecs wam 1048576 wal (@RealTerm.reflex wam)).1))) rfl) (@Asym.wideHead true wam 2 wai (@Asym.wideTail true wam 2 (rab) (id evt270)))))) (testRev (sM 40 (minusW waj)) (plusW
       (step waj)) ((((@Rules.npowLit true (rab) 40 rfl).2).2).1))) rfl) (@RealTerm.eqGe wae wah (@Rules.compareEq true (raa) (rab ^ 40) (@Rules.nat_pow z 40))))) (testEq (minusW wag) (minusW waf) ((@Rules.inv_rules true (raa)).1))) rfl)) (testLE (nM (sP 3
       (plusW wad))) (plusW (start wac)) (@chainWW (@RealTerm.neg (@RealTerm.scale 3 1)) way waa (endLE (sM 3 (minusW waA)) (minusW (step waz)) 0 (sumW (testLE (minusW waz) (sP 3 (plusW waA)) (endLE waw (sM 3 (minusW war)) 0 (sumW (mulW 2 (testLE (minusW waq)
       (plusW war) (@chainWW wap wat 1 (@RealTerm.eqLe wap wat wav) (@RealTerm.eqLe wat 1 wau)))) (testEq was (sP 3 (plusW waq)) wax)) rfl)) (testRev (nM (plusW waz)) (plusW (step waz)) (@Rules.Scale.Kinv true 8))) rfl) (@RealTerm.eqGe waa way
       (@Rules.Scale.liftUnit true (1 * 8⁻¹) false 1 8 waB))))) (sumW (mulW 125829116 (testLT (Pack.zeroM (Pack.Env.mk 503316488 (Pack.up 503316488 (Pack.up 503316488 (Pack.up 503316488 1))) wac)) (plusW wad) waC)) (testLT (minusW (start wac)) (plusW (step
       wad)) (@liftLt true (1 * 8⁻¹) ((raa)⁻¹) (@Asym.realNLe ((raa)⁻¹) (1 / 8) hB414) (endLT (Pack.zeroP waE) (minusW (start waD)) 7 (sumW (testLT (Pack.zeroM waE) (plusW waF) waC) (testRev (minusW waF) (sP 8 (plusW (start waD))) (@Rules.Scale.linear (1 *
       8⁻¹) 1 false 1 7 waB))) rfl))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME
