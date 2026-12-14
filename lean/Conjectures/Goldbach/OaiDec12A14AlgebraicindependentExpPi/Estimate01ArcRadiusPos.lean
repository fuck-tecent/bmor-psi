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
-- Arithmetic certificate for arcRadiusPos. The evt hypotheses come from Asym.natTop.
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
theorem bound_arcRadiusPos
    (z : ℕ)
    (evt156 : Asym.Wide true (@Asym.costOf 1048576 2) 3 (rc z)) :
    0 < ((rc (z ^ 40)))⁻¹ := by
  exact (
    let raa := (rc (z ^ 40));
    let rab := (rc z);
    let waa := @Rules.L true (rab);
    let wab := @Rules.L true (rab ^ 40);
    let wac := stack waa (stack wab (stack 1 (@Pack.Slots.nil 335544484)));
    let wad := step (start wac);
    let wae := @Asym.costOf 1048576 2;
    let waf := start (stack wae (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wag := step (step waf);
    let wah := Pack.Env.mk 335544484 (Pack.up 335544484 (Pack.up 335544484 (Pack.up 335544484 1))) wac;
    let wai := @Rules.L true (raa);
    let waj := @RealTerm.zero;
    Classical.byContradiction (fun hB202 => endW (sumW (sumW (mulW 39 (testLT (sM 2097152 (minusW (step wad))) (plusW (start wac)) (@chainWS (@RealTerm.scale 2097152 1) wae waa (endLE (sP 2097152 (plusW wag)) (minusW waf) 0 (sumW (mulW 1048575 (testLE (sM 2
       (minusW wag)) (plusW (step waf)) (@RealTerm.eqGe 2 (@RealTerm.scale 2 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))))) (testLE (sM 1048576 (minusW (step waf))) (plusW waf) ((@Asym.costSpecs wae 1048576 2 (@RealTerm.reflex wae)).1))) rfl)
       (@Asym.wideHead true wae 2 waa (@Asym.wideTail true wae 2 (rab) (id evt156)))))) (testLE (minusW wad) (Pack.zeroP wah) (@chainWW wab wai waj (@RealTerm.eqGe wai wab (@Rules.compareEq true (raa) (rab ^ 40) (@Rules.nat_pow z 40))) (@RealTerm.eqLe wai waj
       ((@Rules.log_rules true (raa)).1 (@RealTerm.notLt waj (raa) (@revLt (@RealTerm.lt waj (raa)) waj ((raa)⁻¹) (((@Rules.inv_rules true (raa)).2).1) (@Asym.realNLt 0 ((raa)⁻¹) hB202))) ((@Rules.nat_rules (z ^ 40)).1)))))) (sumW (mulW 83886079 (testLT
       (Pack.zeroM wah) (plusW (step wad)) @Rules.one_rule)) (testRev (sM 40 (minusW (start wac))) (plusW wad) ((((@Rules.npowLit true (rab) 40 rfl).2).2).1)))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME
