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
-- Arithmetic certificate for gainPos. The evt hypotheses come from Asym.natTop.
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
theorem bound_gainPos
    (z : ℕ)
    (m : ℕ)
    (evt138 : Asym.Wide true (@Asym.costOf 1048576 1) 3 (rc z))
    (evt218 : Asym.Wide true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 (rc m)) :
    0 < Real.sqrt (rc z) * (rc z) ^ 2 * (rc (m * 2 ^ m)) := by
  exact (
    let raa := (rc z);
    let rab := (rc m);
    let rac := (rc (2 ^ m));
    let rad := (rc (m * 2 ^ m));
    let waa := stack (√raa * raa ^ 2) (@Pack.Slots.nil 4);
    let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
    let wac := @RealTerm.zero;
    let wad := @Asym.costOf 1048576 1;
    let wae := @Pack.Slots.nil 4194308;
    let waf := stack wad (stack 1 wae);
    let wag := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waf;
    let wah := step (start waf);
    let wai := endLT (Pack.zeroP wag) (minusW (start waf)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wag) (plusW wah) @Rules.one_rule)) (testLE (sM 1048576 (minusW wah)) (plusW (start waf)) ((@Asym.costSpecs wad 1048576 1 (@RealTerm.reflex wad)).1))) rfl;
    let waj := @chainWS wac wad (raa) (@RealTerm.weaken wac wad wai) (@Asym.wideHead true wad 3 (raa) (id evt138));
    let wak := @Monomial.Proof.single (raa ^ 2);
    let wal := @Monomial.Proof.single (√raa);
    let wam := @RealTerm.lt wac (√raa * raa ^ 2);
    let wan := @Asym.costOf 1048576 wad;
    let wao := stack wan (stack wad wae);
    let wap := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wao;
    let waq := step (start wao);
    Classical.byContradiction (fun hB244 => endW (sumW (testLT (Pack.zeroM wab) (plusW (start waa)) (@chainSW wac (raa ^ 2 * max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) ((@Rules.mul_rules true (raa ^ 2) (max 0 raa ^ (1 / 2))).1 (((@Rules.npowLit true (raa) 2
       rfl).2).1 waj) (((@Rules.rpow_rules true (max 0 raa) (1 / 2)).2).1 (@chainSW wac (raa) (max 0 raa) waj (((@Rules.max_rules 0 (raa)).2).1)))) (@RealTerm.eqGe (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) (@Monomial.Proof.dist (raa ^ 2) (√raa) (max 0
       raa ^ (1 / 2)) (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) (@Monomial.Proof.join (raa ^ 2 * √raa) (√raa * raa ^ 2) (√raa * (raa ^ 2 * 1)) (@Monomial.Proof.merge (raa ^ 2) (√raa) (raa ^ 2 * 1) (√raa * 1) (√raa * (raa ^ 2 * 1)) wak wal
       (@Monomial.Proof.takeR (√raa) (raa ^ 2 * 1) 1 (raa ^ 2 * 1) (@Monomial.Proof.right (raa ^ 2 * 1)))) (@Monomial.Proof.merge (√raa) (raa ^ 2) (√raa * 1) (raa ^ 2 * 1) (√raa * (raa ^ 2 * 1)) wal wak (@Monomial.Proof.takeL (√raa) 1 (raa ^ 2 * 1) (raa ^ 2 *
       1) (@Monomial.Proof.left (raa ^ 2 * 1))))) (@Monomial.Proof.rfl' (raa ^ 2 * max 0 raa ^ (1 / 2))) (@Rules.sqrt_rule (raa)))))) (testLE (minusW (start waa)) (Pack.zeroP wab) (@RealTerm.notLt wac (√raa * raa ^ 2) (@revLt wam wac (√raa * raa ^ 2 * (rab *
       rac)) (@skipGuard wam (@RealTerm.lt wac (rab * rac)) (@RealTerm.lt wac (√raa * raa ^ 2 * (rab * rac))) ((@Rules.mul_rules true (√raa * raa ^ 2) (rab * rac)).1) ((@Rules.mul_rules true (rab) (rac)).1 (@chainWS wac wan (rab) (@RealTerm.weaken wac wan
       (endLT (Pack.zeroP wap) (minusW (start wao)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wap) (plusW waq) wai)) (testLE (sM 1048576 (minusW waq)) (plusW (start wao)) ((@Asym.costSpecs wan 1048576 wad (@RealTerm.reflex wan)).1))) rfl)) (@Asym.wideHead true
       wan 3 (rab) (id evt218))) (@chainSW wac ((rc 2) ^ m) (rac) ((@Rules.npowTwo ((rc 2)) m (Eq.refl (rc 2))).1) (@RealTerm.eqGe (rac) ((rc 2) ^ m) (@Rules.nat_pow 2 m))))) (@chainWW (√raa * raa ^ 2 * (rab * rac)) (√raa * raa ^ 2 * rad) wac (@RealTerm.eqGe
       (√raa * raa ^ 2 * rad) (√raa * raa ^ 2 * (rab * rac)) (@Monomial.Proof.dist (√raa * raa ^ 2) (rad) (rab * rac) (√raa * raa ^ 2 * rad) (√raa * raa ^ 2 * (rab * rac)) (@Monomial.Proof.rfl' (√raa * raa ^ 2 * rad)) (@Monomial.Proof.rfl' (√raa * raa ^ 2 *
       (rab * rac))) (@Rules.nat_mul m (2 ^ m)))) (@Asym.realNLt 0 (√raa * raa ^ 2 * rad) hB244)))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME
