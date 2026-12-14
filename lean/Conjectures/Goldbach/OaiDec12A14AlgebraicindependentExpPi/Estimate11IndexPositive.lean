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
-- Arithmetic certificate for indexPositive. The evt hypotheses come from Asym.natTop.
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
theorem bound_indexPositive
    (m : ℕ)
    (evt179 : Asym.Wide true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 (rc m)) :
    1 ≤ m * 2 ^ m := by
  exact (
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc m);
    let rab := (rc (2 ^ m));
    let waa := stack (raa * rab) (@Pack.Slots.nil 4);
    let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
    let wac := @RealTerm.zero;
    let wad := stack ((rc 1)) (stack ((rc count9)) (stack 1 (@Pack.Slots.nil 12)));
    let wae := step (start wad);
    let waf := @Asym.costOf 1048576 1;
    let wag := @Asym.costOf 1048576 waf;
    let wah := @Pack.Slots.nil 4194308;
    let wai := stack wag (stack waf wah);
    let waj := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wai;
    let wak := step (start wai);
    let wal := stack waf (stack 1 wah);
    let wam := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wal;
    let wan := step (start wal);
    Classical.byContradiction (fun hB199 => endW (sumW (testLE (minusW (start waa)) (Pack.zeroP wab) (@chainWW (raa * rab) ((rc count9)) wac (@RealTerm.eqGe ((rc count9)) (raa * rab) (@Rules.nat_mul m (2 ^ m))) (endLE (plusW wae) (Pack.zeroM (Pack.Env.mk 12
       (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wad)) 0 (sumW (testLE (minusW (start wad)) (plusW (step wae)) (@RealTerm.eqLe ((rc 1)) 1 (@Rules.Scale.linear ((rc 1)) 1 false 1 0 (@Rules.Scale.nat 1)))) (testLE (aM (minusW wae) (minusW (step wae))) (plusW
       (start wad)) ((@Asym.natNLe 1 count9 hB199).2))) rfl))) (testLT (Pack.zeroM wab) (plusW (start waa)) ((@Rules.mul_rules true (raa) (rab)).1 (@chainWS wac wag (raa) (@RealTerm.weaken wac wag (endLT (Pack.zeroP waj) (minusW (start wai)) 0 (sumW (mulW
       1048575 (testLT (Pack.zeroM waj) (plusW wak) (endLT (Pack.zeroP wam) (minusW (start wal)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wam) (plusW wan) @Rules.one_rule)) (testLE (sM 1048576 (minusW wan)) (plusW (start wal)) ((@Asym.costSpecs waf 1048576 1
       (@RealTerm.reflex waf)).1))) rfl))) (testLE (sM 1048576 (minusW wak)) (plusW (start wai)) ((@Asym.costSpecs wag 1048576 waf (@RealTerm.reflex wag)).1))) rfl)) (@Asym.wideHead true wag 3 (raa) (id evt179))) (@chainSW wac ((rc 2) ^ m) (rab)
       ((@Rules.npowTwo ((rc 2)) m (Eq.refl (rc 2))).1) (@RealTerm.eqGe (rab) ((rc 2) ^ m) (@Rules.nat_pow 2 m)))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME
