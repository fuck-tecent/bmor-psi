import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports
import Conjectures.Goldbach.BealValuationHeight.Repair
import Conjectures.Goldbach.BealValuationHeight.Move
import Conjectures.Goldbach.BealValuationHeight.Network

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

open OAI.NumberTheory.Transcendence.Arith.SclHeight
-- OAI.NumberTheory.ABC.Effective.Fold.SimultaneousTransport
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    (by 
      exact (Classical.byContradiction (fun hc0 => by
        let z1 := (pc (r.pad) (@Pack.Slots.nil 4))
        let z2 := (pf z1)
        let z5 := (@chainWS _ _ _ (@chainWW _ _ _ (@Rules.powEvenRules (p.X) (100) (@Rules.powEven 50)).1 (r.bounds).2.2.2.2.2.1) (@Asym.realNLe (p.X ^ 100) (r.pad) (hc0)))
        let z12 := (@Pack.finish _ _ _ _ (ppSum (ppLt (@Pack.zeroM (@Pack.Env.mk 4 (@Pack.up 4 1) z1)) (pa z2) (@chainSW _ _ _ z5 (r.bounds).2.2.2.2.2.1)) (ppLe (pm z2) (@Pack.zeroP (@Pack.Env.mk 4 (@Pack.up 4 1) z1)) (@RealTerm.notLt (@RealTerm.zero) (r.pad) (@revLt (@RealTerm.lt (@RealTerm.zero) (r.pad)) (@Rules.L false (r.pad)) (@Rules.L false (p.X ^ 100)) (@liftLt (false) (r.pad) (p.X ^ 100) (@Asym.realNLe (p.X ^ 100) (r.pad) (hc0))) (@liftLe (false) (p.X ^ 100) (r.pad) (r.bounds).2.2.2.2.2.1 z5))))) (by decide +kernel))
        exact z12))) (by 
      exact (Classical.byContradiction (fun hc0 => by
        let z10 := (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 9765625 1) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc (@Rules.Scale.K false 10000000000 1) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (2)) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (1) (pc (@Rules.L false (2 * p.X ^ 100)) (@Pack.Slots.nil 412917888188442256524)))))))))))
        let z20 := (pc (@Rules.L false (r.pad)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (p.X ^ 101)) (pc (@Rules.L false (p.X ^ 100)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.L false (p.X)) (pc (@Rules.Scale.K false 5 1) z10))))))))))
        let z21 := (pf z20)
        let z23 := (pt z21)
        let z24 := (pt z23)
        let z25 := (pt z24)
        let z26 := (pt z25)
        let z27 := (pt z26)
        let z28 := (pt z27)
        let z29 := (pt z28)
        let z30 := (pt z29)
        let z31 := (pt z30)
        let z32 := (pt z31)
        let z33 := (pt z32)
        let z34 := (pt z33)
        let z35 := (pt z34)
        let z36 := (pt z35)
        let z37 := (pt z36)
        let z38 := (pt z37)
        let z39 := (pt z38)
        let z40 := (pt z39)
        let z41 := (pt z40)
        let z43 := (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)
        let z51 := (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 1))))))))))))
        let z57 := (pa z40)
        let z58 := (ppMul 29450792075159142330 (ppLt (@Pack.zeroM (@Pack.Env.mk 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 (@Pack.up 412917888188442256524 z51)))))))) z20)) z57 (@Rules.one_rule)))
        let z72 := (pa z30)
        let z84 := (pm z38)
        let z85 := (pa z32)
        let z89 := (ppSum (ppSum (ppSum (ppMul 99 (ppLe (pm z21) (pa z41) (@liftLe (false) (r.pad) (2 * p.X ^ 100) (r.bounds).2.2.2.2.2.2 (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (100) (by decide +kernel)).2.1 z43) (r.bounds).2.2.2.2.2.1)))) z58) (ppSum (ppMul 427819007999999998 (ppLt (ppSM 69 (pm z40)) (ppSP 100 (pa z38)) (@Rules.log_two_false).1)) (ppSum (ppMul 65535999999 (ppRev (pm z37) (pa z39) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 99 (ppRev (pm z34) (pa z35) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2))))) (ppSum (ppSum (ppMul 99 (ppEq (pm z27) (ppSP 100 z72) (@Rules.npowLit (false) (p.X) (100) (by decide +kernel)).2.2.1)) (ppMul 99 (ppRev (ppSM 101 (pm z30)) (pa z26) (@Rules.npowLit (false) (p.X) (101) (by decide +kernel)).2.2.1))) (ppSum (ppMul 4294967295999999 (ppRev (ppSM 300 (pm z28)) (pa z25) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1)) (ppSum (ppMul 6553599 (ppRev (ppSM 10000 (pm z23)) (pa z24) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1)) (ppMul 12884901887999999899 (ppRev z84 z85 (@Rules.Scale.K2 (false))))))))
        let z110 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z111 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z110)
        let z112 := (pf z110)
        let z114 := (pt z112)
        let z123 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z111) (pm z112) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z111) (pa z114) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z114)) (pa z112) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z126 := (ppSum (ppMul 1288490188799999999 (ppRev (ppAM (ppSM 10 (pm z32)) (pm z33)) (pa z36) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel)))) (ppSum (ppMul 1288490188799999999 (ppRev (ppSM 10 (pm z31)) (pa z33) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))) (ppMul 1288490188799999999 (ppLe (pm z29) (pa z28) z123))))
        let z155 := (ppSum (ppMul 99 (ppLt (ppSM 65536 (pm z24)) (ppAP (pa z34) (ppSP 1048576 z57)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))) (ppSum (ppMul 99 (ppLt (pm z26) (pa z21) (@liftLt (false) (p.X ^ 101) (r.pad) (@Asym.realNLe (r.pad) (p.X ^ 101) (hc0)) ((@Rules.npowLit (false) (p.X) (101) (by decide +kernel)).2.1 z43)))) (ppMul 99 (ppEq (pm z41) (ppAP (pa z27) z85) ((@Rules.Scale.lift (false) (2 * p.X ^ 100) (p.X ^ 100) (false) 2 1 (@Rules.Scale.left (2) (p.X ^ 100) (false) 2 1 (@Rules.Scale.nat 2)) (by decide +kernel)).1 ((@Rules.npowLit (false) (p.X) (100) (by decide +kernel)).2.1 z43))))))
        let z156 := (ppSum (ppSum (ppMul 65535999999 (ppLe (pm z39) (pa z23) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppSum (ppMul 99 (ppLe (pm z35) z72 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1))) (ppMul 65535999999 (ppLt (ppSM 65536 (pm z25)) (ppAP (pa z37) (ppSP 1048576 z57)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))))) z155)
        let z158 := (@Pack.finish _ _ _ _ (ppSum z89 (ppSum (ppSum (ppSum (ppMul 50331647999999999 (ppLe (ppSM 594 z84) (ppSP 256 (pa z31)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1)) (ppMul 1288490188799999999 (ppRev (pm z36) (pa z29) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))) z126) z156)) (by decide +kernel))
        exact z158)))
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
