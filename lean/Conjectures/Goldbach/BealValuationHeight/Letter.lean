import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports
import Conjectures.Goldbach.BealValuationHeight.BoxMatch
import Conjectures.Goldbach.BealValuationHeight.LetterBound

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

open OAI.NumberTheory.Transcendence.Arith.SclHeight
-- OAI.NumberTheory.ABC.Effective.Fold.CongruenceBridge
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite
section

variable {p : Params} {L : ℝ} {m ν : ℕ}


variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)
include hL hm fit
variable (hP : P.Strong p.σ.a p.q)
include hP

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma letter (ℓ : p.primes) :
    ∀ a ∈ alphabet p.s ℓ (p.X ^ 20),
      Match (fun b : (Box p.s L × Slot m ν) => b.1.val) (fun b => b.1.val * a) (1 / p.X ^ 70) ∧
      IdTrip P ℓ (fun b : (Box p.s L × Slot m ν) => b.1.val) (fun b => b.1.val * a)
        (p.q * p.X ^ 150) ((1 / p.X ^ 70) + 2 * (1 / p.X ^ 70)) := by
  rintro _ ⟨i, t, ht, hd, rfl⟩
  have hW : 0 ≤ (p.X ^ 20) := pow_nonneg p.X_pos.le _
  refine ⟨match_batch (fun _ => stable hL (Tiny.simple i hW ht)), ?_⟩

  have offsets : Match (fun b : (Box p.s L × Slot m ν) => b.1.val)
      (fun b => b.1.val * simple i (b.2.1.val : ℤ)) (1 / p.X ^ 70) := by
    refine match_batch fun j => ?_
    change Match Box.val (fun g : Box p.s L => g.val * simple i (j.1.val : ℤ)) (1 / p.X ^ 70)
    refine stable hL (Tiny.simple i hW ?_)
    exact (Classical.byContradiction (fun hc0 => by
      let z12 := (pc (@Rules.L false ((m : ℝ))) (pc (@Rules.L false (↑↑j.1)) (pc (@Rules.L false (p.X ^ 80)) (pc (@Rules.L false ((p.X ^ 80)⁻¹)) (pc (@Rules.Scale.K false 3 1) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (1 * (p.X ^ 80)⁻¹)) (pc (@Rules.L false (2)) (pc (@Rules.L false (p.X ^ 20)) (pc (@Rules.Scale.K false 12 1) (pc (1) (@Pack.Slots.nil 69267669445663338253178485716))))))))))))
      let z22 := (pc (@Rules.L false (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹)) (pc (@Rules.Scale.K false 5 1) (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false (10 ^ 10)) z12))))))))))
      let z33 := (pc (@Rules.L false ((1 / p.X ^ 80) ^ 2)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (↑↑↑j.1)) (pc (@Rules.L false (|↑↑↑j.1|)) (pc (p.X ^ 20) (pc (@Rules.L false (Real.exp (p.X ^ 20))) (pc (@Rules.L false (((1 / p.X ^ 80) ^ 2)⁻¹)) (pc (@Rules.L false (12 * (p.s : ℝ) ^ 2)) z22)))))))))))
      let z34 := (pc (@Rules.L false ((p.s : ℝ) ^ 2)) z33)
      let z35 := (pf z34)
      let z36 := (pt z35)
      let z37 := (pt z36)
      let z38 := (pt z37)
      let z39 := (pt z38)
      let z40 := (pt z39)
      let z41 := (pt z40)
      let z42 := (pt z41)
      let z43 := (pt z42)
      let z44 := (pt z43)
      let z45 := (pt z44)
      let z46 := (pt z45)
      let z47 := (pt z46)
      let z48 := (pt z47)
      let z49 := (pt z48)
      let z50 := (pt z49)
      let z51 := (pt z50)
      let z52 := (pt z51)
      let z53 := (pt z52)
      let z54 := (pt z53)
      let z55 := (pt z54)
      let z56 := (pt z55)
      let z57 := (pt z56)
      let z58 := (pt z57)
      let z59 := (pt z58)
      let z60 := (pt z59)
      let z61 := (pt z60)
      let z63 := (pt z61)
      let z64 := (pt z63)
      let z65 := (pt z64)
      let z66 := (pa z65)
      let z73 := (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 1))))))))))
      let z78 := (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 z73))))))))))
      let z83 := (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 z78))))))))))
      let z86 := (pt z65)
      let z87 := (pt z86)
      let z88 := (pt z87)
      let z89 := (pa z88)
      let z91 := (ppSum (ppMul 49 (ppLe (ppSM 256 (pm z61)) (ppSP 406 z66) (@Rules.Scale.enclose (false) 3 256 405 406 (by decide +kernel) (by decide +kernel)).2)) (ppMul 4940419847938632391536841028 (ppLt (@Pack.zeroM (@Pack.Env.mk 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 (@Pack.up 69267669445663338253178485716 z83))) z34)) z89 (@Rules.one_rule))))
      let z112 := (ppSum (ppSum (ppMul 16775167999 (ppRev (pm z52) (pa z53) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)) (ppMul 12799 (ppRev (pm z43) (pa z44) (@Rules.exp_false (p.X ^ 20)).2))) (ppSum (ppMul 12799 (ppEq (pm z41) (pa z58) (@Rules.compareEq (false) (↑↑↑j.1) (↑↑j.1) (@Rules.int_nat (↑j.1))))) (ppMul 12799 (ppEq (pm z42) (pa z41) (@Rules.abs_rules (false) (↑↑↑j.1)).2.2.2.2.2))))
      let z129 := (pa z39)
      let z136 := (pa z63)
      let z146 := (pm z65)
      let z149 := (ppSum (ppSum (ppMul 12799 (ppEq (pm z35) (ppSP 2 z129) (@Rules.npowLit (false) ((p.s : ℝ)) (2) (by decide +kernel)).2.2.1)) (ppMul 12799 (ppRev (ppSM 2 (pm z64)) (pa z36) (@Rules.npowLit (false) (1 / p.X ^ 80) (2) (by decide +kernel)).2.2.1))) (ppSum (ppMul 12799 (ppEq (pm z87) (ppAP (ppSP 2 z136) (pa z61)) (@Rules.Scale.Kproduct (false) 12 2 2 3 (by decide +kernel) (by decide +kernel)))) (ppSum (ppMul 25599 (ppRev (pm z60) (pa z64) (@Rules.compareEq (false) (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))))) (ppMul 2161463938347171839999718399 (ppRev z146 z136 (@Rules.Scale.K2 (false)))))))
      let z150 := (ppSum (ppSum (ppSum (ppMul 720487979449057279999999 (ppRev (ppSM 300 (pm z39)) (pa z40) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1)) (ppMul 1099377410047999 (ppRev (ppSM 10000 (pm z37)) (pa z38) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1))) (ppSum (ppMul 12799 (ppEq (pm z45) (pm z36) (@Rules.inv_rules (false) ((1 / p.X ^ 80) ^ 2)).1)) (ppMul 838860799 (ppRev (ppSM 20 (pm z51)) (pa z86) (@Rules.npowLit (false) (p.X) (20) (by decide +kernel)).2.2.1)))) z149)
      let z155 := (pa z51)
      let z168 := (ppSum (ppSum (ppMul 25599 (ppRev (@Pack.negM _ _ _ (pa z59)) (pa z60) (@Rules.inv_rules (false) (p.X ^ 80)).1)) (ppMul 25599 (ppEq (pm z59) (ppSP 80 z155) (@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.2.1))) (ppSum (ppMul 216146393834717183999974399 (ppRev (pm z50) (pa z56) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppMul 216146393834717183999974399 (ppRev (ppAM (ppSM 10 (pm z63)) (pm z49)) (pa z50) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))))
      let z179 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z180 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z179)
      let z181 := (pf z179)
      let z183 := (pt z181)
      let z191 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z180) (pm z181) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z180) (pa z183) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z183)) (pa z181) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z198 := (ppSum (ppSum (ppMul 216146393834717183999974399 (ppRev (ppSM 10 (pm z48)) (pa z49) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))) (ppMul 8443218509168639999998999 (ppLe (ppSM 594 z146) (ppSP 256 (pa z48)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1))) (ppSum (ppMul 216146393834717183999974399 (ppLe (pm z56) z129 (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z191))) (ppMul 10993774100479999999 (ppLe (pm z55) (pa z37) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1)))))
      let z216 := (ppSum (ppMul 10993774100479999999 (ppLt (ppSM 65536 (pm z40)) (ppAP (pa z54) (ppSP 1048576 z89)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppMul 16775167999 (ppLt (ppSM 65536 (pm z38)) (ppAP (pa z52) (ppSP 1048576 z89)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))))
      let z225 := (@chainWS _ _ _ (@Rules.nat_rules (↑j.1)).1 (@Asym.natLt (↑j.1) (m) (j.1.isLt)).1)
      let z241 := (@liftLt (false) (↑↑j.1) ((m : ℝ)) (@Asym.natLt (↑j.1) (m) (j.1.isLt)).1 (@chainSW _ _ _ (@chainSW _ _ _ (@chainWS _ _ _ (@RealTerm.weaken (@RealTerm.zero) (Real.exp (p.X ^ 20)) (@Rules.exp_false (p.X ^ 20)).1) (@Asym.realNLe (|↑↑↑j.1|) (Real.exp (p.X ^ 20)) (hc0))) (@RealTerm.eqLe (|↑↑↑j.1|) (↑↑↑j.1) ((@Rules.abs_rules (false) (↑↑↑j.1)).2.2.2.1 (@chainWW _ _ _ (@Rules.nat_rules (↑j.1)).1 (@RealTerm.eqGe (↑↑↑j.1) (↑↑j.1) (@Rules.int_nat (↑j.1))))))) (@RealTerm.eqLe (↑↑↑j.1) (↑↑j.1) (@Rules.int_nat (↑j.1)))))
      let z250 := (ppSum (ppMul 12799 (ppEq (pm z47) (ppAP (pa z46) (pa z45)) ((@Rules.mul_rules (false) (12 * (p.s : ℝ) ^ 2) (((1 / p.X ^ 80) ^ 2)⁻¹)).2.2.2.2.2.2.2.2.2.2.1 (@chainSW _ _ _ z225 (hm))))) (ppSum (ppMul 12799 (ppLt (pm z58) (pa z57) z241)) (ppMul 12799 (ppEq (pm z46) (ppAP (pa z35) (pa z87)) ((@Rules.Scale.lift (false) (12 * (p.s : ℝ) ^ 2) ((p.s : ℝ) ^ 2) (false) 12 1 (@Rules.Scale.left (12) ((p.s : ℝ) ^ 2) (false) 12 1 (@Rules.Scale.nat 12)) (by decide +kernel)).1 ((@Rules.npowLit (false) ((p.s : ℝ)) (2) (by decide +kernel)).2.1 (@chainSW _ _ _ z191 (Params.bounds p).1)))))))
      let z252 := (ppSum (ppSum z168 z198) (ppSum (ppSum (ppSum (ppMul 16775167999 (ppLe (pm z53) z155 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1))) (ppMul 12799 (ppLt (pm z44) (pa z42) (@liftLt (false) (Real.exp (p.X ^ 20)) (|↑↑↑j.1|) (@Asym.realNLe (|↑↑↑j.1|) (Real.exp (p.X ^ 20)) (hc0)) (@Rules.exp_false (p.X ^ 20)).1)))) z216) (ppSum (ppSum (ppMul 12799 (ppLt (ppSM 65536 (pm z86)) (ppAP (pa z43) (ppSP 1048576 z89)) ((@Rules.log_rules (false) (p.X ^ 20)).2.1 (@Rules.powEvenRules (p.X) (20) (@Rules.powEven 10)).1))) (ppMul 12799 (ppLe (pm z57) (pa z47) (@liftLe (false) ((m : ℝ)) (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹) (hm) z225)))) z250)))
      exact (@Pack.finish _ _ _ _ (ppSum (ppSum (ppSum (ppSum z91 (ppSum (ppMul 71767357327933439999991040 (ppLt (ppSM 69 (pm z88)) (ppSP 100 z66) (@Rules.log_two_false).1)) (ppMul 10993774100479999999 (ppRev (pm z54) (pa z55) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)))) z112) z150) z252) (by decide +kernel))))
  refine IdTrip.rematch (· * simple i t) offsets (IdTrip.batch fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
  refine (hermite_idTrip fit P hP i g.val t ℓ (p.prime ℓ) ?_ hd).mono ?_ ?_
  · exact (Classical.byContradiction (fun hc0 => by
      let z12 := (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false (↑↑ℓ)) (pc (@Rules.L false ((m : ℝ))) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.L false (p.X ^ 80)) (pc (@Rules.L false ((p.X ^ 80)⁻¹)) (pc (@Rules.L false (2)) (pc (@Rules.Scale.K false 3 1) (pc (@Rules.Scale.K false 2 1) (pc (1) (@Pack.Slots.nil 2634217926055930883270312916))))))))))))
      let z22 := (pc (@Rules.L false (12 * (p.s : ℝ) ^ 2)) (pc (@Rules.L false (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹)) (pc (@Rules.L false (p.H)) (pc (@Rules.L false (p.X)) (pc (@Rules.L false (p.X ^ 1000)) (pc (@Rules.Scale.K false 5 1) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) z12))))))))))
      let z32 := (pc (@Rules.L false (1 * (p.X ^ 80)⁻¹)) (pc (@Rules.Scale.K false 12 1) (pc (@Rules.L false ((p.s : ℝ) ^ 2)) (pc (@Rules.L false ((1 / p.X ^ 80) ^ 2)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (p.H ^ 50)) (pc (@Rules.L false (((1 / p.X ^ 80) ^ 2)⁻¹)) z22))))))))))
      let z33 := (pf z32)
      let z34 := (pt z33)
      let z35 := (pt z34)
      let z36 := (pt z35)
      let z37 := (pt z36)
      let z38 := (pt z37)
      let z39 := (pt z38)
      let z40 := (pt z39)
      let z41 := (pt z40)
      let z42 := (pt z41)
      let z43 := (pt z42)
      let z44 := (pt z43)
      let z45 := (pt z44)
      let z46 := (pt z45)
      let z47 := (pt z46)
      let z48 := (pt z47)
      let z49 := (pt z48)
      let z50 := (pt z49)
      let z51 := (pt z50)
      let z52 := (pt z51)
      let z53 := (pt z52)
      let z54 := (pt z53)
      let z55 := (pt z54)
      let z56 := (pt z55)
      let z57 := (pt z56)
      let z58 := (pt z57)
      let z59 := (pt z58)
      let z60 := (pt z59)
      let z61 := (pt z60)
      let z63 := (pa z60)
      let z70 := (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 1))))))))))
      let z75 := (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 z70))))))))))
      let z80 := (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 z75))))))))))
      let z82 := (pt z61)
      let z83 := (pt z82)
      let z84 := (pa z83)
      let z108 := (ppSum (ppSum (ppSum (ppMul 49 (ppLe (ppSM 256 (pm z61)) (ppSP 406 z63) (@Rules.Scale.enclose (false) 3 256 405 406 (by decide +kernel) (by decide +kernel)).2)) (ppMul 187881917059319252123029828 (ppLt (@Pack.zeroM (@Pack.Env.mk 2634217926055930883270312916 (@Pack.up 2634217926055930883270312916 z80) z32)) z84 (@Rules.one_rule)))) (ppSum (ppMul 2729279917916159999991040 (ppLt (ppSM 69 (pm z83)) (ppSP 100 z63) (@Rules.log_two_false).1)) (ppMul 639999 (ppRev (pm z47) (pa z45) (@Rules.compareEq (false) (p.H) (p.X ^ 1000) (Params.bounds p).2.2.2.1))))) (ppSum (ppSum (ppMul 418088222719999999 (ppRev (pm z53) (pa z54) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 637951999 (ppRev (pm z49) (pa z52) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2))) (ppSum (ppMul 639999 (ppRev (ppSM 1000 (pm z46)) (pa z47) (@Rules.npowLit (false) (p.X) (1000) (by decide +kernel)).2.2.1)) (ppMul 12799 (ppRev (ppSM 50 (pm z45)) (pa z41) (@Rules.npowLit (false) (p.H) (50) (by decide +kernel)).2.2.1)))))
      let z120 := (pa z39)
      let z127 := (pa z82)
      let z138 := (pm z60)
      let z141 := (ppSum (ppSum (ppSum (ppMul 27399829764177919999999 (ppRev (ppSM 300 (pm z39)) (pa z40) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1)) (ppMul 41808822271999 (ppRev (ppSM 10000 (pm z37)) (pa z38) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1))) (ppSum (ppMul 12799 (ppEq (pm z42) (pm z36) (@Rules.inv_rules (false) ((1 / p.X ^ 80) ^ 2)).1)) (ppMul 12799 (ppEq (pm z35) (ppSP 2 z120) (@Rules.npowLit (false) ((p.s : ℝ)) (2) (by decide +kernel)).2.2.1)))) (ppSum (ppSum (ppMul 12799 (ppRev (ppSM 2 (pm z33)) (pa z36) (@Rules.npowLit (false) (1 / p.X ^ 80) (2) (by decide +kernel)).2.2.1)) (ppMul 12799 (ppEq (pm z34) (ppAP (ppSP 2 z127) (pa z61)) (@Rules.Scale.Kproduct (false) 12 2 2 3 (by decide +kernel) (by decide +kernel))))) (ppSum (ppMul 25599 (ppRev (pm z59) (pa z33) (@Rules.compareEq (false) (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))))) (ppMul 82199489292533759999718399 (ppRev z138 z127 (@Rules.Scale.K2 (false)))))))
      let z146 := (pa z46)
      let z159 := (ppSum (ppSum (ppMul 25599 (ppRev (@Pack.negM _ _ _ (pa z58)) (pa z59) (@Rules.inv_rules (false) (p.X ^ 80)).1)) (ppMul 25599 (ppEq (pm z58) (ppSP 80 z146) (@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.2.1))) (ppSum (ppMul 8219948929253375999974399 (ppRev (pm z51) (pa z57) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppMul 8219948929253375999974399 (ppRev (ppAM (ppSM 10 (pm z82)) (pm z50)) (pa z51) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))))
      let z170 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z171 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z170)
      let z172 := (pf z170)
      let z174 := (pt z172)
      let z182 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z171) (pm z172) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z171) (pa z174) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z174)) (pa z172) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z189 := (ppSum (ppSum (ppMul 8219948929253375999974399 (ppRev (ppSM 10 (pm z48)) (pa z50) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))) (ppMul 321091755048959999998999 (ppLe (ppSM 594 z138) (ppSP 256 (pa z48)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1))) (ppSum (ppMul 8219948929253375999974399 (ppLe (pm z57) z120 (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z182))) (ppMul 418088222719999999 (ppLe (pm z54) (pa z37) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1)))))
      let z198 := (ppSum (ppMul 637951999 (ppLe (pm z52) z146 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1))) (ppMul 418088222719999999 (ppLt (ppSM 65536 (pm z40)) (ppAP (pa z53) (ppSP 1048576 z84)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))))
      let z206 := (@chainWS _ _ _ (@Rules.nat_rules (↑ℓ)).1 (@Asym.natNLe (m) (↑ℓ) (hc0)).1)
      let z222 := (ppSum (ppMul 12799 (ppEq (pm z44) (ppAP (pa z43) (pa z42)) ((@Rules.mul_rules (false) (12 * (p.s : ℝ) ^ 2) (((1 / p.X ^ 80) ^ 2)⁻¹)).2.2.2.2.2.2.2.2.2.2.1 (@chainSW _ _ _ z206 (hm))))) (ppMul 12799 (ppEq (pm z43) (ppAP (pa z35) (pa z34)) ((@Rules.Scale.lift (false) (12 * (p.s : ℝ) ^ 2) ((p.s : ℝ) ^ 2) (false) 12 1 (@Rules.Scale.left (12) ((p.s : ℝ) ^ 2) (false) 12 1 (@Rules.Scale.nat 12)) (by decide +kernel)).1 ((@Rules.npowLit (false) ((p.s : ℝ)) (2) (by decide +kernel)).2.1 (@chainSW _ _ _ z182 (Params.bounds p).1))))))
      let z228 := ((@Rules.npowLit (false) (p.H) (50) (by decide +kernel)).2.1 (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (1000) (by decide +kernel)).2.1 (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)) (@RealTerm.eqGe (p.H) (p.X ^ 1000) (Params.bounds p).2.2.2.1)))
      let z236 := (ppSum (ppSum z198 (ppSum (ppMul 637951999 (ppLt (ppSM 65536 (pm z38)) (ppAP (pa z49) (ppSP 1048576 z84)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))) (ppMul 12799 (ppLe (pm z56) (pa z44) (@liftLe (false) ((m : ℝ)) (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹) (hm) z206))))) (ppSum z222 (ppSum (ppMul 12799 (ppLe (pm z41) (pa z55) (@liftLe (false) (p.H ^ 50) (↑↑ℓ) (Params.prime_lo p ℓ) z228))) (ppMul 12799 (ppLt (pm z55) (pa z56) (@liftLt (false) (↑↑ℓ) ((m : ℝ)) (@Asym.natNLe (m) (↑ℓ) (hc0)).1 (@chainSW _ _ _ z228 (Params.prime_lo p ℓ))))))))
      exact (@Pack.finish _ _ _ _ (ppSum (ppSum z108 z141) (ppSum (ppSum z159 z189) z236)) (by decide +kernel))))
  · exact letterCost p m ν ℓ t hm fit.many ht
  · exact (Classical.byContradiction (fun hc0 => by
      let z12 := (pc (@Rules.L false (p.σ.S)) (pc (@Rules.L false (p.σ.S ^ 7)) (pc (@Rules.Scale.K false 5 1) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (p.X ^ 80)) (pc (@Rules.L false ((p.σ.S ^ 7)⁻¹)) (pc (@Rules.L false ((p.X ^ 80)⁻¹)) (pc (@Rules.L false (2)) (pc (@Rules.Scale.K false 10 1) (pc (@Rules.L false ((p.s : ℝ) ^ 3)) (pc (1) (@Pack.Slots.nil 21141395875248239995404))))))))))))
      let z21 := (pc (@Rules.L false (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80) * (1 / p.σ.S ^ 7)⁻¹)) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (1 * (p.X ^ 70)⁻¹)) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) z12)))))))))
      let z31 := (pc (@Rules.L false (10 * (p.s : ℝ) ^ 3)) (pc (@Rules.L false (p.X ^ 70)) (pc (@Rules.L false ((p.X ^ 70)⁻¹)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false ((1 / p.σ.S ^ 7)⁻¹)) (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.L false (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80))) z21))))))))))
      let z33 := (pc (@Rules.L false (1 * (p.σ.S ^ 7)⁻¹)) (pc (@Rules.L false (1 * (p.X ^ 80)⁻¹)) z31))
      let z34 := (pf z33)
      let z35 := (pt z34)
      let z36 := (pt z35)
      let z37 := (pt z36)
      let z38 := (pt z37)
      let z39 := (pt z38)
      let z40 := (pt z39)
      let z41 := (pt z40)
      let z42 := (pt z41)
      let z43 := (pt z42)
      let z44 := (pt z43)
      let z45 := (pt z44)
      let z46 := (pt z45)
      let z47 := (pt z46)
      let z48 := (pt z47)
      let z51 := (@Asym.realNLe (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80) / (1 / p.σ.S ^ 7)) (1 / p.X ^ 70) (hc0))
      let z55 := (@Rules.Scale.linear (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 70)⁻¹) (false) 1 1 (@Rules.Scale.one)))
      let z58 := (ppMul 511 (ppLt (pm z48) (pa z46) (@liftLt (false) (1 * (p.X ^ 70)⁻¹) (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80) * (1 / p.σ.S ^ 7)⁻¹) z51 (@chainSW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 70)).2.1 ((@Rules.npowLit (false) (p.X) (70) (by decide +kernel)).2.1 (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1))) (@RealTerm.eqGe (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) z55)))))
      let z64 := (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 1))))))))))))
      let z70 := (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 z64))))))))))))
      let z76 := (pt z48)
      let z77 := (pt z76)
      let z78 := (pt z77)
      let z79 := (pt z78)
      let z80 := (pt z79)
      let z81 := (pt z80)
      let z82 := (pt z81)
      let z83 := (pt z82)
      let z84 := (pt z83)
      let z85 := (pt z84)
      let z86 := (pt z85)
      let z87 := (pt z86)
      let z88 := (pt z87)
      let z89 := (pt z88)
      let z90 := (pt z89)
      let z91 := (pt z90)
      let z92 := (pt z91)
      let z93 := (pa z92)
      let z94 := (ppMul 1507880554248147972406 (ppLt (@Pack.zeroM (@Pack.Env.mk 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 (@Pack.up 21141395875248239995404 z70)))))))) z33)) z93 (@Rules.one_rule)))
      let z99 := (pa z41)
      let z119 := (ppSum (ppSum (ppSum z58 z94) (ppSum (ppMul 21904333209599998282 (ppLt (ppSM 69 (pm z92)) (ppSP 100 (pa z89)) (@Rules.log_two_false).1)) (ppMul 3583 (ppEq (pm z82) z99 (@Rules.compareEq (false) (p.σ.S) ((p.s : ℝ)) (Params.bounds p).2.2.2.2.2.2.2.1))))) (ppSum (ppSum (ppMul 3355443199999 (ppRev (pm z80) (pa z81) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 5119 (ppRev (pm z78) (pa z79) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2))) (ppSum (ppMul 511 (ppRev (pm z38) (pa z48) (@Rules.compareEq (false) (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) z55))) (ppMul 219902325555199999 (ppRev (ppSM 300 (pm z41)) (pa z42) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1)))))
      let z131 := (pa z77)
      let z137 := (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))
      let z152 := (ppSum (ppSum (ppMul 511 (ppEq (pm z35) (pa z88) (@Rules.compareEq (false) (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) z137))) (ppMul 511 (ppRev (pm z87) (pa z34) (@Rules.compareEq (false) (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (@Rules.Scale.linear (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.σ.S ^ 7)⁻¹) (false) 1 1 (@Rules.Scale.one))))))) (ppSum (ppMul 511 (ppEq (pm z91) (ppSP 3 z99) (@Rules.npowLit (false) ((p.s : ℝ)) (3) (by decide +kernel)).2.2.1)) (ppMul 511 (ppEq (pm z88) (pm z86) (@Rules.inv_rules (false) (p.X ^ 80)).1))))
      let z153 := (ppSum (ppSum (ppSum (ppMul 335544319 (ppRev (ppSM 10000 (pm z39)) (pa z40) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1)) (ppMul 511 (ppRev (@Pack.negM _ _ _ (pa z37)) (pa z38) (@Rules.inv_rules (false) (p.X ^ 70)).1))) (ppSum (ppMul 511 (ppEq (pm z43) (pm z34) (@Rules.inv_rules (false) (1 / p.σ.S ^ 7)).1)) (ppMul 511 (ppEq (pm z37) (ppSP 70 z131) (@Rules.npowLit (false) (p.X) (70) (by decide +kernel)).2.2.1)))) z152)
      let z155 := (pa z85)
      let z156 := (pa z84)
      let z166 := (pm z89)
      let z185 := (ppSum (ppSum (ppMul 2576980377599999797 (ppLe (ppSM 594 z166) (ppSP 256 z156) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1)) (ppMul 511 (ppEq (pm z83) (ppSP 7 (pa z82)) (@Rules.npowLit (false) (p.σ.S) (7) (by decide +kernel)).2.2.1))) (ppSum (ppMul 65970697666559994879 (ppRev (pm z47) (pa z76) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppMul 65970697666559994879 (ppRev (ppAM (ppSM 10 (pm z85)) (pm z44)) (pa z47) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))))
      let z186 := (ppSum (ppSum (ppSum (ppMul 511 (ppEq (pm z90) (ppAP (ppSP 1 z155) z156) (@Rules.Scale.Kproduct (false) 10 1 2 5 (by decide +kernel) (by decide +kernel)))) (ppMul 511 (ppRev (@Pack.negM _ _ _ (pa z83)) (pa z87) (@Rules.inv_rules (false) (p.σ.S ^ 7)).1))) (ppSum (ppMul 511 (ppRev (ppSM 80 (pm z77)) (pa z86) (@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.2.1)) (ppMul 659706976665599948287 (ppRev z166 z155 (@Rules.Scale.K2 (false)))))) z185)
      let z193 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z194 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z193)
      let z195 := (pf z193)
      let z197 := (pt z195)
      let z205 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z194) (pm z195) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z194) (pa z197) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z197)) (pa z195) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z216 := (ppSum (ppSum (ppMul 65970697666559994879 (ppRev (ppSM 10 (pm z84)) (pa z44) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))) (ppMul 65970697666559994879 (ppLe (pm z76) z99 (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z205)))) (ppSum (ppMul 3355443199999 (ppLe (pm z81) (pa z39) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppMul 5119 (ppLe (pm z79) z131 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1)))))
      let z227 := (ppSum (ppMul 3355443199999 (ppLt (ppSM 65536 (pm z42)) (ppAP (pa z80) (ppSP 1048576 z93)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppMul 5119 (ppLt (ppSM 65536 (pm z40)) (ppAP (pa z78) (ppSP 1048576 z93)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))))
      let z231 := (@Rules.Scale.left (10) ((p.s : ℝ) ^ 3) (false) 10 1 (@Rules.Scale.nat 10))
      let z238 := (@Rules.mul_rules (false) (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80)) ((1 / p.σ.S ^ 7)⁻¹))
      let z240 := (@chainWW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 70)).2.2.2.1 (@Rules.powEvenRules (p.X) (70) (@Rules.powEven 35)).1) (@RealTerm.eqGe (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) z55))
      let z245 := (@Rules.mul_rules (false) (10 * (p.s : ℝ) ^ 3) (1 / p.X ^ 80))
      let z246 := (@RealTerm.le (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80)) (@RealTerm.zero))
      let z250 := (pc (10 * (p.s : ℝ) ^ 3) (pc ((p.s : ℝ) ^ 3) (@Pack.Slots.nil 44)))
      let z252 := (pf z250)
      let z255 := (pt z252)
      let z263 := (@Pack.concludeLE _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 44 (@Pack.up 44 (@Pack.up 44 1)) z250)) (pm z252) 0 (by decide +kernel) _ (ppSum (ppMul 9 (ppLe (@Pack.zeroM (@Pack.Env.mk 44 (@Pack.up 44 (@Pack.up 44 1)) z250)) (pa z255) ((@Rules.npowLit (false) ((p.s : ℝ)) (3) (by decide +kernel)).1 (@Rules.nat_rules (p.s)).1))) (ppRev (ppSM 10 (pm z255)) (pa z252) (@Rules.Scale.linear (10 * (p.s : ℝ) ^ 3) ((p.s : ℝ) ^ 3) (false) 10 0 z231))))
      let z266 := (@revLe (@RealTerm.le ((1 / p.σ.S ^ 7)⁻¹) (@RealTerm.zero)) (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80) * (1 / p.σ.S ^ 7)⁻¹) (@RealTerm.zero) (z238.2.2.2.2.2.1 (z245.2.2.2.2.1 z263 (@chainWW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 80)).2.2.2.1 (@Rules.powEvenRules (p.X) (80) (@Rules.powEven 40)).1) (@RealTerm.eqGe (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) z137)))) (@chainWS _ _ _ z240 z51))
      let z270 := (@revLe z246 (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80) * (1 / p.σ.S ^ 7)⁻¹) (@RealTerm.zero) (@skipGuard z246 (@RealTerm.le (@RealTerm.zero) ((1 / p.σ.S ^ 7)⁻¹)) (@RealTerm.le (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80) * (1 / p.σ.S ^ 7)⁻¹) (@RealTerm.zero)) z238.2.2.2.2.2.2.1 (@RealTerm.weaken (@RealTerm.zero) ((1 / p.σ.S ^ 7)⁻¹) (@RealTerm.notLe ((1 / p.σ.S ^ 7)⁻¹) (@RealTerm.zero) z266))) (@chainWS _ _ _ z240 z51))
      let z274 := (ppSum z227 (ppSum (ppMul 511 (ppEq (pm z36) (ppAP (pa z91) (pa z90)) ((@Rules.Scale.lift (false) (10 * (p.s : ℝ) ^ 3) ((p.s : ℝ) ^ 3) (false) 10 1 z231 (by decide +kernel)).1 ((@Rules.npowLit (false) ((p.s : ℝ)) (3) (by decide +kernel)).2.1 (@chainSW _ _ _ z205 (Params.bounds p).1))))) (ppSum (ppMul 511 (ppEq (pm z46) (ppAP (pa z45) (pa z43)) (z238.2.2.2.2.2.2.2.2.2.2.1 (@chainWS _ _ _ z240 z51)))) (ppMul 511 (ppEq (pm z45) (ppAP (pa z36) (pa z35)) (z245.2.2.2.2.2.2.2.2.2.2.1 (@RealTerm.notLe (10 * (p.s : ℝ) ^ 3 * (1 / p.X ^ 80)) (@RealTerm.zero) z270)))))))
      exact (@Pack.finish _ _ _ _ (ppSum (ppSum z119 z153) (ppSum z186 (ppSum z216 z274))) (by decide +kernel))))


end
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
