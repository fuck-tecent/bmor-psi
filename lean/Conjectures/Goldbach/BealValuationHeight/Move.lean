import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports
import Conjectures.Goldbach.BealValuationHeight.TransportNode
import Conjectures.Goldbach.BealValuationHeight.Plans

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

open OAI.NumberTheory.Transcendence.Arith.SclHeight
-- OAI.NumberTheory.ABC.Effective.Fold.ElementaryMove
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A



set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma raw (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (j : Slot m ν) => node g k 0 j i)
      (fun i j => node g k t j i)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) := by
  refine ⟨fun i => matrix (shift t i), fun i => ?_, fun ℓ => ?_⟩
  · simp only [node, shift_zero, zero_add]
    refine (fit.good P str k (rep g i) _).mono ?_ le_rfl
    cases i with
    | none => exact le_rfl
    | some ℓ => exact A.budget t ℓ
  · simp only [red, matrix_map]
    simp only [Int.coe_castRingHom, shift_red]
    rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma padded (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (jb : Slot m ν × b.I) => b.enc i (node g k 0 jb.1 none) jb.2)
      (fun i jb => b.enc i (node g k t jb.1 none) jb.2)
      (labelCost (cost m ν t) (p.q * p.X ^ 600)) ((10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) + 1 / p.X ^ 40) := by
  let dst (t : ℤ) (i : p.Label) (jb : Slot m ν × b.I) := b.mask jb.2 * node g k t jb.1 i
  have along : FamilyTrip P Subtype.val (dst 0) (dst t)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) :=
    .batch_right fun v =>
      (raw str fit A g k t).leftTranslate (fun _ => b.mask v)
  refine FamilyTrip.mono
    (.trans (.batch fun j => b.of_enc (fits_node A g k 0 j))
      (along.trans (.batch fun j => b.to_enc (fits_node A g k t j))))
    ?_ ?_
  · rintro (_ | ℓ)
    · simp
    · simp only [Pi.add_apply, labelCost_some]
      exact (Classical.byContradiction (fun hc0 => by
        let z0 := (@splitGuard ((p.q : ℝ) * p.X ^ 200) (@RealTerm.zero) (fun hc1 => by
          let z2 := (pc ((p.q : ℝ) * p.X ^ 570) (@Pack.Slots.nil 4))
          let z3 := (pf z2)
          let z8 := (pc ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200) (pc ((p.q : ℝ) * p.X ^ 200) (pc ((p.q : ℝ) * p.X ^ 570) (@Pack.Slots.nil 12))))
          let z9 := (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 (@Pack.up 12 1))) z8)
          let z10 := (pf z8)
          let z11 := (pt z10)
          let z12 := (pt z11)
          let z16 := (@Pack.up 24 (@Pack.up 24 (@Pack.up 24 (@Pack.up 24 1))))
          let z22 := (pc ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200) (pc ((p.q : ℝ) * p.X ^ 200) (pc ((p.q : ℝ) * p.X ^ 200 + ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200)) (pc ((p.q : ℝ) * p.X ^ 600) (pc ((p.q : ℝ) * p.X ^ 570) (@Pack.Slots.nil 24))))))
          let z24 := (pf z22)
          let z26 := (@Pack.zeroM (@Pack.Env.mk 24 (@Pack.up 24 z16) z22))
          let z27 := (pt z24)
          let z28 := (pt z27)
          let z29 := (pt z28)
          let z30 := (pt z29)
          let z39 := (pa z24)
          let z48 := (ppSum (ppSum (ppLe z26 (pa z30) ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 570)).2.2.2.2.1 (@Rules.nat_rules (p.q)).1 (@Rules.powEvenRules (p.X) (570) (@Rules.powEven 285)).1)) (ppLt (pm z29) (pa z28) (@Asym.realNLe ((p.q : ℝ) * p.X ^ 200 + ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200)) ((p.q : ℝ) * p.X ^ 600) (hc0)))) (ppSum (ppEq (pm z28) (ppAP (pa z27) z39) (@Rules.add_rule ((p.q : ℝ) * p.X ^ 200) ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200))) (ppSum (ppRev (ppAM (pm z30) (pm z27)) z39 (@Rules.add_rule ((p.q : ℝ) * p.X ^ 570) ((p.q : ℝ) * p.X ^ 200))) (ppLe z26 (pa z29) ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 600)).2.2.2.2.1 (@Rules.nat_rules (p.q)).1 (@Rules.powEvenRules (p.X) (600) (@Rules.powEven 300)).1)))))
          let z56 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z9) (pm z12) 0 (by decide +kernel) (ppSum (ppLe (pm z11) (@Pack.zeroP z9) (hc1)) (ppSum (ppLt (@Pack.zeroM z9) (pa z10) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 24 (@Pack.up 24 z16) z22)) (pm z24) 1 (by decide +kernel) z48)) (ppEq (pm z10) (ppAP (pa z12) (pa z11)) (@Rules.add_rule ((p.q : ℝ) * p.X ^ 570) ((p.q : ℝ) * p.X ^ 200))))))
          let z61 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
          let z62 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z61)
          let z63 := (pf z61)
          let z65 := (pt z63)
          let z74 := (@chainSW _ _ _ (@chainSW _ _ _ (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z62) (pm z63) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z62) (pa z65) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z65)) (pa z63) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))) (p.s_lo)) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)))
          let z77 := (@revLt (@RealTerm.lt (@RealTerm.zero) ((p.q : ℝ))) (@RealTerm.zero) ((p.q : ℝ) * p.X ^ 200) (@skipGuard (@RealTerm.lt (@RealTerm.zero) ((p.q : ℝ))) (@RealTerm.lt (@RealTerm.zero) (p.X ^ 200)) (@RealTerm.lt (@RealTerm.zero) ((p.q : ℝ) * p.X ^ 200)) (@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 200)).1 ((@Rules.npowLit (true) (p.X) (200) (by decide +kernel)).2.1 z74)) (hc1))
          exact (@Pack.finish _ _ _ _ (ppSum (ppLt (@Pack.zeroM (@Pack.Env.mk 4 (@Pack.up 4 1) z2)) (pa z3) z56) (ppLe (pm z3) (@Pack.zeroP (@Pack.Env.mk 4 (@Pack.up 4 1) z2)) ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 570)).2.2.2.2.2.2.1 (@RealTerm.notLt (@RealTerm.zero) ((p.q : ℝ)) z77) (@Rules.powEvenRules (p.X) (570) (@Rules.powEven 285)).1))) (by decide +kernel))) (fun hc1 => by
          let z92 := (pc (@Rules.Scale.K (true) 10000000000 1) (pc (@Rules.L true ((p.s : ℝ))) (pc (@Rules.L true (10 ^ 10)) (pc (@Rules.L true (p.X ^ 200)) (pc (@Rules.L true ((p.q : ℝ) * p.X ^ 200)) (pc (@Rules.L true (p.X)) (pc (@Rules.L true (p.X ^ 600)) (pc (@Rules.L true ((p.q : ℝ))) (pc (@Rules.L true ((p.q : ℝ) * p.X ^ 600)) (pc (@Rules.L true (2)) (pc (1) (@Pack.Slots.nil 1176496))))))))))))
          let z95 := (pc (@Rules.Scale.K (true) 5 1) (pc (@Rules.Scale.K (true) 9765625 1) (pc (@Rules.Scale.K (true) 2 1) z92)))
          let z96 := (pf z95)
          let z97 := (pt z96)
          let z98 := (pt z97)
          let z99 := (pt z98)
          let z100 := (pt z99)
          let z101 := (pt z100)
          let z102 := (pt z101)
          let z103 := (pt z102)
          let z104 := (pt z103)
          let z105 := (pt z104)
          let z106 := (pt z105)
          let z107 := (pt z106)
          let z110 := (pt z107)
          let z111 := (pa z110)
          let z114 := (@revLe (@RealTerm.le ((p.q : ℝ)) (@RealTerm.zero)) ((p.q : ℝ) * p.X ^ 200) (@RealTerm.zero) (@skipGuard (@RealTerm.le ((p.q : ℝ)) (@RealTerm.zero)) (@RealTerm.le (@RealTerm.zero) (p.X ^ 200)) (@RealTerm.le ((p.q : ℝ) * p.X ^ 200) (@RealTerm.zero)) (@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 200)).2.2.2.2.2.2.1 (@Rules.powEvenRules (p.X) (200) (@Rules.powEven 100)).1) (hc1))
          let z117 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
          let z118 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z117)
          let z119 := (pf z117)
          let z121 := (pt z119)
          let z129 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z118) (pm z119) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z118) (pa z121) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z121)) (pa z119) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
          let z130 := (@chainSW _ _ _ (@chainSW _ _ _ z129 (p.s_lo)) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)))
          let z132 := ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 600)).1 (@RealTerm.notLe ((p.q : ℝ)) (@RealTerm.zero) z114) ((@Rules.npowLit (true) (p.X) (600) (by decide +kernel)).2.1 z130))
          let z139 := (pf (pc ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200) (pc ((p.q : ℝ) * p.X ^ 200) (pc ((p.q : ℝ) * p.X ^ 200 + ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200)) (pc ((p.q : ℝ) * p.X ^ 600) (pc ((p.q : ℝ) * p.X ^ 570) (@Pack.Slots.nil 48)))))))
          let z140 := (pt z139)
          let z141 := (pt z140)
          let z142 := (pt z141)
          let z143 := (pa z142)
          let z150 := (pa z140)
          let z155 := (pt z142)
          let z173 := (pc (@Rules.Scale.K (true) 10000000000 1) (pc (@Rules.L true ((p.s : ℝ))) (pc (@Rules.L true (10 ^ 10)) (pc (@Rules.L true (p.X ^ 570)) (pc (@Rules.L true ((p.q : ℝ) * p.X ^ 570)) (pc (@Rules.L true (p.X)) (pc (@Rules.L true (p.X ^ 600)) (pc (@Rules.L true ((p.q : ℝ))) (pc (@Rules.L true ((p.q : ℝ) * p.X ^ 600)) (pc (@Rules.L true (2)) (pc (1) (@Pack.Slots.nil 848944))))))))))))
          let z176 := (pc (@Rules.Scale.K (true) 5 1) (pc (@Rules.Scale.K (true) 9765625 1) (pc (@Rules.Scale.K (true) 2 1) z173)))
          let z177 := (pf z176)
          let z178 := (pt z177)
          let z179 := (pt z178)
          let z180 := (pt z179)
          let z181 := (pt z180)
          let z182 := (pt z181)
          let z183 := (pt z182)
          let z184 := (pt z183)
          let z186 := (pt z184)
          let z187 := (pt z186)
          let z188 := (pt z187)
          let z189 := (pt z188)
          let z190 := (pt z189)
          let z191 := (pa z190)
          let z199 := (pt z190)
          let z203 := (@Rules.Scale.linear (@Rules.L true (2)) (1) (false) 1 0 (@Rules.Scale.logTwo))
          let z210 := (pa z186)
          let z214 := (@Rules.Scale.liftUnit (true) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))
          let z220 := (@Rules.Scale.Kproduct (true) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))
          let z223 := (ppSum (ppSum (ppMul 63685 (ppLt (@Pack.zeroM (@Pack.Env.mk 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 (@Pack.up 848944 1)))))))))))))) z176)) (pa z199) (@Rules.one_rule))) (ppSum (ppMul 63685 (ppRev (pm z199) z191 z203)) (ppMul 63 (ppRev (ppSM 600 (pm z186)) (pa z187) (@Rules.npowLit (true) (p.X) (600) (by decide +kernel)).2.2.1)))) (ppSum (ppMul 63 (ppEq (pm z183) (ppSP 570 z210) (@Rules.npowLit (true) (p.X) (570) (by decide +kernel)).2.2.1)) (ppSum (ppMul 1919 (ppRev (pm z180) (pa z182) z214)) (ppMul 1919 (ppRev (ppAM (ppSM 10 (pm z179)) (pm z178)) (pa z180) z220)))))
          let z224 := (pm z190)
          let z231 := (@Rules.Scale.enclose (true) 5 256 594 595 (by decide +kernel) (by decide +kernel))
          let z239 := (@liftLe (true) ((p.s : ℝ)) (p.X) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)) (@chainSW _ _ _ z129 (p.s_lo)))
          let z245 := ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 600)).2.2.2.2.2.2.2.2.2.2.1 z132)
          let z254 := (ppSum (ppMul 63 (ppRev (ppAM (pm z188) (pm z187)) (pa z189) z245)) (ppMul 63 (ppEq (pm z184) (ppAP (pa z188) (pa z183)) ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 570)).2.2.2.2.2.2.2.2.2.2.1 ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 570)).1 (@RealTerm.notLe ((p.q : ℝ)) (@RealTerm.zero) z114) ((@Rules.npowLit (true) (p.X) (570) (by decide +kernel)).2.1 z130))))))
          let z255 := (ppSum (ppSum (ppMul 19199 (ppRev z224 (pa z179) (@Rules.Scale.K2 (true)))) (ppSum (ppMul 1919 (ppRev (ppSM 10 (pm z177)) (pa z178) (@Rules.Scale.Kpower (true) 9765625 10 5 (by decide +kernel)))) (ppMul 74 (ppLe (ppSM 594 z224) (ppSP 256 (pa z177)) z231.1)))) (ppSum (ppSum (ppMul 1919 (ppLe (pm z182) (pa z181) (@liftLe (true) (10 ^ 10) ((p.s : ℝ)) (p.s_lo) z129))) (ppMul 1919 (ppLe (pm z181) z210 z239))) z254))
          let z257 := (@revLe (@RealTerm.le ((p.q : ℝ) * p.X ^ 600) (@RealTerm.scale 2 ((p.q : ℝ) * p.X ^ 570))) (@Rules.L true ((p.q : ℝ) * p.X ^ 600)) (@RealTerm.add (@Rules.L true ((p.q : ℝ) * p.X ^ 570)) (@RealTerm.scale 1 (@Rules.L true (2)))) (@Rules.compareLe (true) (false) (false) 0 1 ((p.q : ℝ) * p.X ^ 600) ((p.q : ℝ) * p.X ^ 570) z132) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppAP (pa z184) (ppSP 1 z191)) (pm z189) 63 (by decide +kernel) (ppSum z223 z255)))
          let z260 := (ppSum (ppSum (ppMul 1 (ppLt (pm z142) (pa z141) (@Asym.realNLe ((p.q : ℝ) * p.X ^ 200 + ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200)) ((p.q : ℝ) * p.X ^ 600) (hc0)))) (ppMul 1 (ppEq (pm z141) (ppAP z150 (pa z139)) (@Rules.add_rule ((p.q : ℝ) * p.X ^ 200) ((p.q : ℝ) * p.X ^ 570 + (p.q : ℝ) * p.X ^ 200))))) (ppSum (ppMul 1 (ppEq (pm z139) (ppAP (pa z155) z150) (@Rules.add_rule ((p.q : ℝ) * p.X ^ 570) ((p.q : ℝ) * p.X ^ 200)))) (ppLt (ppSM 2 (pm z155)) z143 (@RealTerm.notLe ((p.q : ℝ) * p.X ^ 600) (@RealTerm.scale 2 ((p.q : ℝ) * p.X ^ 570)) z257))))
          let z269 := (pt z110)
          let z274 := (ppSum (ppMul 106233 (ppLt (@Pack.zeroM (@Pack.Env.mk 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 (@Pack.up 1176496 1)))))))))))))) z95)) (pa z269) (@Rules.one_rule))) (ppMul 106233 (ppRev (pm z269) z111 z203)))
          let z279 := (pa z104)
          let z291 := (ppSum (ppSum (ppMul 7 (ppLe (pm z107) (ppAP (pa z103) (ppSP 2 z111)) (@Rules.compareLe (true) (false) (false) 0 2 ((p.q : ℝ) * p.X ^ 600) ((p.q : ℝ) * p.X ^ 200) z132 (@Pack.concludeLE _ _ _ _ _ _ _ _ z143 (ppSM 4 (pm z140)) 0 (by decide +kernel) _ z260)))) z274) (ppSum (ppSum (ppMul 7 (ppRev (ppSM 600 (pm z104)) (pa z105) (@Rules.npowLit (true) (p.X) (600) (by decide +kernel)).2.2.1)) (ppMul 7 (ppEq (pm z102) (ppSP 200 z279) (@Rules.npowLit (true) (p.X) (200) (by decide +kernel)).2.2.1))) (ppSum (ppMul 3199 (ppRev (pm z99) (pa z101) z214)) (ppMul 3199 (ppRev (ppAM (ppSM 10 (pm z98)) (pm z97)) (pa z99) z220)))))
          let z292 := (pm z110)
          let z318 := (ppSum (ppSum (ppMul 31999 (ppRev z292 (pa z98) (@Rules.Scale.K2 (true)))) (ppSum (ppMul 3199 (ppRev (ppSM 10 (pm z96)) (pa z97) (@Rules.Scale.Kpower (true) 9765625 10 5 (by decide +kernel)))) (ppMul 124 (ppLe (ppSM 594 z292) (ppSP 256 (pa z96)) z231.1)))) (ppSum (ppSum (ppMul 3199 (ppLe (pm z101) (pa z100) (@liftLe (true) (10 ^ 10) ((p.s : ℝ)) (p.s_lo) z129))) (ppMul 3199 (ppLe (pm z100) z279 z239))) (ppSum (ppMul 7 (ppEq (pm z103) (ppAP (pa z106) (pa z102)) ((@Rules.mul_rules (true) ((p.q : ℝ)) (p.X ^ 200)).2.2.2.2.2.2.2.2.2.2.1 (hc1)))) (ppMul 7 (ppRev (ppAM (pm z106) (pm z105)) (pa z107) z245)))))
          exact (@Pack.finish _ _ _ _ (ppSum z291 z318) (by decide +kernel))))
        exact z0))
  · 
    rw [add_left_comm]
    gcongr
    exact (Classical.byContradiction (fun hc0 => by
      let z12 := (pc (@Rules.Scale.K (true) 9765625 1) (pc (@Rules.Scale.K (true) 2 1) (pc (@Rules.Scale.K (true) 10000000000 1) (pc (@Rules.L true ((p.s : ℝ))) (pc (@Rules.L true (10 ^ 10)) (pc (@Rules.L true (p.X ^ 50)) (pc (@Rules.L true ((p.X ^ 50)⁻¹)) (pc (@Rules.L true (p.X)) (pc (@Rules.L true (p.X ^ 40)) (pc (@Rules.L true ((p.X ^ 40)⁻¹)) (pc (@Rules.L true (2)) (pc (1) (@Pack.Slots.nil 245008)))))))))))))
      let z13 := (pc (@Rules.Scale.K (true) 5 1) z12)
      let z14 := (pf z13)
      let z15 := (pt z14)
      let z16 := (pt z15)
      let z17 := (pt z16)
      let z18 := (pt z17)
      let z19 := (pt z18)
      let z20 := (pt z19)
      let z21 := (pt z20)
      let z22 := (pt z21)
      let z23 := (pt z22)
      let z24 := (pt z23)
      let z25 := (pt z24)
      let z26 := (pm z25)
      let z34 := (pt z25)
      let z38 := (pa z25)
      let z41 := (ppSum (ppMul 24 (ppLe (ppSM 594 z26) (ppSP 256 (pa z14)) (@Rules.Scale.enclose (true) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1)) (ppSum (ppMul 21185 (ppLt (@Pack.zeroM (@Pack.Env.mk 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 (@Pack.up 245008 1))))))))))))) z13)) (pa z34) (@Rules.one_rule))) (ppMul 21185 (ppRev (pm z34) z38 (@Rules.Scale.linear (@Rules.L true (2)) (1) (false) 1 0 (@Rules.Scale.logTwo))))))
      let z46 := (pa z22)
      let z75 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z76 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z75)
      let z77 := (pf z75)
      let z79 := (pt z77)
      let z87 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z76) (pm z77) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z76) (pa z79) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z79)) (pa z77) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z103 := (pf (pc ((p.X ^ 50)⁻¹) (pc (1 * (p.X ^ 50)⁻¹) (pc ((p.X ^ 40)⁻¹) (pc (1 / p.X ^ 50 + 1 / p.X ^ 50) (pc (1 * (p.X ^ 40)⁻¹) (@Pack.Slots.nil 28)))))))
      let z104 := (pt z103)
      let z105 := (pt z104)
      let z108 := (pt z105)
      let z109 := (pt z108)
      let z119 := (pa z104)
      let z126 := (ppSum (ppSum (ppLt (pm z109) (pa z108) (@Asym.realNLe (1 / p.X ^ 50 + 1 / p.X ^ 50) (1 / p.X ^ 40) (hc0))) (ppRev (pm z105) (pa z109) (@Rules.Scale.linear (1 * (p.X ^ 40)⁻¹) ((p.X ^ 40)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 40)⁻¹) (false) 1 1 (@Rules.Scale.one))))) (ppSum (ppEq (pm z108) (ppAP z119 z119) (@Rules.add_rule (1 / p.X ^ 50) (1 / p.X ^ 50))) (ppMul 1 (ppEq (pm z104) (pa z103) (@Rules.Scale.linear (1 * (p.X ^ 50)⁻¹) ((p.X ^ 50)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 50)⁻¹) (false) 1 1 (@Rules.Scale.one)))))))
      let z129 := (ppLe (pm z24) (ppAP (pa z21) (ppSP 1 z38)) (@Rules.compareLe (true) (false) (false) 0 1 ((p.X ^ 40)⁻¹) ((p.X ^ 50)⁻¹) ((@Rules.inv_rules (true) (p.X ^ 40)).2.1 ((@Rules.npowLit (true) (p.X) (40) (by decide +kernel)).2.1 (@chainSW _ _ _ (@chainSW _ _ _ z87 (p.s_lo)) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p))))) (@Pack.concludeLE _ _ _ _ _ _ _ _ (pa z105) (ppSM 2 (pm z103)) 0 (by decide +kernel) _ z126)))
      let z130 := (ppSum (ppSum (ppMul 639 (ppRev (ppSM 10 (pm z14)) (pa z15) (@Rules.Scale.Kpower (true) 9765625 10 5 (by decide +kernel)))) (ppMul 639 (ppLe (pm z19) (pa z18) (@liftLe (true) (10 ^ 10) ((p.s : ℝ)) (p.s_lo) z87)))) (ppSum (ppMul 639 (ppLe (pm z18) z46 (@liftLe (true) ((p.s : ℝ)) (p.X) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)) (@chainSW _ _ _ z87 (p.s_lo))))) (ppMul 63 z129)))
      let z131 := (ppSum (ppSum (ppMul 639 (ppRev (pm z17) (pa z19) (@Rules.Scale.liftUnit (true) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppSum (ppMul 639 (ppRev (ppAM (ppSM 10 (pm z16)) (pm z15)) (pa z17) (@Rules.Scale.Kproduct (true) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel)))) (ppMul 6399 (ppRev z26 (pa z16) (@Rules.Scale.K2 (true)))))) z130)
      let z132 := (ppSum (ppSum z41 (ppSum (ppSum (ppMul 63 (ppRev (@Pack.negM _ _ _ (pa z23)) (pa z24) (@Rules.inv_rules (true) (p.X ^ 40)).1)) (ppMul 63 (ppEq (pm z23) (ppSP 40 z46) (@Rules.npowLit (true) (p.X) (40) (by decide +kernel)).2.2.1))) (ppSum (ppMul 63 (ppEq (pm z21) (pm z20) (@Rules.inv_rules (true) (p.X ^ 50)).1)) (ppMul 63 (ppRev (ppSM 50 (pm z22)) (pa z20) (@Rules.npowLit (true) (p.X) (50) (by decide +kernel)).2.2.1))))) z131)
      exact (@Pack.finish _ _ _ _ z132 (by decide +kernel))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma move (k : Fin p.s) (g : G p.s ℤ) (t : ℤ) :
    b.routing.ride
      (fun j : Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val))
      (labelCost (cost m ν t) (p.q * p.X ^ 600)) ((10 * (p.s : ℝ) ^ 3 * σ / p.σ.a) + 1 / p.X ^ 40) := by
  have hx := p.X_pos
  refine ⟨Ride.mono ⟨⟨_, fit.good P str k g t⟩, ⟨matrix (-t), ?_⟩⟩
    le_rfl (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using fit.good P str k (g * simple k t) (-t)
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, mul_assoc]
      using padded b str fit A (u * g) k t
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, cost, mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using padded b str fit A (u * g * simple k t) k (-t)

omit fit A

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem canMove : CanMove p b.routing := by
  intro σ hσ hσ'
  have hs : 2 ≤ p.s := by exact_mod_cast (le_trans (by norm_num) p.s_lo : (2 : ℝ) ≤ p.s)
  have ha : 0 < p.σ.a ∧ p.σ.a ≤ 1 / 4 := by
    change 0 < 1 / (p.s : ℝ) ^ 7 ∧ 1 / (p.s : ℝ) ^ 7 ≤ 1 / 4
    constructor 
    · exact (Classical.byContradiction (fun hc0 => by
        let z2 := (pc ((p.s : ℝ)) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z3 := (pf z2)
        let z4 := (pt z3)
        let z10 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z2)
        let z17 := (@revLt (@RealTerm.lt (@RealTerm.zero) ((p.s : ℝ) ^ 7)) (@RealTerm.zero) (((p.s : ℝ) ^ 7)⁻¹) (@Rules.inv_rules (true) ((p.s : ℝ) ^ 7)).2.1 (@chainWW _ _ _ (@RealTerm.eqGe (1 * ((p.s : ℝ) ^ 7)⁻¹) (((p.s : ℝ) ^ 7)⁻¹) (@Rules.Scale.linear (1 * ((p.s : ℝ) ^ 7)⁻¹) (((p.s : ℝ) ^ 7)⁻¹) (false) 1 0 (@Rules.Scale.left (1) (((p.s : ℝ) ^ 7)⁻¹) (false) 1 1 (@Rules.Scale.one)))) (@Asym.realNLt (0) (1 / (p.s : ℝ) ^ 7) (hc0))))
        let z21 := (@Pack.finish _ _ _ _ (ppSum (ppLe (ppSM 10000000000 (pm z4)) (pa z3) (@chainWW _ _ _ (@RealTerm.eqGe (10 ^ 10) (@RealTerm.scale 10000000000 (1)) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))) (p.s_lo))) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z10) (pa z4) (@Rules.one_rule))) (ppLe (pm z3) (@Pack.zeroP z10) (@RealTerm.notLt (@RealTerm.zero) ((p.s : ℝ)) (@revLt (@RealTerm.lt (@RealTerm.zero) ((p.s : ℝ))) (@RealTerm.zero) ((p.s : ℝ) ^ 7) (@Rules.npowLit (true) ((p.s : ℝ)) (7) (by decide +kernel)).2.1 (@RealTerm.notLt (@RealTerm.zero) ((p.s : ℝ) ^ 7) z17)))))) (by decide +kernel))
        exact z21))
    · exact (Classical.byContradiction (fun hc0 => by
        let z3 := (pc (@Rules.L true ((p.s : ℝ))) (pc (@Rules.L true ((p.s : ℝ) ^ 7)) (pc (1) (@Pack.Slots.nil 61548))))
        let z4 := (pf z3)
        let z5 := (pt z4)
        let z6 := (pt z5)
        let z10 := (pc (1) (@Pack.Slots.nil 9012))
        let z13 := (pf (pc (@Rules.L true (10 ^ 10)) (pc (@Rules.L true ((p.s : ℝ))) z10)))
        let z14 := (pt z13)
        let z15 := (pt z14)
        let z22 := (pf (pc (@Rules.L true (10 ^ 10)) (pc (@Rules.Scale.K (true) 10000000000 1) z10)))
        let z23 := (pt z22)
        let z24 := (pt z23)
        let z34 := (pf (pc (@Rules.Scale.K (true) 9765625 1) (pc (@Rules.Scale.K (true) 2 1) (pc (1) (pc (@Rules.Scale.K (true) 10000000000 1) (@Pack.Slots.nil 11572))))))
        let z35 := (pt z34)
        let z36 := (pt z35)
        let z38 := (pt z36)
        let z40 := (pm z36)
        let z42 := (@Rules.Scale.linear (@Rules.L true (2)) (1) (false) 1 0 (@Rules.Scale.logTwo))
        let z51 := (pf (pc (@Rules.Scale.K (true) 5 1) (pc (@Rules.Scale.K (true) 9765625 1) (pc (1) (@Pack.Slots.nil 17512)))))
        let z52 := (pt z51)
        let z53 := (pt z52)
        let z62 := (pf (pc (@Rules.Scale.K (true) 5 1) (pc (@Rules.L true (2)) (pc (1) (@Pack.Slots.nil 5776)))))
        let z63 := (pt z62)
        let z64 := (pt z63)
        let z79 := (ppSum (ppMul 9 (ppLe (ppSM 297 (pm z53)) (ppSP 128 (pa z51)) (@Pack.concludeLE _ _ _ _ _ _ _ _ (ppSP 297 (pa z64)) (ppSM 128 (pm z62)) 1 (by decide +kernel) _ (ppSum (ppMul 593 (ppLe (pm z64) (pa z63) (@RealTerm.eqGe (@Rules.L true (2)) (1) z42))) (ppLe (ppSM 594 (pm z63)) (ppSP 256 (pa z62)) (@Rules.Scale.enclose (true) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1))))) (ppMul 127 (ppRev (ppSM 10 (pm z51)) (pa z52) (@Rules.Scale.Kpower (true) 9765625 10 5 (by decide +kernel)))))
        let z87 := (ppSum (ppMul 639 (ppLe z40 (pa z35) (@chainWW _ _ _ (@RealTerm.eqGe (@Rules.L true (2)) (1) z42) (@RealTerm.eqGe (@Rules.Scale.K (true) 2 1) (@Rules.L true (2)) (@Rules.Scale.K2 (true)))))) (ppSum (ppLe (ppSM 1485 z40) (ppSP 64 (pa z34)) (@Pack.concludeLE _ _ _ _ _ _ _ _ (ppSP 1485 (pa z53)) (ppSM 64 (pm z52)) 1 (by decide +kernel) _ z79)) (ppMul 63 (ppRev (ppAM (ppSM 10 (pm z35)) (pm z34)) (pa z38) (@Rules.Scale.Kproduct (true) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))))
        let z94 := (@Pack.concludeLE _ _ _ _ _ _ _ _ (ppSP 2125 (pa z24)) (ppSM 64 (pm z22)) 0 (by decide +kernel) _ (ppSum (ppLe (ppSM 2125 (pm z24)) (ppSP 64 (pa z23)) (@Pack.concludeLE _ _ _ _ _ _ _ _ (ppSP 2125 (pa z36)) (ppSM 64 (pm z38)) 0 (by decide +kernel) _ z87)) (ppMul 63 (ppRev (pm z23) (pa z22) (@Rules.Scale.liftUnit (true) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z100 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z101 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z100)
        let z102 := (pf z100)
        let z104 := (pt z102)
        let z113 := (ppLe (pm z13) (pa z14) (@liftLe (true) (10 ^ 10) ((p.s : ℝ)) (p.s_lo) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z101) (pm z102) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z101) (pa z104) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z104)) (pa z102) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))))
        let z117 := (pa z6)
        let z119 := (pc (1) (@Pack.Slots.nil 16))
        let z122 := (pf (pc (@Rules.L true ((p.s : ℝ) ^ 7)) (pc (@Rules.L true (((p.s : ℝ) ^ 7)⁻¹)) z119)))
        let z124 := (pt z122)
        let z125 := (pt z124)
        let z131 := (pf (pc (@Rules.Scale.K (true) 4 1) (pc (@Rules.Scale.K (true) 1 4) z119)))
        let z132 := (pt z131)
        let z133 := (pt z132)
        let z139 := (pc (1) (@Pack.Slots.nil 20))
        let z142 := (pf (pc (@Rules.Scale.K (true) 4 1) (pc (@Rules.Scale.K (true) 2 1) z139)))
        let z144 := (pt z142)
        let z145 := (pt z144)
        let z155 := (@Pack.concludeLE _ _ _ _ _ _ _ _ (pa z142) (ppSM 2 (pm z145)) 0 (by decide +kernel) _ (ppSum (ppMul 1 (ppLe (pm z144) (pa z145) (@chainWW _ _ _ (@RealTerm.eqLe (@Rules.Scale.K (true) 2 1) (@Rules.L true (2)) (@Rules.Scale.K2 (true))) (@RealTerm.eqLe (@Rules.L true (2)) (1) z42)))) (ppEq (pm z142) (ppSP 2 (pa z144)) (@Rules.Scale.Kpower (true) 4 2 2 (by decide +kernel)))))
        let z161 := (@Rules.Scale.mul (1) (4⁻¹) (false) 1 1 (false) 1 4 (@Rules.Scale.one) (@Rules.Scale.inv (4) (false) 4 1 (@Rules.Scale.nat 4)))
        let z164 := (pc (1 * 4⁻¹) z139)
        let z166 := (pf z164)
        let z169 := (pt z166)
        let z176 := (@liftLt (true) (1 * 4⁻¹) (1 * ((p.s : ℝ) ^ 7)⁻¹) (@Asym.realNLe (1 / (p.s : ℝ) ^ 7) (1 / 4) (hc0)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 20 (@Pack.up 20 (@Pack.up 20 1)) z164)) (pm z166) 3 (by decide +kernel) (ppSum (ppLt (@Pack.zeroM (@Pack.Env.mk 20 (@Pack.up 20 (@Pack.up 20 1)) z164)) (pa z169) (@Rules.one_rule)) (ppRev (pm z169) (ppSP 4 (pa z166)) (@Rules.Scale.linear (1 * 4⁻¹) (1) (false) 1 3 z161)))))
        let z181 := (@chainSW _ _ _ (@chainWS _ _ _ (@chainWW _ _ _ (@Pack.concludeLE _ _ _ _ _ _ _ _ (ppSM 2 (pm z133)) (pm z132) 0 (by decide +kernel) _ (ppSum (ppLe (pm z131) (ppSP 2 (pa z133)) z155) (ppRev (@Pack.negM _ _ _ (pa z131)) (pa z132) (@Rules.Scale.Kinv (true) 4)))) (@RealTerm.eqGe (@Rules.L true (1 * 4⁻¹)) (@Rules.Scale.K (true) 1 4) (@Rules.Scale.liftUnit (true) (1 * 4⁻¹) (false) 1 4 z161))) z176) (@RealTerm.eqLe (@Rules.L true (1 * ((p.s : ℝ) ^ 7)⁻¹)) (@Rules.L true (((p.s : ℝ) ^ 7)⁻¹)) (@Rules.compareEq (true) (1 * ((p.s : ℝ) ^ 7)⁻¹) (((p.s : ℝ) ^ 7)⁻¹) (@Rules.Scale.linear (1 * ((p.s : ℝ) ^ 7)⁻¹) (((p.s : ℝ) ^ 7)⁻¹) (false) 1 0 (@Rules.Scale.left (1) (((p.s : ℝ) ^ 7)⁻¹) (false) 1 1 (@Rules.Scale.one))))))
        let z188 := (ppSum (ppMul 6 (ppLe (ppSM 2125 (pm z6)) (ppSP 64 (pa z4)) (@Pack.concludeLE _ _ _ _ _ _ _ _ (ppSP 2125 (pa z15)) (ppSM 64 (pm z14)) 0 (by decide +kernel) _ (ppSum (ppLe (ppSM 2125 (pm z15)) (ppSP 64 (pa z13)) z94) (ppMul 63 z113))))) (ppMul 63 (ppLt (pm z5) (ppSP 2 z117) (@Pack.concludeLT _ _ _ _ _ _ _ _ (pa z122) (ppSM 2 (pm z125)) 0 (by decide +kernel) (ppSum (ppLt (@Pack.negM _ _ _ (ppSP 2 (pa z125))) (pa z124) z181) (ppEq (pm z124) (pm z122) (@Rules.inv_rules (true) ((p.s : ℝ) ^ 7)).1))))))
        exact (@Pack.finish _ _ _ _ (ppSum z188 (ppSum (ppMul 14746 (ppLt (@Pack.zeroM (@Pack.Env.mk 61548 (@Pack.up 61548 (@Pack.up 61548 (@Pack.up 61548 1))) z3)) z117 (@Rules.one_rule))) (ppMul 63 (ppRev (ppSM 7 (pm z4)) (pa z5) (@Rules.npowLit (true) ((p.s : ℝ)) (7) (by decide +kernel)).2.2.1)))) (by decide +kernel))))
  have hq : (p.s : ℝ) ^ 3 ≤ σ * p.q := by
    exact (Classical.byContradiction (fun hc0 => by
      let z12 := (pc (@Rules.L true ((p.s : ℝ) ^ 3)) (pc (@Rules.L true ((p.q : ℝ))) (pc (@Rules.L true (σ)) (pc (@Rules.L true (σ * (p.q : ℝ))) (pc (@Rules.L true (p.X)) (pc (@Rules.L true (p.X ^ 1000)) (pc (@Rules.L true (p.H)) (pc (@Rules.L true (p.H ^ 3)) (pc (@Rules.L true (2)) (pc (@Rules.Scale.K (true) 5 1) (pc (1) (pc (@Rules.Scale.K (true) 9765625 1) (@Pack.Slots.nil 116662960)))))))))))))
      let z19 := (pc (@Rules.Scale.K (true) 2 1) (pc (@Rules.Scale.K (true) 10000000000 1) (pc (@Rules.L true (1 * (p.X ^ 510)⁻¹)) (pc (@Rules.L true (10 ^ 10)) (pc (@Rules.L true (p.X ^ 510)) (pc (@Rules.L true ((p.X ^ 510)⁻¹)) (pc (@Rules.L true ((p.s : ℝ))) z12)))))))
      let z20 := (pf z19)
      let z21 := (pt z20)
      let z22 := (pt z21)
      let z23 := (pt z22)
      let z24 := (pt z23)
      let z25 := (pt z24)
      let z26 := (pt z25)
      let z27 := (pt z26)
      let z28 := (pt z27)
      let z29 := (pt z28)
      let z30 := (pt z29)
      let z35 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z36 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z35)
      let z37 := (pf z35)
      let z39 := (pt z37)
      let z47 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z36) (pm z37) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z36) (pa z39) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z39)) (pa z37) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z48 := (@chainSW _ _ _ (@chainSW _ _ _ z47 (p.s_lo)) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)))
      let z49 := ((@Rules.inv_rules (true) (p.X ^ 510)).2.1 ((@Rules.npowLit (true) (p.X) (510) (by decide +kernel)).2.1 z48))
      let z51 := (@Rules.Scale.linear (1 * (p.X ^ 510)⁻¹) ((p.X ^ 510)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 510)⁻¹) (false) 1 1 (@Rules.Scale.one)))
      let z52 := (@RealTerm.eqGe (1 * (p.X ^ 510)⁻¹) ((p.X ^ 510)⁻¹) z51)
      let z53 := (@chainSW _ _ _ ((@Rules.npowLit (true) (p.X) (1000) (by decide +kernel)).2.1 z48) (@RealTerm.eqGe (p.H) (p.X ^ 1000) (p.H_eq)))
      let z55 := ((@Rules.mul_rules (true) (σ) ((p.q : ℝ))).1 (@chainSW _ _ _ (@chainSW _ _ _ z49 z52) (hσ)) (@chainSW _ _ _ ((@Rules.npowLit (true) (p.H) (3) (by decide +kernel)).2.1 z53) (p.q_lo)))
      let z63 := (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 (@Pack.up 116662960 1))))))))))))))))))
      let z65 := (pt z30)
      let z66 := (pt z65)
      let z67 := (pt z66)
      let z68 := (pt z67)
      let z69 := (pt z68)
      let z70 := (pt z69)
      let z71 := (pt z70)
      let z93 := (pa z26)
      let z99 := (pa z65)
      let z102 := (ppSum (ppSum (ppMul 383 (ppRev (ppSM 1000 (pm z65)) (pa z66) (@Rules.npowLit (true) (p.X) (1000) (by decide +kernel)).2.2.1)) (ppMul 127 (ppRev (pm z25) (pa z22) (@Rules.compareEq (true) (1 * (p.X ^ 510)⁻¹) ((p.X ^ 510)⁻¹) z51)))) (ppSum (ppMul 127 (ppEq (pm z27) (ppSP 3 z93) (@Rules.npowLit (true) ((p.s : ℝ)) (3) (by decide +kernel)).2.2.1)) (ppSum (ppMul 127 (ppRev (@Pack.negM _ _ _ (pa z24)) (pa z25) (@Rules.inv_rules (true) (p.X ^ 510)).1)) (ppMul 127 (ppEq (pm z24) (ppSP 510 z99) (@Rules.npowLit (true) (p.X) (510) (by decide +kernel)).2.2.1)))))
      let z103 := (ppSum (ppSum (ppSum (ppMul 127 (ppLt (pm z30) (pa z27) (@liftLt (true) (σ * (p.q : ℝ)) ((p.s : ℝ) ^ 3) (@Asym.realNLe ((p.s : ℝ) ^ 3) (σ * (p.q : ℝ)) (hc0)) z55))) (ppMul 10569749 (ppLt (@Pack.zeroM (@Pack.Env.mk 116662960 (@Pack.up 116662960 z63) z19)) (pa z71) (@Rules.one_rule)))) (ppSum (ppMul 383 (ppRev (pm z66) (pa z67) (@Rules.compareEq (true) (p.H) (p.X ^ 1000) (p.H_eq)))) (ppSum (ppMul 10569749 (ppRev (pm z71) (pa z69) (@Rules.Scale.linear (@Rules.L true (2)) (1) (false) 1 0 (@Rules.Scale.logTwo)))) (ppMul 127 (ppRev (ppSM 3 (pm z67)) (pa z68) (@Rules.npowLit (true) (p.H) (3) (by decide +kernel)).2.2.1))))) z102)
      let z109 := (pt z71)
      let z115 := (pm z69)
      let z126 := (ppSum (ppSum (ppMul 318335 (ppRev (pm z21) (pa z23) (@Rules.Scale.liftUnit (true) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppMul 318335 (ppRev (ppAM (ppSM 10 (pm z20)) (pm z109)) (pa z21) (@Rules.Scale.Kproduct (true) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))) (ppSum (ppMul 3183359 (ppRev z115 (pa z20) (@Rules.Scale.K2 (true)))) (ppSum (ppMul 318335 (ppRev (ppSM 10 (pm z70)) (pa z109) (@Rules.Scale.Kpower (true) 9765625 10 5 (by decide +kernel)))) (ppMul 12434 (ppLe (ppSM 594 z115) (ppSP 256 (pa z70)) (@Rules.Scale.enclose (true) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1)))))
      let z146 := (ppSum (ppMul 127 (ppLe (pm z68) (pa z28) (@liftLe (true) (p.H ^ 3) ((p.q : ℝ)) (p.q_lo) ((@Rules.npowLit (true) (p.H) (3) (by decide +kernel)).2.1 z53)))) (ppSum (ppMul 127 (ppLe (pm z22) (pa z29) (@liftLe (true) (1 * (p.X ^ 510)⁻¹) (σ) (hσ) (@chainSW _ _ _ z49 z52)))) (ppMul 127 (ppRev (ppAM (pm z29) (pm z28)) (pa z30) ((@Rules.mul_rules (true) (σ) ((p.q : ℝ))).2.2.2.2.2.2.2.2.2.2.1 z55)))))
      exact (@Pack.finish _ _ _ _ (ppSum z103 (ppSum z126 (ppSum (ppSum (ppMul 318335 (ppLe (pm z23) z93 (@liftLe (true) (10 ^ 10) ((p.s : ℝ)) (p.s_lo) z47))) (ppMul 318719 (ppLe (pm z26) z99 (@liftLe (true) ((p.s : ℝ)) (p.X) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)) (@chainSW _ _ _ z47 (p.s_lo)))))) z146))) (by decide +kernel))))
  have hσ₀ := lt_of_lt_of_le (one_div_pos.mpr (pow_pos p.X_pos _)) hσ
  obtain ⟨m, ν, mp, νp, hm, fit⟩ := choose_parameters hs ha.1 ha.2 hσ₀ hσ' hq
  exact ⟨m, ν, mp, νp, hm, fit.many, b.move str fit (affordable hσ hm fit.many)⟩

end OAI.NumberTheory.ABC.ValuationEffective.Fold.Pad
end
end
