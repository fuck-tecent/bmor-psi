import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports
import Conjectures.Goldbach.BealValuationHeight.Plans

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

variable {M I J : Type} [Fintype I] [Fintype J] {h e d : ℝ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma word [Monoid M] {P : PacketSys M} {ℓ : ℕ}
    {S : Set M} {g : I → M} {z : M} {n : ℕ}
    (move : ∀ a ∈ S, Match g (fun i => g i * a) d ∧ IdTrip P ℓ g (fun i => g i * a) h e)
    (hz : z ∈ S ^ n) :
    IdTrip P ℓ g (fun i => g i * z) (n * h) (n * (e + 2 * d)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdTrip.refl P ℓ g
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha
    
    simp only [← mul_assoc]
    refine (trip.trans (IdTrip.rematch (· * b) m.symm (ih hb))).mono ?_ ?_ <;>
      rw [Nat.cast_succ] <;> exact le_of_eq (by ring)

end

section

variable {p : Params} {L : ℝ} {m ν : ℕ}


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma scales (hL : p.X ^ 100 ≤ L) : Scales p.s L (L / (8 * p.s)) :=
  Scales.of_ge (by 
    exact (Classical.byContradiction (fun hc0 => by
      let z3 := (pc (↑1000) (pc ((p.s : ℝ)) (pc (1) (@Pack.Slots.nil 40000000008))))
      let z4 := (pf z3)
      let z6 := (pt z4)
      let z7 := (pt z6)
      let z8 := (pa z7)
      let z22 := (@Pack.finish _ _ _ _ (ppSum (ppSum (ppLe (pm z4) (ppSP 1000 z8) (@RealTerm.eqLe (↑1000) (@RealTerm.scale 1000 (1)) (@Rules.Scale.linear (↑1000) (1) (false) 1000 0 (@Rules.Scale.nat (1000))))) (ppLe (ppSM 10000000000 (pm z7)) (pa z6) (@chainWW _ _ _ (@RealTerm.eqGe (10 ^ 10) (@RealTerm.scale 10000000000 (1)) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))) (p.s_lo)))) (ppSum (ppMul 9999998999 (ppLt (@Pack.zeroM (@Pack.Env.mk 40000000008 (@Pack.up 40000000008 (@Pack.up 40000000008 (@Pack.up 40000000008 1))) z3)) z8 (@Rules.one_rule))) (ppLt (pm z6) (pa z4) (@Asym.natNLe (1000) (p.s) (hc0)).1))) (by rfl))
      exact z22))) (by 
    exact (Classical.byContradiction (fun hc0 => by
      let z11 := (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 4)) (pc (@Rules.L false (p.X ^ 100)) (pc (@Rules.Scale.K false 5 1) (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (2)) (pc (@Rules.L false (L)) (pc (1) (@Pack.Slots.nil 26426744844060301718156))))))))))))
      let z19 := (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) z11))))))))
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
      let z31 := (pt z30)
      let z32 := (pt z31)
      let z33 := (pt z32)
      let z34 := (pt z33)
      let z35 := (pt z34)
      let z36 := (pt z35)
      let z37 := (pt z36)
      let z40 := (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)
      let z48 := (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 1))))))))))))
      let z53 := (pt z37)
      let z54 := (pa z53)
      let z56 := (ppSum (ppMul 63 (ppLt (pm z37) (pa z30) (@liftLt (false) (L) ((p.s : ℝ) ^ 4) (@Asym.realNLe ((p.s : ℝ) ^ 4) (L) (hc0)) (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z40) (hL))))) (ppMul 1884850692810185107734 (ppLt (@Pack.zeroM (@Pack.Env.mk 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 (@Pack.up 26426744844060301718156 z48))))))) z19)) z54 (@Rules.one_rule))))
      let z72 := (pa z29)
      let z86 := (ppSum (ppMul 274877906943999999 (ppRev (ppSM 300 (pm z29)) (pa z28) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1)) (ppSum (ppMul 419430399 (ppRev (ppSM 10000 (pm z26)) (pa z27) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by rfl)).2.2.1)) (ppMul 82463372083199999743 (ppRev (pm z35) (pa z22) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
      let z87 := (ppSum (ppSum z56 (ppSum (ppMul 27380416511999999914 (ppLt (ppSM 69 (pm z53)) (ppSP 100 (pa z36)) (@Rules.log_two_false).1)) (ppSum (ppMul 4194303999999 (ppRev (pm z24) (pa z25) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 6399 (ppRev (pm z21) (pa z23) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2))))) (ppSum (ppSum (ppMul 63 (ppRev (ppSM 100 (pm z20)) (pa z31) (@Rules.npowLit (false) (p.X) (100) (by rfl)).2.2.1)) (ppMul 63 (ppEq (pm z30) (ppSP 4 z72) (@Rules.npowLit (false) ((p.s : ℝ)) (4) (by rfl)).2.2.1))) z86))
      let z93 := (pm z36)
      let z106 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z107 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z106)
      let z108 := (pf z106)
      let z110 := (pt z108)
      let z119 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z107) (pm z108) 0 (by rfl) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z107) (pa z110) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z110)) (pa z108) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
      let z145 := (ppSum (ppMul 4194303999999 (ppLt (ppSM 65536 (pm z28)) (ppAP (pa z24) (ppSP 1048576 z54)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppSum (ppMul 6399 (ppLt (ppSM 65536 (pm z27)) (ppAP (pa z21) (ppSP 1048576 z54)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))) (ppMul 63 (ppLe (pm z31) (pa z37) (@liftLe (false) (p.X ^ 100) (L) (hL) ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z40))))))
      let z147 := (ppSum (ppSum (ppSum (ppMul 82463372083199999743 (ppRev (ppAM (ppSM 10 (pm z34)) (pm z33)) (pa z35) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by rfl) (by rfl)))) (ppMul 824633720831999997439 (ppRev z93 (pa z34) (@Rules.Scale.K2 (false))))) (ppSum (ppMul 82463372083199999743 (ppRev (ppSM 10 (pm z32)) (pa z33) (@Rules.Scale.Kpower (false) 9765625 10 5 (by rfl)))) (ppSum (ppMul 3221225471999999989 (ppLe (ppSM 594 z93) (ppSP 256 (pa z32)) (@Rules.Scale.enclose (false) 5 256 594 595 (by rfl) (by rfl)).1)) (ppMul 82463372083199999743 (ppLe (pm z22) z72 z119))))) (ppSum (ppSum (ppMul 4194303999999 (ppLe (pm z25) (pa z26) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppMul 6399 (ppLe (pm z23) (pa z20) (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1)))) z145))
      exact (@Pack.finish _ _ _ _ (ppSum z87 z147) (by rfl)))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma stable (hL : p.X ^ 100 ≤ L) {z : G p.s ℤ} (hz : Tiny (p.X ^ 20) z) :
    Match Box.val (fun i : Box p.s L => i.val * z) (1 / p.X ^ 70) := by
  refine match_mono (Box.match_right (scales hL) ?_).symm ?_
  · refine bound_dil_sub fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr ?_)
    exact (Classical.byContradiction (fun hc0 => by
      let z10 := (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (p.X ^ 20)) (pc (@Rules.L false (p.X ^ 100)) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 8 1) (pc (@Rules.L false (8 * (p.s : ℝ))) (pc (@Rules.L false (2)) (pc (@Rules.L false (p.X)) (pc (1) (pc (@Rules.L false ((8 * (p.s : ℝ))⁻¹)) (@Pack.Slots.nil 76059036013693764028385134178610708480)))))))))))
      let z19 := (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false (L)) (pc (@Rules.L false (L * (8 * (p.s : ℝ))⁻¹)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) z10)))))))))
      let z20 := (pf z19)
      let z21 := (pt z20)
      let z22 := (pt z21)
      let z23 := (pt z22)
      let z24 := (pt z23)
      let z25 := (pt z24)
      let z27 := (pt z25)
      let z28 := (pt z27)
      let z29 := (pt z28)
      let z30 := (pt z29)
      let z31 := (pt z30)
      let z33 := (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)
      let z34 := (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z33) (hL))
      let z37 := (pc ((p.s : ℝ)) (pc (8 * (p.s : ℝ)) (@Pack.Slots.nil 36)))
      let z39 := (pf z37)
      let z40 := (pt z39)
      let z46 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z47 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z46)
      let z48 := (pf z46)
      let z50 := (pt z48)
      let z58 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z47) (pm z48) 0 (by rfl) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z47) (pa z50) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z50)) (pa z48) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z62 := (@Rules.Scale.left (8) ((p.s : ℝ)) (false) 8 1 (@Rules.Scale.nat 8))
      let z65 := ((@Rules.mul_rules (false) (L) ((8 * (p.s : ℝ))⁻¹)).1 z34 ((@Rules.inv_rules (false) (8 * (p.s : ℝ))).2.1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 36 (@Pack.up 36 (@Pack.up 36 1)) z37)) (pm z40) 0 (by rfl) (ppSum (ppMul 7 (ppLt (@Pack.zeroM (@Pack.Env.mk 36 (@Pack.up 36 (@Pack.up 36 1)) z37)) (pa z39) (@chainSW _ _ _ z58 (Params.bounds p).1))) (ppRev (ppSM 8 (pm z39)) (pa z40) (@Rules.Scale.linear (8 * (p.s : ℝ)) ((p.s : ℝ)) (false) 8 0 z62))))))
      let z72 := (pf (pc (↑r.step * L) (pc (-(L / (8 * (p.s : ℝ)))) (pc (p.X ^ 20) (pc (-(L / (8 * (p.s : ℝ))) + ↑r.step * L) (pc (L * (8 * (p.s : ℝ))⁻¹) (@Pack.Slots.nil 24)))))))
      let z73 := (pt z72)
      let z74 := (pt z73)
      let z75 := (pt z74)
      let z76 := (pt z75)
      let z77 := (pa z76)
      let z93 := (@Rules.Scale.linear (↑1) (1) (false) 1 0 (@Rules.Scale.nat (1)))
      let z94 := (@chainSW _ _ _ (@Rules.one_rule) (@RealTerm.eqGe (↑1) (1) z93))
      let z95 := (@Asym.natLe (1) (r.step) (have this := Root.step_pos r;
      this))
      let z96 := ((@Rules.mul_rules (false) (↑r.step) (L)).1 (@chainSW _ _ _ z94 z95) z34)
      let z110 := (pc (@Rules.L false (L * (8 * (p.s : ℝ))⁻¹)) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (↑1)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 8 1) (pc (@Rules.L false (8 * (p.s : ℝ))) (pc (@Rules.L false (2)) (pc (@Rules.L false (1)) (pc (@Rules.L false ((8 * (p.s : ℝ))⁻¹)) (pc (1) (@Pack.Slots.nil 2470228)))))))))))))
      let z115 := (pc (@Rules.L false (L)) (pc (@Rules.L false (↑r.step)) (pc (@Rules.Scale.K false 5 1) (pc (@Rules.L false (↑r.step * L)) (pc (@Rules.Scale.K false 9765625 1) z110)))))
      let z116 := (pf z115)
      let z117 := (pt z116)
      let z118 := (pt z117)
      let z119 := (pt z118)
      let z120 := (pt z119)
      let z121 := (pt z120)
      let z123 := (pt z121)
      let z124 := (pt z123)
      let z125 := (pt z124)
      let z126 := (pt z125)
      let z127 := (pt z126)
      let z128 := (pt z127)
      let z129 := (pt z128)
      let z130 := (pt z129)
      let z131 := (pa z130)
      let z133 := (pt z130)
      let z142 := (@Pack.Env.mk 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 (@Pack.up 2470228 1))))))))))))))))) z115)
      let z143 := (pt z133)
      let z144 := (pt z143)
      let z156 := (pm z127)
      let z160 := (pm z130)
      let z165 := (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))
      let z168 := (ppSum (ppSum (ppSum (ppMul 6399 (ppRev (pm z133) (pa z124) (@Rules.compareEq (false) (↑1) (1) z93))) (ppMul 155456 (ppLt (@Pack.zeroM z142) (pa z144) (@Rules.one_rule)))) (ppSum (ppMul 6399 (ppRev (@Pack.zeroM z142) (pa z133) (@Rules.log_one_rule (false)))) (ppMul 2252 (ppLt (ppSM 69 (pm z144)) (ppSP 100 z131) (@Rules.log_two_false).1)))) (ppSum (ppSum (ppMul 6399 (ppEq (pm z143) (pm z129) (@Rules.inv_rules (false) (8 * (p.s : ℝ))).1)) (ppMul 6399 (ppRev (ppSM 3 z156) (pa z128) (@Rules.Scale.Kpower (false) 8 3 2 (by rfl))))) (ppSum (ppMul 83199 (ppRev z160 (pa z127) (@Rules.Scale.K2 (false)))) (ppMul 6399 (ppRev (pm z123) (pa z126) z165)))))
      let z172 := (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by rfl) (by rfl))
      let z178 := (@Rules.Scale.enclose (false) 5 256 594 595 (by rfl) (by rfl))
      let z182 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z58)
      let z191 := (@Rules.Scale.lift (false) (8 * (p.s : ℝ)) ((p.s : ℝ)) (false) 8 1 z62 (by rfl))
      let z202 := ((@Rules.mul_rules (false) (L) ((8 * (p.s : ℝ))⁻¹)).2.2.2.2.2.2.2.2.2.2.1 z65)
      let z205 := (ppSum (ppSum (ppSum (ppMul 6399 (ppRev (ppAM (ppSM 10 z156) (pm z120)) (pa z123) z172)) (ppMul 6399 (ppRev (ppSM 10 (pm z118)) (pa z120) (@Rules.Scale.Kpower (false) 9765625 10 5 (by rfl))))) (ppSum (ppMul 249 (ppLe (ppSM 594 z160) (ppSP 256 (pa z118)) z178.1)) (ppMul 6399 (ppLe (pm z126) (pa z125) z182)))) (ppSum (ppSum (ppMul 6399 (ppLe (pm z124) (pa z117) (@liftLe (false) (↑1) (↑r.step) z95 z94))) (ppMul 6399 (ppRev (ppAM (pm z125) (pm z128)) (pa z129) (z191.1 (@chainSW _ _ _ z58 (Params.bounds p).1))))) (ppSum (ppMul 6399 (ppRev (ppAM (pm z117) (pm z116)) (pa z119) ((@Rules.mul_rules (false) (↑r.step) (L)).2.2.2.2.2.2.2.2.2.2.1 z96))) (ppMul 6399 (ppEq (pm z121) (ppAP (pa z116) (pa z143)) z202)))))
      let z207 := (@revLe (@RealTerm.le (↑r.step * L) (@RealTerm.scale 2 (L * (8 * (p.s : ℝ))⁻¹))) (@Rules.L false (↑r.step * L)) (@RealTerm.add (@Rules.L false (L * (8 * (p.s : ℝ))⁻¹)) (@RealTerm.scale 1 (@Rules.L false (2)))) (@Rules.compareLe (false) (false) (false) 0 1 (↑r.step * L) (L * (8 * (p.s : ℝ))⁻¹) z96) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppAP (pa z121) (ppSP 1 z131)) (pm z119) 6399 (by rfl) (ppSum z168 z205)))
      let z210 := (ppSum (ppSum (ppLt (pm z75) (pa z74) (@Asym.realNLe (p.X ^ 20) (-(L / (8 * (p.s : ℝ))) + ↑r.step * L) (hc0))) (ppRev (ppAM (pm z73) (pm z72)) (pa z75) (@Rules.add_rule (-(L / (8 * (p.s : ℝ)))) (↑r.step * L)))) (ppSum (ppRev (@Pack.negM _ _ _ z77) (pa z73) (@Rules.neg_rule (L / (8 * (p.s : ℝ))))) (ppLt (ppSM 2 (pm z76)) (pa z72) (@RealTerm.notLe (↑r.step * L) (@RealTerm.scale 2 (L * (8 * (p.s : ℝ))⁻¹)) z207))))
      let z217 := (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 1))))))))
      let z221 := (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 z217))))))))
      let z224 := (pt z31)
      let z225 := (pt z224)
      let z226 := (pt z225)
      let z227 := (pt z226)
      let z228 := (pt z227)
      let z229 := (pt z228)
      let z230 := (pt z229)
      let z231 := (pa z230)
      let z244 := (ppSum (ppSum (ppMul 19660799 (ppLe (pm z25) (pa z31) (@Rules.compareLe (false) (false) (false) 0 0 (L * (8 * (p.s : ℝ))⁻¹) (p.X ^ 20) z65 (@Pack.concludeLE _ _ _ _ _ _ _ _ z77 (pm z74) 0 (by rfl) _ z210)))) (ppMul 19014759003423441004002154739446448127 (ppLt (@Pack.zeroM (@Pack.Env.mk 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 (@Pack.up 76059036013693764028385134178610708480 z221))) z19)) z231 (@Rules.one_rule)))) (ppSum (ppMul 589823 (ppLt (ppSM 100 (pm z228)) (ppSP 70 z231) (@Rules.log_two_false).2)) (ppSum (ppMul 1030792151039999999 (ppRev (pm z22) (pa z23) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 1572863999 (ppRev (pm z20) (pa z21) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)))))
      let z249 := (pa z229)
      let z259 := (pt z230)
      let z263 := (ppSum (ppSum (ppMul 19660799 (ppRev (ppSM 100 (pm z229)) (pa z224) (@Rules.npowLit (false) (p.X) (100) (by rfl)).2.2.1)) (ppMul 19660799 (ppEq (pm z31) (ppSP 20 z249) (@Rules.npowLit (false) (p.X) (20) (by rfl)).2.2.1))) (ppSum (ppMul 65535 (ppRev (ppSM 300 (pm z29)) (pa z30) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1)) (ppSum (ppMul 103079215103999 (ppRev (ppSM 10000 (pm z27)) (pa z28) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by rfl)).2.2.1)) (ppMul 19660799 (ppRev (@Pack.negM _ _ _ (pa z227)) (pa z259) (@Rules.inv_rules (false) (8 * (p.s : ℝ))).1)))))
      let z279 := (pa z22)
      let z283 := (ppSum (ppMul 1030792151039999999 (ppLe (pm z23) (pa z27) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppSum (ppMul 1572863999 (ppLe (pm z21) z249 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1))) (ppLt (ppSM 65536 (pm z30)) (ppAP z279 (ppSP 1048576 z231)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))))
      let z311 := (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (2)) (pc (@Rules.L false (1)) (pc (1) (@Pack.Slots.nil 17763960)))))
      let z312 := (pf z311)
      let z313 := (pt z312)
      let z314 := (pt z313)
      let z320 := (@Pack.up 17763960 (@Pack.up 17763960 (@Pack.up 17763960 1)))
      let z325 := (pt z314)
      let z326 := (pa z325)
      let z330 := (pf (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 680))))
      let z332 := (pt z330)
      let z345 := (pf (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false ((p.s : ℝ))) (pc (1) (@Pack.Slots.nil 7346224)))))
      let z346 := (pt z345)
      let z347 := (pt z346)
      let z352 := (@Pack.Slots.nil 25508)
      let z356 := (pf (pc (@Rules.L false (10 ^ 10)) (pc (1) (pc (@Rules.L false ((p.s : ℝ))) z352))))
      let z357 := (pt z356)
      let z359 := (pt z357)
      let z366 := (pf (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.Scale.K false 10000000000 1) (pc (1) z352))))
      let z367 := (pt z366)
      let z368 := (pt z367)
      let z378 := (pf (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.Scale.K false 2 1) (pc (1) (@Pack.Slots.nil 17874000))))))
      let z379 := (pt z378)
      let z380 := (pt z379)
      let z381 := (pt z380)
      let z384 := (pm z381)
      let z390 := (pf (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 1076)))))
      let z391 := (pt z390)
      let z392 := (pt z391)
      let z408 := (pf (pc (@Rules.Scale.K false 5 1) (pc (@Rules.Scale.K false 9765625 1) (pc (1) (@Pack.Slots.nil 1382920)))))
      let z409 := (pt z408)
      let z410 := (pt z409)
      let z419 := (pf (pc (@Rules.Scale.K false 5 1) (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 503944)))))
      let z420 := (pt z419)
      let z421 := (pt z420)
      let z436 := (ppSum (ppMul 9 (ppLt (ppSM 20493 (pm z410)) (ppSP 12800 (pa z408)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 20493 (pa z421)) (ppSM 12800 (pm z419)) 1 (by rfl) (ppSum (ppMul 593 (ppLt (ppSM 69 (pm z421)) (ppSP 100 (pa z420)) (@Rules.log_two_false).1)) (ppMul 99 (ppLe (ppSM 594 (pm z420)) (ppSP 256 (pa z419)) z178.1)))))) (ppMul 12799 (ppRev (ppSM 10 (pm z408)) (pa z409) (@Rules.Scale.Kpower (false) 9765625 10 5 (by rfl)))))
      let z444 := (ppSum (ppMul 12799 (ppLt (ppSM 69 z384) (ppSP 100 (pa z380)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 69 (pa z392)) (ppSM 100 (pm z390)) 0 (by rfl) (ppSum (ppLt (ppSM 69 (pm z392)) (ppSP 100 (pa z391)) (@Rules.log_two_false).1) (ppMul 99 (ppRev (pm z391) (pa z390) (@Rules.Scale.K2 (false)))))))) (ppSum (ppMul 99 (ppLt (ppSM 20493 z384) (ppSP 1280 (pa z378)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 20493 (pa z410)) (ppSM 1280 (pm z409)) 9 (by rfl) z436))) (ppMul 127999 (ppRev (ppAM (ppSM 10 (pm z380)) (pm z378)) (pa z379) z172))))
      let z455 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z357)) (ppSM 256 (pm z359)) 0 (by rfl) (ppSum (ppLt (ppSM 5865 (pm z357)) (ppSP 256 (pa z356)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z368)) (ppSM 256 (pm z366)) 0 (by rfl) (ppSum (ppLt (ppSM 5865 (pm z368)) (ppSP 256 (pa z367)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z381)) (ppSM 256 (pm z379)) 499 (by rfl) z444)) (ppMul 255 (ppRev (pm z367) (pa z366) z165))))) (ppMul 255 (ppLe (pm z356) (pa z359) z182))))
      let z465 := (ppSum (ppSum (ppMul 639 (ppLe (pm z314) (@Pack.zeroP (@Pack.Env.mk 17763960 (@Pack.up 17763960 z320) z311)) (@RealTerm.eqLe (@Rules.L false (1)) (@RealTerm.zero) (@Rules.log_one_rule (false))))) (ppMul 4095 (ppLt (ppSM 10 (pm z313)) (ppSP 7 z326) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 10 (pa z330)) (ppSM 7 (pm z332)) 9 (by rfl) (ppLt (ppSM 100 (pm z330)) (ppSP 70 (pa z332)) (@Rules.log_two_false).2))))) (ppSum (ppMul 9 (ppLt (ppSM 439875 (pm z325)) (ppSP 64 (pa z312)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 439875 (pa z347)) (ppSM 64 (pm z345)) 3 (by rfl) (ppSum (ppMul 299 (ppLt (ppSM 5865 (pm z347)) (ppSP 256 (pa z346)) z455)) (ppMul 255 (ppRev (ppSM 300 (pm z346)) (pa z345) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1)))))) (ppMul 4370077 (ppLt (@Pack.zeroM (@Pack.Env.mk 17763960 (@Pack.up 17763960 z320) z311)) z326 (@Rules.one_rule)))))
      let z467 := (@revLe (@RealTerm.le ((p.s : ℝ) ^ 300) (@RealTerm.scale 18446744073709551616 (1))) (@Rules.L false ((p.s : ℝ) ^ 300)) (@RealTerm.add (@Rules.L false (1)) (@RealTerm.scale 64 (@Rules.L false (2)))) (@Rules.compareLe (false) (false) (false) 0 64 ((p.s : ℝ) ^ 300) (1) ((@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.1 (@chainSW _ _ _ z58 (Params.bounds p).1))) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppAP (pa z314) (ppSP 64 (pa z313))) (pm z312) 639 (by rfl) z465))
      let z471 := (ppSum (ppSum (ppMul 1572863999 (ppLt (ppSM 65536 (pm z28)) (ppAP (pa z20) (ppSP 1048576 z231)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))) (ppMul 19660799 (ppEq (pm z227) (ppAP (pa z29) (pa z226)) (z191.1 (@chainSW _ _ _ z58 (Params.bounds p).1))))) (ppSum (ppMul 19660799 (ppLe (pm z224) (pa z24) (@liftLe (false) (p.X ^ 100) (L) (hL) ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z33)))) (ppSum (ppMul 19660799 (ppRev (ppAM (pm z24) (pm z259)) (pa z25) z202)) (ppMul 1030792151039999998 (ppLt (ppSM 18446744073709551616 (pm z230)) z279 (@RealTerm.notLe ((p.s : ℝ) ^ 300) (@RealTerm.scale 18446744073709551616 (1)) z467))))))
      exact (@Pack.finish _ _ _ _ (ppSum (ppSum z244 z263) (ppSum (ppSum (ppSum (ppMul 19660799 (ppEq (pm z226) (ppSP 3 (pa z225)) (@Rules.Scale.Kpower (false) 8 3 2 (by rfl)))) (ppMul 58982399 (ppEq (pm z225) (pa z228) (@Rules.Scale.K2 (false))))) z283) z471)) (by rfl))))
  · exact (Classical.byContradiction (fun hc0 => by
      let z10 := (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false (1 * (p.X ^ 70)⁻¹)) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.Scale.K false 8 1) (pc (@Rules.L false (8 * (p.s : ℝ))) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false ((8 * (p.s : ℝ))⁻¹)) (pc (@Rules.L false (2)) (pc (@Rules.L false (L)) (pc (1) (@Pack.Slots.nil 676510215881857130049127348)))))))))))
      let z20 := (pc (-(L / (8 * (p.s : ℝ)) / 2)) (pc (@Rules.L false (Real.exp (-(L / (8 * (p.s : ℝ)) / 2)))) (pc (@Rules.L false (p.X ^ 100)) (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc (@Rules.Scale.K false 5 1) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) z10))))))))))
      let z29 := (pc (@Rules.L false (L * (8 * (p.s : ℝ))⁻¹)) (pc (L * (8 * (p.s : ℝ))⁻¹) (pc (L / (8 * (p.s : ℝ)) * 2⁻¹) (pc (@Rules.L false (p.X ^ 70)) (pc (@Rules.L false ((p.X ^ 70)⁻¹)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) z20)))))))))
      let z30 := (pf z29)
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
      let z42 := (pt z41)
      let z43 := (pt z42)
      let z44 := (pt z43)
      let z45 := (pt z44)
      let z46 := (pt z45)
      let z47 := (pt z46)
      let z48 := (pt z47)
      let z49 := (pt z48)
      let z50 := (pt z49)
      let z54 := (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)
      let z57 := (@Rules.Scale.linear (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 70)⁻¹) (false) 1 1 (@Rules.Scale.one)))
      let z64 := (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 1))))))))))
      let z69 := (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 z64))))))))))
      let z74 := (@Pack.Env.mk 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 (@Pack.up 676510215881857130049127348 z69))))))))) z29)
      let z75 := (pt z50)
      let z76 := (pt z75)
      let z77 := (pt z76)
      let z78 := (pt z77)
      let z79 := (pt z78)
      let z80 := (pt z79)
      let z81 := (pt z80)
      let z82 := (pt z81)
      let z83 := (pa z82)
      let z89 := (ppSum (ppMul 49 (ppLt (pm z50) (pa z40) (@liftLt (false) (1 * (p.X ^ 70)⁻¹) (Real.exp (-(L / (8 * (p.s : ℝ)) / 2))) (@Asym.realNLe (Real.exp (-(L / (8 * (p.s : ℝ)) / 2))) (1 / p.X ^ 70) (hc0)) (@chainSW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 70)).2.1 ((@Rules.npowLit (false) (p.X) (70) (by rfl)).2.1 z54)) (@RealTerm.eqGe (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) z57))))) (ppSum (ppMul 48251146958218108271034111 (ppLt (@Pack.zeroM z74) z83 (@Rules.one_rule))) (ppMul 700923689041919999406847 (ppLt (ppSM 69 (pm z82)) (ppSP 100 (pa z80)) (@Rules.log_two_false).1))))
      let z105 := (ppSum z89 (ppSum (ppSum (ppMul 107371888639999999 (ppRev (pm z46) (pa z49) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 163836499 (ppRev (pm z43) (pa z44) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2))) (ppSum (ppMul 1638399 (ppRev (ppSM 100 (pm z42)) (pa z41) (@Rules.npowLit (false) (p.X) (100) (by rfl)).2.2.1)) (ppMul 49 (ppRev (pm z34) (pa z50) (@Rules.compareEq (false) (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) z57))))))
      let z124 := (pa z42)
      let z136 := (ppSum (ppSum (ppSum (ppMul 49 (ppEq (pm z40) (pa z39) (@Rules.exp_false (-(L / (8 * (p.s : ℝ)) / 2))).2)) (ppMul 7036724093911039999999 (ppRev (ppSM 300 (pm z37)) (pa z38) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1))) (ppSum (ppMul 10737188863999 (ppRev (ppSM 10000 (pm z35)) (pa z36) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by rfl)).2.2.1)) (ppMul 49 (ppRev (@Pack.negM _ _ _ (pa z33)) (pa z34) (@Rules.inv_rules (false) (p.X ^ 70)).1)))) (ppSum (ppSum (ppMul 49 (ppEq (pm z39) (pm z32) (@Rules.neg_rule (L / (8 * (p.s : ℝ)) / 2)))) (ppMul 49 (ppEq (pm z33) (ppSP 70 z124) (@Rules.npowLit (false) (p.X) (70) (by rfl)).2.2.1))) (ppSum (ppMul 24 (ppRev (pm z31) (ppSP 2 (pa z32)) (@Rules.Scale.linear (L / (8 * (p.s : ℝ)) * 2⁻¹) (L / (8 * (p.s : ℝ))) (false) 1 1 (@Rules.Scale.right (L / (8 * (p.s : ℝ))) (2⁻¹) (false) 1 2 (@Rules.Scale.inv (2) (false) 2 1 (@Rules.Scale.nat 2)))))) (ppMul 1638399 (ppRev (@Pack.negM _ _ _ (pa z77)) (pa z79) (@Rules.inv_rules (false) (8 * (p.s : ℝ))).1)))))
      let z137 := (pm z80)
      let z138 := (pa z78)
      let z162 := (pa z37)
      let z165 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
      let z166 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z165)
      let z167 := (pf z165)
      let z169 := (pt z167)
      let z177 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z166) (pm z167) 0 (by rfl) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z166) (pa z169) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z169)) (pa z167) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
      let z181 := (ppSum (ppSum (ppMul 21110172281733119978700799 (ppRev z137 z138 (@Rules.Scale.K2 (false)))) (ppSum (ppMul 1638399 (ppEq (pm z76) (ppSP 3 z138) (@Rules.Scale.Kpower (false) 8 3 2 (by rfl)))) (ppMul 2111017228173311998361599 (ppRev (pm z48) (pa z75) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))) (ppSum (ppSum (ppMul 2111017228173311998361599 (ppRev (ppAM (ppSM 10 (pm z78)) (pm z47)) (pa z48) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by rfl) (by rfl)))) (ppMul 2111017228173311998361599 (ppRev (ppSM 10 (pm z45)) (pa z47) (@Rules.Scale.Kpower (false) 9765625 10 5 (by rfl))))) (ppSum (ppMul 82461610475519999935999 (ppLe (ppSM 594 z137) (ppSP 256 (pa z45)) (@Rules.Scale.enclose (false) 5 256 594 595 (by rfl) (by rfl)).1)) (ppMul 2111017228173311998361599 (ppLe (pm z75) z162 (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z177))))))
      let z199 := (ppSum (ppMul 107371888639999999 (ppLt (ppSM 65536 (pm z38)) (ppAP (pa z46) (ppSP 1048576 z83)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppMul 163836499 (ppLt (ppSM 65536 (pm z36)) (ppAP (pa z43) (ppSP 1048576 z83)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))))
      let z203 := (@Rules.Scale.left (8) ((p.s : ℝ)) (false) 8 1 (@Rules.Scale.nat 8))
      let z217 := (pc (8 * (p.s : ℝ)) (pc ((p.s : ℝ)) (@Pack.Slots.nil 36)))
      let z218 := (@Pack.zeroP (@Pack.Env.mk 36 (@Pack.up 36 (@Pack.up 36 1)) z217))
      let z219 := (pf z217)
      let z220 := (pm z219)
      let z221 := (@Pack.zeroM (@Pack.Env.mk 36 (@Pack.up 36 (@Pack.up 36 1)) z217))
      let z222 := (pt z219)
      let z223 := (pa z222)
      let z228 := (ppRev (ppSM 8 (pm z222)) (pa z219) (@Rules.Scale.linear (8 * (p.s : ℝ)) ((p.s : ℝ)) (false) 8 0 z203))
      let z231 := ((@Rules.log_rules (false) (L * (8 * (p.s : ℝ))⁻¹)).2.1 ((@Rules.mul_rules (false) (L) ((8 * (p.s : ℝ))⁻¹)).2.2.2.2.1 (@chainWW _ _ _ (@Rules.powEvenRules (p.X) (100) (@Rules.powEven 50)).1 (hL)) ((@Rules.inv_rules (false) (8 * (p.s : ℝ))).2.2.2.1 (@Pack.concludeLE _ _ _ _ _ _ _ _ z218 z220 0 (by rfl) _ (ppSum (ppMul 7 (ppLe z221 z223 (@Rules.nat_rules (p.s)).1)) z228)))))
      let z240 := ((@Rules.mul_rules (false) (L) ((8 * (p.s : ℝ))⁻¹)).2.2.2.2.2.2.2.2.2.2.1 ((@Rules.mul_rules (false) (L) ((8 * (p.s : ℝ))⁻¹)).1 (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z54) (hL)) ((@Rules.inv_rules (false) (8 * (p.s : ℝ))).2.1 (@Pack.concludeLT _ _ _ _ _ _ _ _ z218 z220 0 (by rfl) (ppSum (ppMul 7 (ppLt z221 z223 (@chainSW _ _ _ z177 (Params.bounds p).1))) z228)))))
      let z243 := (ppSum (ppSum (ppSum (ppMul 107371888639999999 (ppLe (pm z49) (pa z35) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppMul 163836499 (ppLe (pm z44) z124 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1)))) z199) (ppSum (ppSum (ppMul 1638399 (ppEq (pm z77) (ppAP z162 (pa z76)) ((@Rules.Scale.lift (false) (8 * (p.s : ℝ)) ((p.s : ℝ)) (false) 8 1 z203 (by rfl)).1 (@chainSW _ _ _ z177 (Params.bounds p).1)))) (ppMul 1638399 (ppLe (pm z41) (pa z81) (@liftLe (false) (p.X ^ 100) (L) (hL) ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z54))))) (ppSum (ppMul 24 (ppLt (ppSM 65536 (pm z30)) (ppAP (pa z31) (ppSP 1048576 z83)) z231)) (ppMul 1638399 (ppRev (ppAM (pm z81) (pm z79)) (pa z30) z240)))))
      exact (@Pack.finish _ _ _ _ (ppSum (ppSum z105 z136) (ppSum z181 z243)) (by rfl))))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma initial_match {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    Match (fun b : (Box p.s L × Slot m ν) => b.1.val) (fun b => b.1.val * x) (1 / p.X ^ 70) :=
  match_batch fun _ => stable hL (hx.mono (pow_le_pow_right₀ p.one_le_X (by decide)))

include hL hm fit

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma card (hL' : L ≤ p.X ^ 101) (hm₀ : 0 < m) (hν₀ : 0 < ν) :
    log (Fintype.card (Box p.s L × Slot m ν)) ≤ p.X ^ 200 := by
  simp only [Hermite.Slot, Fintype.card_prod, Fintype.card_fin]
  exact (Classical.byContradiction (fun hc0 => by
    let z11 := (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (2)) (pc (@Rules.L false (p.X ^ 200)) (pc (1) (pc (@Rules.L false (p.X ^ 101)) (@Pack.Slots.nil 31374352355648677618359019277449953280)))))))))))
    let z21 := (pc (@Rules.L false (L)) (pc (@Rules.L false (4 * (p.s : ℝ) ^ 3)) (pc (@Rules.L false (4 * (p.s : ℝ) ^ 3 * L)) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (@Rules.L false (↑(Fintype.card (Box p.s L))))) (pc (@Rules.Scale.K false 4 1) (pc (@Rules.L false ((p.s : ℝ) ^ 3)) (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false ((p.k : ℝ))) z11))))))))))
    let z22 := (pf z21)
    let z24 := (pt z22)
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
    let z42 := (pt z41)
    let z44 := (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)
    let z45 := (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z44) (hL))
    let z50 := (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 1))))))))
    let z54 := (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 z50))))))))
    let z58 := (pa z41)
    let z70 := (ppSum (ppSum (ppMul 6553599 (ppLe (pm z22) (pa z42) (@liftLe (false) (L) (p.X ^ 101) (hL') z45))) (ppMul 7843588088912169403313426686715363327 (ppLt (@Pack.zeroM (@Pack.Env.mk 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 (@Pack.up 31374352355648677618359019277449953280 z54)))) z21)) z58 (@Rules.one_rule)))) (ppSum (ppMul 262143 (ppLt (ppSM 100 (pm z39)) (ppSP 70 z58) (@Rules.log_two_false).2)) (ppSum (ppMul 425201762303999999 (ppRev (pm z34) (pa z37) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 648806399 (ppRev (pm z31) (pa z33) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)))))
    let z72 := (pa z30)
    let z88 := (ppSum (ppSum (ppMul 6553599 (ppEq (pm z42) (ppSP 101 z72) (@Rules.npowLit (false) (p.X) (101) (by rfl)).2.2.1)) (ppMul 6553599 (ppRev (ppSM 200 (pm z30)) (pa z40) (@Rules.npowLit (false) (p.X) (200) (by rfl)).2.2.1))) (ppSum (ppMul 65535 (ppRev (ppSM 300 (pm z36)) (pa z38) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1)) (ppSum (ppMul 42520176230399 (ppRev (ppSM 10000 (pm z32)) (pa z35) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by rfl)).2.2.1)) (ppMul 6553599 (ppEq (pm z29) (ppSP 3 (pa z36)) (@Rules.npowLit (false) ((p.s : ℝ)) (3) (by rfl)).2.2.1)))))
    let z93 := (pa z39)
    let z98 := (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1)
    let z101 := (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1)
    let z104 := (pa z34)
    let z106 := ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1)
    let z112 := (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000))
    let z117 := (@Rules.Scale.left (4) ((p.s : ℝ) ^ 3) (false) 4 1 (@Rules.Scale.nat 4))
    let z118 := (@Rules.Scale.lift (false) (4 * (p.s : ℝ) ^ 3) ((p.s : ℝ) ^ 3) (false) 4 1 z117 (by rfl))
    let z121 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
    let z122 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z121)
    let z123 := (pf z121)
    let z125 := (pt z123)
    let z133 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z122) (pm z123) 0 (by rfl) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z122) (pa z125) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z125)) (pa z123) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
    let z134 := ((@Rules.npowLit (false) ((p.s : ℝ)) (3) (by rfl)).2.1 (@chainSW _ _ _ z133 (Params.bounds p).1))
    let z141 := (pc (4 * (p.s : ℝ) ^ 3) (pc ((p.s : ℝ) ^ 3) (@Pack.Slots.nil 20)))
    let z143 := (pf z141)
    let z146 := (pt z143)
    let z154 := ((@Rules.mul_rules (false) (4 * (p.s : ℝ) ^ 3) (L)).1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 20 (@Pack.up 20 (@Pack.up 20 1)) z141)) (pm z143) 0 (by rfl) (ppSum (ppMul 3 (ppLt (@Pack.zeroM (@Pack.Env.mk 20 (@Pack.up 20 (@Pack.up 20 1)) z141)) (pa z146) z134)) (ppRev (ppSM 4 (pm z146)) (pa z143) (@Rules.Scale.linear (4 * (p.s : ℝ) ^ 3) ((p.s : ℝ) ^ 3) (false) 4 0 z117)))) z45)
    let z155 := ((@Rules.mul_rules (false) (4 * (p.s : ℝ) ^ 3) (L)).2.2.2.2.2.2.2.2.2.2.1 z154)
    let z168 := (pc (@Rules.L false (2)) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (1)) (pc (1) (@Pack.Slots.nil 17763960)))))
    let z169 := (pf z168)
    let z170 := (pt z169)
    let z171 := (pt z170)
    let z177 := (@Pack.up 17763960 (@Pack.up 17763960 (@Pack.up 17763960 1)))
    let z182 := (pt z171)
    let z183 := (pa z182)
    let z187 := (pf (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 680))))
    let z189 := (pt z187)
    let z202 := (pf (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (1) (@Pack.Slots.nil 7346224)))))
    let z203 := (pt z202)
    let z204 := (pt z203)
    let z209 := (@Pack.Slots.nil 25508)
    let z213 := (pf (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false (10 ^ 10)) (pc (1) z209))))
    let z214 := (pt z213)
    let z215 := (pt z214)
    let z223 := (pf (pc (@Rules.Scale.K false 10000000000 1) (pc (1) (pc (@Rules.L false (10 ^ 10)) z209))))
    let z224 := (pt z223)
    let z226 := (pt z224)
    let z235 := (pf (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.Scale.K false 2 1) (pc (1) (@Pack.Slots.nil 17874000))))))
    let z236 := (pt z235)
    let z237 := (pt z236)
    let z238 := (pt z237)
    let z241 := (pm z238)
    let z247 := (pf (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 1076)))))
    let z248 := (pt z247)
    let z249 := (pt z248)
    let z265 := (pf (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 5 1) (pc (1) (@Pack.Slots.nil 1382920)))))
    let z266 := (pt z265)
    let z267 := (pt z266)
    let z276 := (pf (pc (@Rules.L false (2)) (pc (1) (pc (@Rules.Scale.K false 5 1) (@Pack.Slots.nil 503944)))))
    let z277 := (pt z276)
    let z279 := (pt z277)
    let z286 := (@Rules.Scale.enclose (false) 5 256 594 595 (by rfl) (by rfl))
    let z294 := (ppSum (ppMul 9 (ppLt (ppSM 20493 (pm z267)) (ppSP 12800 (pa z266)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 20493 (pa z277)) (ppSM 12800 (pm z279)) 1 (by rfl) (ppSum (ppMul 593 (ppLt (ppSM 69 (pm z277)) (ppSP 100 (pa z276)) (@Rules.log_two_false).1)) (ppMul 99 (ppLe (ppSM 594 (pm z276)) (ppSP 256 (pa z279)) z286.1)))))) (ppMul 12799 (ppRev (ppSM 10 (pm z266)) (pa z265) (@Rules.Scale.Kpower (false) 9765625 10 5 (by rfl)))))
    let z301 := (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by rfl) (by rfl))
    let z303 := (ppSum (ppMul 12799 (ppLt (ppSM 69 z241) (ppSP 100 (pa z237)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 69 (pa z249)) (ppSM 100 (pm z247)) 0 (by rfl) (ppSum (ppLt (ppSM 69 (pm z249)) (ppSP 100 (pa z248)) (@Rules.log_two_false).1) (ppMul 99 (ppRev (pm z248) (pa z247) (@Rules.Scale.K2 (false)))))))) (ppSum (ppMul 99 (ppLt (ppSM 20493 z241) (ppSP 1280 (pa z235)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 20493 (pa z267)) (ppSM 1280 (pm z265)) 9 (by rfl) z294))) (ppMul 127999 (ppRev (ppAM (ppSM 10 (pm z237)) (pm z235)) (pa z236) z301))))
    let z308 := (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))
    let z314 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z133)
    let z316 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z215)) (ppSM 256 (pm z213)) 0 (by rfl) (ppSum (ppLt (ppSM 5865 (pm z215)) (ppSP 256 (pa z214)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z224)) (ppSM 256 (pm z226)) 0 (by rfl) (ppSum (ppLt (ppSM 5865 (pm z224)) (ppSP 256 (pa z223)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z238)) (ppSM 256 (pm z236)) 499 (by rfl) z303)) (ppMul 255 (ppRev (pm z223) (pa z226) z308))))) (ppMul 255 (ppLe (pm z214) (pa z213) z314))))
    let z326 := (ppSum (ppSum (ppMul 639 (ppLe (pm z171) (@Pack.zeroP (@Pack.Env.mk 17763960 (@Pack.up 17763960 z177) z168)) (@RealTerm.eqLe (@Rules.L false (1)) (@RealTerm.zero) (@Rules.log_one_rule (false))))) (ppMul 4095 (ppLt (ppSM 10 (pm z169)) (ppSP 7 z183) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 10 (pa z187)) (ppSM 7 (pm z189)) 9 (by rfl) (ppLt (ppSM 100 (pm z187)) (ppSP 70 (pa z189)) (@Rules.log_two_false).2))))) (ppSum (ppMul 9 (ppLt (ppSM 439875 (pm z182)) (ppSP 64 (pa z170)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 439875 (pa z204)) (ppSM 64 (pm z203)) 3 (by rfl) (ppSum (ppMul 299 (ppLt (ppSM 5865 (pm z204)) (ppSP 256 (pa z202)) z316)) (ppMul 255 (ppRev (ppSM 300 (pm z202)) (pa z203) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1)))))) (ppMul 4370077 (ppLt (@Pack.zeroM (@Pack.Env.mk 17763960 (@Pack.up 17763960 z177) z168)) z183 (@Rules.one_rule)))))
    let z328 := (@revLe (@RealTerm.le ((p.s : ℝ) ^ 300) (@RealTerm.scale 18446744073709551616 (1))) (@Rules.L false ((p.s : ℝ) ^ 300)) (@RealTerm.add (@Rules.L false (1)) (@RealTerm.scale 64 (@Rules.L false (2)))) (@Rules.compareLe (false) (false) (false) 0 64 ((p.s : ℝ) ^ 300) (1) ((@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.1 (@chainSW _ _ _ z133 (Params.bounds p).1))) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppAP (pa z171) (ppSP 64 (pa z169))) (pm z170) 639 (by rfl) z326))
    let z329 := (@RealTerm.notLe ((p.s : ℝ) ^ 300) (@RealTerm.scale 18446744073709551616 (1)) z328)
    let z334 := (@Rules.Scale.zeroLinear (↑0) (1) (false) 1 (@Rules.Scale.nat (0)))
    let z335 := (@Asym.natLt (0) (Fintype.card (Box p.s L)) (have this := Fintype.card_pos;
    this))
    let z336 := (@chainWS _ _ _ (@RealTerm.eqGe (↑0) (@RealTerm.zero) z334) z335.1)
    let z338 := (@Pack.Slots.nil 12)
    let z341 := (pc (@Rules.L false (L)) (pc (@Rules.L false (4 * (p.s : ℝ) ^ 3)) (pc (@Rules.L false (4 * (p.s : ℝ) ^ 3 * L)) z338)))
    let z342 := (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 (@Pack.up 12 1))) z341)
    let z343 := (pf z341)
    let z344 := (pt z343)
    let z345 := (pt z344)
    let z350 := (pc (@Rules.L false (4 * (p.s : ℝ) ^ 3)) (pc (@Rules.Scale.K false 4 1) (pc (@Rules.L false ((p.s : ℝ) ^ 3)) z338)))
    let z351 := (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 (@Pack.up 12 1))) z350)
    let z352 := (pf z350)
    let z354 := (pt z352)
    let z355 := (pt z354)
    let z359 := (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 3)) (@Pack.Slots.nil 16)))
    let z361 := (pf z359)
    let z362 := (pt z361)
    let z369 := (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.Scale.K false 2 1) (@Pack.Slots.nil 48))))
    let z370 := (@Pack.Env.mk 48 (@Pack.up 48 (@Pack.up 48 (@Pack.up 48 1))) z369)
    let z371 := (pf z369)
    let z372 := (pt z371)
    let z374 := (pt z372)
    let z378 := (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 676)))
    let z380 := (pf z378)
    let z383 := (pt z380)
    let z390 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 676 (@Pack.up 676 (@Pack.up 676 1)) z378)) (pm z380) 99 (by rfl) (ppSum (ppMul 68 (ppLe (@Pack.zeroM (@Pack.Env.mk 676 (@Pack.up 676 (@Pack.up 676 1)) z378)) (pa z383) (@RealTerm.weaken (@RealTerm.zero) (1) (@Rules.one_rule)))) (ppLt (ppSM 69 (pm z383)) (ppSP 100 (pa z380)) (@Rules.log_two_false).1)))
    let z391 := (@RealTerm.eqGe (@Rules.Scale.K false 2 1) (@Rules.L false (2)) (@Rules.Scale.K2 (false)))
    let z396 := (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 5 1) (@Pack.Slots.nil 44)))
    let z398 := (pf z396)
    let z401 := (pt z398)
    let z405 := (pc (@Rules.L false (2)) (pc (@Rules.Scale.K false 5 1) (@Pack.Slots.nil 3400)))
    let z406 := (@Pack.Env.mk 3400 (@Pack.up 3400 (@Pack.up 3400 1)) z405)
    let z407 := (pf z405)
    let z408 := (pt z407)
    let z420 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 44 (@Pack.up 44 (@Pack.up 44 1)) z396)) (pm z398) 0 (by rfl) (ppSum (ppMul 9 (ppLt (@Pack.zeroM (@Pack.Env.mk 44 (@Pack.up 44 (@Pack.up 44 1)) z396)) (pa z401) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z406) (pm z408) 255 (by rfl) (ppSum (ppMul 593 (ppLt (@Pack.zeroM z406) (pa z407) z390)) (ppLe (ppSM 594 (pm z407)) (ppSP 256 (pa z408)) z286.1))))) (ppRev (ppSM 10 (pm z401)) (pa z398) (@Rules.Scale.Kpower (false) 9765625 10 5 (by rfl)))))
    let z429 := (ppLt (@Pack.zeroM (@Pack.Env.mk 16 (@Pack.up 16 (@Pack.up 16 1)) z359)) (pa z361) (@chainSW _ _ _ (@chainSW _ _ _ (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z370) (pm z372) 0 (by rfl) (ppSum (ppMul 9 (ppLt (@Pack.zeroM z370) (pa z374) (@chainSW _ _ _ z390 z391))) (ppSum (ppLe (@Pack.zeroM z370) (pa z371) (@RealTerm.weaken (@RealTerm.zero) (@Rules.Scale.K false 9765625 1) z420)) (ppRev (ppAM (ppSM 10 (pm z374)) (pm z371)) (pa z372) z301)))) (@RealTerm.eqGe (@Rules.L false (10 ^ 10)) (@Rules.Scale.K false 10000000000 1) z308)) z314))
    let z436 := (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 4 1) z338))
    let z438 := (pf z436)
    let z439 := (pt z438)
    let z448 := (@RealTerm.weaken (@RealTerm.zero) (@Rules.Scale.K false 4 1) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 1)) z436)) (pm z439) 0 (by rfl) (ppSum (ppMul 1 (ppLt (@Pack.zeroM (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 1)) z436)) (pa z438) (@chainSW _ _ _ z390 z391))) (ppRev (ppSM 2 (pm z438)) (pa z439) (@Rules.Scale.Kpower (false) 4 2 2 (by rfl))))))
    let z454 := (ppSum (ppLt (@Pack.zeroM z351) (pa z355) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 16 (@Pack.up 16 (@Pack.up 16 1)) z359)) (pm z362) 0 (by rfl) (ppSum (ppMul 2 z429) (ppRev (ppSM 3 (pm z361)) (pa z362) (@Rules.npowLit (false) ((p.s : ℝ)) (3) (by rfl)).2.2.1)))) (ppSum (ppLe (@Pack.zeroM z351) (pa z354) z448) (ppRev (ppAM (pm z355) (pm z354)) (pa z352) (z118.1 z134))))
    let z459 := (pc (@Rules.L false (p.X ^ 100)) (pc (@Rules.L false (p.X)) (@Pack.Slots.nil 404)))
    let z461 := (pf z459)
    let z464 := (pt z461)
    let z471 := (@Pack.concludeLE _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 404 (@Pack.up 404 (@Pack.up 404 1)) z459)) (pm z461) 0 (by rfl) _ (ppSum (ppMul 99 (ppLe (@Pack.zeroM (@Pack.Env.mk 404 (@Pack.up 404 (@Pack.up 404 1)) z459)) (pa z464) (@chainWW _ _ _ (@chainWW _ _ _ z112.1 (@RealTerm.eqGe (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) ((p.k : ℝ) ^ 10000) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)) z101))) (ppRev (ppSM 100 (pm z464)) (pa z461) (@Rules.npowLit (false) (p.X) (100) (by rfl)).2.2.1)))
    let z479 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z342) (pm z345) 0 (by rfl) (ppSum (ppLt (@Pack.zeroM z342) (pa z344) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z351) (pm z352) 0 (by rfl) z454)) (ppSum (ppLe (@Pack.zeroM z342) (pa z343) (@chainWW _ _ _ z471 (@liftLe (false) (p.X ^ 100) (L) (hL) ((@Rules.npowLit (false) (p.X) (100) (by rfl)).2.1 z44)))) (ppRev (ppAM (pm z344) (pm z343)) (pa z345) z155))))
    let z481 := (@Rules.weak_le (false) (@Rules.L false (↑(Fintype.card (Box p.s L)))) (4 * (p.s : ℝ) ^ 3 * L) (Box.card_bound (scales hL)) (@chainWW _ _ _ (@RealTerm.eqGe (@Rules.L false (1)) (@RealTerm.zero) (@Rules.log_one_rule (false))) (@liftLe (false) (1) (↑(Fintype.card (Box p.s L))) ((@Rules.nat_rules (Fintype.card (Box p.s L))).2 z336) (@Rules.one_rule))) (@RealTerm.weaken (@RealTerm.zero) (@Rules.L false (4 * (p.s : ℝ) ^ 3 * L)) z479))
    let z485 := (@Rules.L false (↑(Fintype.card (Box p.s L) * (m * ν))))
    let z499 := (pc (@Rules.Scale.K false 12 1) (pc (@Rules.L false ((p.s : ℝ) ^ 2)) (pc (@Rules.L false ((1 / p.X ^ 80) ^ 2)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (2)) (pc (@Rules.L false (p.X ^ 200)) (pc (1) (@Pack.Slots.nil 4671127667262995675452775291535130485166080)))))))))))
    let z511 := (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc z485 (pc (p.X ^ 200) (pc (@Rules.L false (↑ν)) (pc (@Rules.L false (↑m)) (pc (@Rules.L false (↑m * ↑ν)) (pc (@Rules.L false (p.X ^ 80)) (pc (@Rules.L false (↑(Fintype.card (Box p.s L)))) (pc (@Rules.Scale.K false 3 1) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (↑(Fintype.card (Box p.s L)) * ↑(m * ν))) (pc (@Rules.L false ((p.X ^ 80)⁻¹)) z499))))))))))))
    let z521 := (pc (@Rules.L false (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹)) (pc (@Rules.L false ((p.q : ℝ))) (pc (@Rules.L false (↑(Fintype.card (Box p.s L)) * (↑m * ↑ν))) (pc (@Rules.L false (p.H ^ 4)) (pc (@Rules.L false (p.H)) (pc (@Rules.L false (p.X)) (pc (@Rules.L false (p.X ^ 1000)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) z511))))))))))
    let z526 := (pc (@Rules.L false (1 * (p.X ^ 80)⁻¹)) (pc (@Rules.L false (1 / p.X ^ 80 * (p.q : ℝ))) (pc (@Rules.L false z485) (pc (@Rules.L false (((1 / p.X ^ 80) ^ 2)⁻¹)) (pc (@Rules.L false (12 * (p.s : ℝ) ^ 2)) z521)))))
    let z527 := (pf z526)
    let z528 := (pt z527)
    let z529 := (pt z528)
    let z530 := (pt z529)
    let z531 := (pt z530)
    let z532 := (pt z531)
    let z533 := (pt z532)
    let z534 := (pt z533)
    let z535 := (pt z534)
    let z536 := (pt z535)
    let z537 := (pt z536)
    let z538 := (pt z537)
    let z539 := (pt z538)
    let z540 := (pt z539)
    let z541 := (pt z540)
    let z542 := (pt z541)
    let z543 := (pt z542)
    let z544 := (pt z543)
    let z546 := (pt z544)
    let z547 := (pt z546)
    let z548 := (pt z547)
    let z549 := (pt z548)
    let z550 := (pt z549)
    let z556 := (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))
    let z559 := (@chainWS _ _ _ (@RealTerm.eqGe (↑0) (@RealTerm.zero) z334) (@Asym.natLt (0) (ν) (hν₀)).1)
    let z560 := (@revLe (@RealTerm.le ((p.q : ℝ)) (@RealTerm.zero)) (1 / p.X ^ 80 * (p.q : ℝ)) (@RealTerm.zero) ((@Rules.mul_rules (false) (1 / p.X ^ 80) ((p.q : ℝ))).2.2.2.2.2.1 (@chainWW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 80)).2.2.2.1 (@Rules.powEvenRules (p.X) (80) (@Rules.powEven 40)).1) (@RealTerm.eqGe (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) z556))) (@chainSW _ _ _ z559 (fit.many)))
    let z569 := (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 1)))))))
    let z576 := (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 z569)))))))
    let z583 := (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 z576)))))))
    let z590 := (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 z583)))))))
    let z597 := (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 z590)))))))
    let z601 := (pt z550)
    let z602 := (pt z601)
    let z603 := (pt z602)
    let z604 := (pt z603)
    let z605 := (pt z604)
    let z606 := (pt z605)
    let z607 := (pt z606)
    let z608 := (pt z607)
    let z609 := (pt z608)
    let z610 := (pt z609)
    let z611 := (pt z610)
    let z612 := (pt z611)
    let z613 := (pt z612)
    let z614 := (pt z613)
    let z615 := (pa z614)
    let z625 := (ppSum (ppSum (ppMul 9830399 (ppLe (pm z533) (pa z535) (@liftLe (false) ((p.q : ℝ)) (p.H ^ 4) (Params.bounds p).2.2.2.2.2.1 (@RealTerm.notLe ((p.q : ℝ)) (@RealTerm.zero) z560)))) (ppMul 1167781916815748918673169449411364529863167 (ppLt (@Pack.zeroM (@Pack.Env.mk 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 (@Pack.up 4671127667262995675452775291535130485166080 z597)) z526)) z615 (@Rules.one_rule)))) (ppSum (ppMul 352511 (ppLt (ppSM 100 (pm z612)) (ppSP 70 z615) (@Rules.log_two_false).2)) (ppMul 39321599 (ppEq (pm z536) (pa z538) (@Rules.compareEq (false) (p.H) (p.X ^ 1000) (Params.bounds p).2.2.2.1)))))
    let z627 := (pa z543)
    let z628 := (@Asym.realNLe (log ↑(Fintype.card (Box p.s L) * (m * ν))) (p.X ^ 200) (hc0))
    let z638 := (pa z537)
    let z645 := (ppSum z625 (ppSum (ppSum (ppMul 2457599 (ppLt (pm z544) z627 z628)) (ppMul 63305584560046079999999 (ppRev (pm z541) (pa z542) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2))) (ppSum (ppMul 96596656127999 (ppRev (pm z539) (pa z540) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)) (ppSum (ppMul 39321599 (ppEq (pm z538) (ppSP 1000 z638) (@Rules.npowLit (false) (p.X) (1000) (by rfl)).2.2.1)) (ppMul 9830399 (ppEq (pm z535) (ppSP 4 (pa z536)) (@Rules.npowLit (false) (p.H) (4) (by rfl)).2.2.1))))))
    let z665 := (pa z527)
    let z682 := (ppSum (ppSum (ppSum (ppMul 483183820799 (ppRev (ppSM 200 (pm z537)) (pa z613) (@Rules.npowLit (false) (p.X) (200) (by rfl)).2.2.1)) (ppMul 9830399 (ppEq (pm z543) (pa z603) (@Rules.compareEq (false) (↑(Fintype.card (Box p.s L) * (m * ν))) (↑(Fintype.card (Box p.s L)) * ↑(m * ν)) (@Rules.nat_mul (Fintype.card (Box p.s L)) (m * ν)))))) (ppSum (ppMul 65535 (ppRev (ppSM 300 (pm z610)) (pa z611) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by rfl)).2.2.1)) (ppMul 6330558456004607999 (ppRev (ppSM 10000 (pm z608)) (pa z609) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by rfl)).2.2.1)))) (ppSum (ppSum (ppMul 9830399 (ppEq (pm z530) (pm z607) (@Rules.inv_rules (false) ((1 / p.X ^ 80) ^ 2)).1)) (ppMul 9830399 (ppRev (pm z604) z665 (@Rules.compareEq (false) (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) z556)))) (ppSum (ppMul 9830399 (ppEq (pm z606) (ppSP 2 (pa z610)) (@Rules.npowLit (false) ((p.s : ℝ)) (2) (by rfl)).2.2.1)) (ppSum (ppMul 9830399 (ppRev (ppSM 2 (pm z527)) (pa z607) (@Rules.npowLit (false) (1 / p.X ^ 80) (2) (by rfl)).2.2.1)) (ppMul 9830399 (ppEq (pm z605) (ppAP (ppSP 2 (pa z602)) (pa z601)) (@Rules.Scale.Kproduct (false) 12 2 2 3 (by rfl) (by rfl))))))))
    let z687 := (pa z612)
    let z701 := (@Rules.compareEq (false) (↑(Fintype.card (Box p.s L)) * ↑(m * ν)) (↑(Fintype.card (Box p.s L)) * (↑m * ↑ν)) (@Monomial.Proof.dist (↑(Fintype.card (Box p.s L))) (↑(m * ν)) (↑m * ↑ν) (↑(Fintype.card (Box p.s L)) * ↑(m * ν)) (↑(Fintype.card (Box p.s L)) * (↑m * ↑ν)) (@Monomial.Proof.rfl' (↑(Fintype.card (Box p.s L)) * ↑(m * ν))) (@Monomial.Proof.rfl' (↑(Fintype.card (Box p.s L)) * (↑m * ↑ν))) (@Rules.nat_mul (m) (ν))))
    let z709 := (pa z541)
    let z717 := (ppSum (ppSum (ppMul 9830399 (ppEq (pm z603) (pa z534) z701)) (ppMul 63305584560046079999999 (ppLe (pm z542) (pa z608) z98))) (ppSum (ppMul 96596656127999 (ppLe (pm z540) z638 z101)) (ppSum (ppLt (ppSM 65536 (pm z611)) (ppAP z709 (ppSP 1048576 z615)) z106) (ppMul 96596656127999 (ppLt (ppSM 65536 (pm z609)) (ppAP (pa z539) (ppSP 1048576 z615)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 z112.1))))))
    let z718 := (ppSum (ppSum (ppSum (ppMul 9830399 (ppRev (@Pack.negM _ _ _ (pa z549)) (pa z604) (@Rules.inv_rules (false) (p.X ^ 80)).1)) (ppMul 19660799 (ppEq (pm z602) z687 (@Rules.Scale.K2 (false))))) (ppSum (ppMul 38399 (ppLe (ppSM 256 (pm z601)) (ppSP 406 z687) (@Rules.Scale.enclose (false) 3 256 405 406 (by rfl) (by rfl)).2)) (ppMul 9830399 (ppEq (pm z549) (ppSP 80 z638) (@Rules.npowLit (false) (p.X) (80) (by rfl)).2.2.1)))) z717)
    let z721 := (@chainWS _ _ _ (@RealTerm.eqGe (↑0) (@RealTerm.zero) z334) (@Asym.natLt (0) (m) (hm₀)).1)
    let z743 := (ppSum (ppMul 7372799 (ppLt (ppSM 65536 (pm z529)) (ppAP z627 (ppSP 1048576 z615)) ((@Rules.log_rules (false) z485).2.1 (@RealTerm.weaken (@RealTerm.zero) z485 (@chainWS _ _ _ (@Rules.powEvenRules (p.X) (200) (@Rules.powEven 100)).1 z628))))) (ppSum (ppMul 483183820799 (ppLt (pm z613) (pa z529) (@liftLt (false) (p.X ^ 200) z485 z628 ((@Rules.npowLit (false) (p.X) (200) (by rfl)).2.1 z44)))) (ppMul 9830399 (ppEq (pm z532) (ppAP (pa z531) (pa z530)) ((@Rules.mul_rules (false) (12 * (p.s : ℝ) ^ 2) (((1 / p.X ^ 80) ^ 2)⁻¹)).2.2.2.2.2.2.2.2.2.2.1 (@chainSW _ _ _ z721 (hm)))))))
    let z756 := (ppSum (ppMul 9830399 (ppEq (pm z528) (ppAP z665 (pa z533)) ((@Rules.mul_rules (false) (1 / p.X ^ 80) ((p.q : ℝ))).2.2.2.2.2.2.2.2.2.2.1 (@chainSW _ _ _ z559 (fit.many))))) (ppMul 9830399 (ppEq (pm z531) (ppAP (pa z606) (pa z605)) ((@Rules.Scale.lift (false) (12 * (p.s : ℝ) ^ 2) ((p.s : ℝ) ^ 2) (false) 12 1 (@Rules.Scale.left (12) ((p.s : ℝ) ^ 2) (false) 12 1 (@Rules.Scale.nat 12)) (by rfl)).1 ((@Rules.npowLit (false) ((p.s : ℝ)) (2) (by rfl)).2.1 (@chainSW _ _ _ z133 (Params.bounds p).1))))))
    let z765 := (@Rules.mul_rules (false) (↑(Fintype.card (Box p.s L))) (↑m * ↑ν))
    let z771 := (ppSum (ppMul 9830399 (ppEq (pm z548) (ppAP (pa z547) (pa z546)) ((@Rules.mul_rules (false) (↑m) (↑ν)).2.2.2.2.2.2.2.2.2.2.1 ((@Rules.mul_rules (false) (↑m) (↑ν)).1 z721 z559)))) (ppSum (ppMul 9830399 (ppEq (pm z534) (ppAP (pa z550) (pa z548)) (z765.2.2.2.2.2.2.2.2.2.2.1 (z765.1 z336 ((@Rules.mul_rules (false) (↑m) (↑ν)).1 z721 z559))))) (ppMul 63305584560046079999998 (ppLt (ppSM 18446744073709551616 (pm z614)) z709 z329))))
    let z774 := (@Pack.concludeLE _ _ _ _ _ _ _ _ (pa z544) (ppSM 4 (pm z550)) 2457599 (by rfl) _ (ppSum (ppSum z645 z682) (ppSum z718 (ppSum (ppSum (ppSum (ppMul 9830399 (ppLe (pm z547) (pa z532) (@liftLe (false) (↑m) (12 * (p.s : ℝ) ^ 2 * ((1 / p.X ^ 80) ^ 2)⁻¹) (hm) z721))) (ppMul 9830399 (ppLe (pm z546) (pa z528) (@liftLe (false) (↑ν) (1 / p.X ^ 80 * (p.q : ℝ)) (fit.many) z559)))) z743) (ppSum z756 z771)))))
    let z778 := (ppSum (ppMul 425201762303999998 (ppLt (ppSM 18446744073709551616 (pm z41)) z104 z329)) (ppSum (ppMul 6553599 (ppLe (pm z27) (pa z25) z481)) (ppMul 6553599 (ppLe (pm z40) (ppAP (pa z27) (ppSP 2 z93)) (@Rules.compareLe (false) (false) (false) 0 2 (p.X ^ 200) (@Rules.L false (↑(Fintype.card (Box p.s L)))) ((@Rules.npowLit (false) (p.X) (200) (by rfl)).2.1 z44) z774)))))
    let z779 := (ppSum (ppSum (ppSum (ppMul 6553599 (ppEq (pm z28) (ppSP 2 (pa z26)) (@Rules.Scale.Kpower (false) 4 2 2 (by rfl)))) (ppMul 13107199 (ppEq (pm z26) z93 (@Rules.Scale.K2 (false))))) (ppSum (ppMul 425201762303999999 (ppLe (pm z37) (pa z32) z98)) (ppSum (ppMul 648806399 (ppLe (pm z33) z72 z101)) (ppLt (ppSM 65536 (pm z38)) (ppAP z104 (ppSP 1048576 z58)) z106)))) (ppSum (ppSum (ppMul 648806399 (ppLt (ppSM 65536 (pm z35)) (ppAP (pa z31) (ppSP 1048576 z58)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 z112.1))) (ppSum (ppMul 6553599 (ppEq (pm z24) (ppAP (pa z29) (pa z28)) (z118.1 z134))) (ppMul 6553599 (ppEq (pm z25) (ppAP (pa z24) (pa z22)) z155)))) z778))
    exact (@Pack.finish _ _ _ _ (ppSum (ppSum z70 z88) z779) (by rfl))))

variable (hP : P.Strong p.σ.a p.q)

end
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
