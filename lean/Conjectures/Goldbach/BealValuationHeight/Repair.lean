import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Packing
import Conjectures.Goldbach.BealValuationHeight.Transports
import Conjectures.Goldbach.BealValuationHeight.Letter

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
private lemma repair (ℓ : p.primes) {x y : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (hy : Tiny (p.X ^ 10) y) (hxy : reduceHom p.s ℓ x = reduceHom p.s ℓ y) :
    IdTrip P ℓ (fun b : (Box p.s L × Slot m ν) => b.1.val * x) (fun b => b.1.val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50) := by
  have hlen := boxTheorems.wordLength_le (s := p.s) (by 
    exact (Classical.byContradiction (fun hc0 => by
      let z3 := (pc (↑1000) (pc ((p.s : ℝ)) (pc (1) (@Pack.Slots.nil 40000000008))))
      let z4 := (pf z3)
      let z6 := (pt z4)
      let z7 := (pt z6)
      let z8 := (pa z7)
      let z22 := (@Pack.finish _ _ _ _ (ppSum (ppSum (ppLe (pm z4) (ppSP 1000 z8) (@RealTerm.eqLe (↑1000) (@RealTerm.scale 1000 (1)) (@Rules.Scale.linear (↑1000) (1) (false) 1000 0 (@Rules.Scale.nat (1000))))) (ppLe (ppSM 10000000000 (pm z7)) (pa z6) (@chainWW _ _ _ (@RealTerm.eqGe (10 ^ 10) (@RealTerm.scale 10000000000 (1)) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))) (p.s_lo)))) (ppSum (ppMul 9999998999 (ppLt (@Pack.zeroM (@Pack.Env.mk 40000000008 (@Pack.up 40000000008 (@Pack.up 40000000008 (@Pack.up 40000000008 1))) z3)) z8 (@Rules.one_rule))) (ppLt (pm z6) (pa z4) (@Asym.natNLe (1000) (p.s) (hc0)).1))) (by decide +kernel))
      exact z22)))
  have xp := p.X_pos
  have sx := p.s_le_k.trans p.k_le_X
  have big : 10 ≤ p.X := (le_trans (by norm_num) p.s_lo).trans sx
  have x1 := p.one_le_X
  have wl : (wordLength p.s : ℝ) ≤ p.X :=
    hlen.trans ((Real.exp_le_exp.mpr (pow_le_pow_right₀ p.one_le_s
      (by decide : 2 ≤ 300))).trans (p.k_lo.trans p.k_le_X))
  have small : Tiny (p.X ^ 20) (x⁻¹ * y) := by
    refine ((hx.inv (pow_nonneg p.X_pos.le _)).mul hy).mono ?_
    have v : (p.s : ℝ) ≤ p.X^10 := sx.trans (le_self_pow₀ x1 (by decide))
    calc
      _ ≤ p.X^10 + p.X * (p.X^10 + p.X^10) + p.X^10 := by gcongr
      _ ≤ 4 * p.X^11 := by linarith only [pow_le_pow_right₀ x1 (by decide : 10 ≤ 11)]
      _ ≤ p.X * p.X^11 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ x1 (by decide)
  have t := word (letter hL hm fit hP ℓ)
    (small.word (by rw [map_mul, map_inv, hxy, inv_mul_cancel]))
  have r := IdTrip.rematch (· * (x⁻¹ * y)) (initial_match hL hx).symm t
  simp only [Function.comp_def, mul_assoc, mul_inv_cancel_left] at r
  refine r.mono ?_ ?_
  · calc
      _ ≤ p.X * (p.q * p.X ^ 150) := mul_le_mul_of_nonneg_right wl (by positivity)
      _ = p.q * p.X^151 := by ring
      _ ≤ _ := by gcongr; decide
  · field_simp
    have hh : 7 * p.X ≤ p.X ^ 20 := calc
      _ ≤ p.X * p.X := by gcongr; linarith
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ x1 (by decide)
    linarith only [big, hh, wl]


end

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem exists_pad (p : Params) (P : PacketSys (G p.s ℤ))
    (hP : P.Strong p.σ.a p.q) {L : ℝ} (hL : p.X ^ 100 ≤ L) (hL' : L ≤ p.X ^ 101) :
    Nonempty (Pad p P L) := by
  let σ := 1 / p.X ^ 80
  obtain ⟨m, ν, hm₀, hν₀, hm, fit⟩ : ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2 ∧ Fits p.s p.σ.a σ p.q m ν := by
    apply choose_parameters 
    · exact (Classical.byContradiction (fun hc0 => by
        let z3 := (pc ((p.s : ℝ)) (pc (2) (pc (1) (@Pack.Slots.nil 40000000008))))
        let z4 := (pf z3)
        let z5 := (pt z4)
        let z7 := (pt z5)
        let z8 := (pa z7)
        let z22 := (@Pack.finish _ _ _ _ (ppSum (ppSum (ppLe (pm z5) (ppSP 2 z8) (@RealTerm.eqLe (2) (@RealTerm.scale 2 (1)) (@Rules.Scale.linear (2) (1) (false) 2 0 (@Rules.Scale.nat 2)))) (ppLe (ppSM 10000000000 (pm z7)) (pa z4) (@chainWW _ _ _ (@RealTerm.eqGe (10 ^ 10) (@RealTerm.scale 10000000000 (1)) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))) (Params.bounds p).1))) (ppSum (ppMul 9999999997 (ppLt (@Pack.zeroM (@Pack.Env.mk 40000000008 (@Pack.up 40000000008 (@Pack.up 40000000008 (@Pack.up 40000000008 1))) z3)) z8 (@Rules.one_rule))) (ppLt (pm z4) (pa z5) (@Asym.natNLe (2) (p.s) (hc0)).1))) (by decide +kernel))
        exact z22))
    · exact (Classical.byContradiction (fun hc0 => by
        let z1 := (pc (p.σ.S ^ 7) (@Pack.Slots.nil 4))
        let z2 := (pf z1)
        let z7 := (@revLt (@RealTerm.lt (@RealTerm.zero) (p.σ.S ^ 7)) (@RealTerm.zero) ((p.σ.S ^ 7)⁻¹) (@Rules.inv_rules (false) (p.σ.S ^ 7)).2.1 (@chainWW _ _ _ (@RealTerm.eqGe (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (@Rules.Scale.linear (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.σ.S ^ 7)⁻¹) (false) 1 1 (@Rules.Scale.one)))) (@Asym.realNLt (0) (1 / p.σ.S ^ 7) (hc0))))
        let z12 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z13 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z12)
        let z14 := (pf z12)
        let z16 := (pt z14)
        let z26 := (@chainSW _ _ _ (@chainSW _ _ _ (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z13) (pm z14) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z13) (pa z16) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z16)) (pa z14) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))) (Params.bounds p).1) (@RealTerm.eqGe (p.σ.S) ((p.s : ℝ)) (Params.bounds p).2.2.2.2.2.2.2.1))
        exact (@Pack.finish _ _ _ _ (ppSum (ppLe (pm z2) (@Pack.zeroP (@Pack.Env.mk 4 (@Pack.up 4 1) z1)) (@RealTerm.notLt (@RealTerm.zero) (p.σ.S ^ 7) z7)) (ppLt (@Pack.zeroM (@Pack.Env.mk 4 (@Pack.up 4 1) z1)) (pa z2) ((@Rules.npowLit (false) (p.σ.S) (7) (by decide +kernel)).2.1 z26))) (by decide +kernel))))
    · exact (Classical.byContradiction (fun hc0 => by
        let z3 := (pc (@Rules.L false (p.σ.S)) (pc (@Rules.L false (p.σ.S ^ 7)) (pc (1) (@Pack.Slots.nil 862060))))
        let z4 := (pf z3)
        let z5 := (pt z4)
        let z6 := (pt z5)
        let z10 := (pc (1) (@Pack.Slots.nil 25508))
        let z13 := (pf (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false (p.σ.S)) z10)))
        let z14 := (pt z13)
        let z15 := (pt z14)
        let z22 := (pf (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.L false ((p.s : ℝ))) z10)))
        let z23 := (pt z22)
        let z24 := (pt z23)
        let z31 := (pf (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.Scale.K false 10000000000 1) z10)))
        let z32 := (pt z31)
        let z33 := (pt z32)
        let z43 := (pf (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (1) (@Pack.Slots.nil 17874000))))))
        let z44 := (pt z43)
        let z45 := (pt z44)
        let z46 := (pt z45)
        let z49 := (pm z46)
        let z55 := (pf (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 1076)))))
        let z56 := (pt z55)
        let z57 := (pt z56)
        let z73 := (pf (pc (@Rules.Scale.K false 5 1) (pc (@Rules.Scale.K false 9765625 1) (pc (1) (@Pack.Slots.nil 1382920)))))
        let z74 := (pt z73)
        let z75 := (pt z74)
        let z84 := (pf (pc (@Rules.Scale.K false 5 1) (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 503944)))))
        let z85 := (pt z84)
        let z86 := (pt z85)
        let z98 := (ppLt (ppSM 20493 (pm z75)) (ppSP 12800 (pa z73)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 20493 (pa z86)) (ppSM 12800 (pm z84)) 1 (by decide +kernel) (ppSum (ppMul 593 (ppLt (ppSM 69 (pm z86)) (ppSP 100 (pa z85)) (@Rules.log_two_false).1)) (ppMul 99 (ppLe (ppSM 594 (pm z85)) (ppSP 256 (pa z84)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1)))))
        let z111 := (ppSum (ppMul 12799 (ppLt (ppSM 69 z49) (ppSP 100 (pa z44)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 69 (pa z57)) (ppSM 100 (pm z55)) 0 (by decide +kernel) (ppSum (ppLt (ppSM 69 (pm z57)) (ppSP 100 (pa z56)) (@Rules.log_two_false).1) (ppMul 99 (ppRev (pm z56) (pa z55) (@Rules.Scale.K2 (false)))))))) (ppSum (ppMul 99 (ppLt (ppSM 20493 z49) (ppSP 1280 (pa z43)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 20493 (pa z75)) (ppSM 1280 (pm z74)) 9 (by decide +kernel) (ppSum (ppMul 9 z98) (ppMul 12799 (ppRev (ppSM 10 (pm z73)) (pa z74) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))))))) (ppMul 127999 (ppRev (ppAM (ppSM 10 (pm z44)) (pm z43)) (pa z45) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))))
        let z118 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z33)) (ppSM 256 (pm z31)) 0 (by decide +kernel) (ppSum (ppLt (ppSM 5865 (pm z33)) (ppSP 256 (pa z32)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z46)) (ppSM 256 (pm z45)) 499 (by decide +kernel) z111)) (ppMul 255 (ppRev (pm z32) (pa z31) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z124 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z125 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z124)
        let z126 := (pf z124)
        let z128 := (pt z126)
        let z137 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z125) (pm z126) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z125) (pa z128) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z128)) (pa z126) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z145 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z15)) (ppSM 256 (pm z14)) 0 (by decide +kernel) (ppSum (ppLt (ppSM 5865 (pm z15)) (ppSP 256 (pa z13)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5865 (pa z24)) (ppSM 256 (pm z23)) 0 (by decide +kernel) (ppSum (ppLt (ppSM 5865 (pm z24)) (ppSP 256 (pa z22)) z118) (ppMul 255 (ppLe (pm z22) (pa z23) z137))))) (ppMul 255 (ppRev (pm z13) (pa z14) (@Rules.compareEq (false) (p.σ.S) ((p.s : ℝ)) (Params.bounds p).2.2.2.2.2.2.2.1)))))
        let z148 := (pa z6)
        let z149 := (@Pack.Slots.nil 68)
        let z150 := (pc (1) z149)
        let z153 := (pf (pc (@Rules.L false (p.σ.S ^ 7)) (pc (@Rules.L false ((p.σ.S ^ 7)⁻¹)) z150)))
        let z155 := (pt z153)
        let z156 := (pt z155)
        let z163 := (pf (pc (@Rules.L false (1 * (p.σ.S ^ 7)⁻¹)) (pc (1) (pc (@Rules.L false ((p.σ.S ^ 7)⁻¹)) z149))))
        let z164 := (pt z163)
        let z166 := (pt z164)
        let z170 := (pc (@Rules.L false (1 * 4⁻¹)) z150)
        let z172 := (pf (pc (@Rules.L false (1 * (p.σ.S ^ 7)⁻¹)) z170))
        let z173 := (pt z172)
        let z174 := (pt z173)
        let z180 := (pf (pc (@Rules.Scale.K false 1 4) z170))
        let z181 := (pt z180)
        let z182 := (pt z181)
        let z189 := (pf (pc (@Rules.Scale.K false 4 1) (pc (@Rules.Scale.K false 1 4) z150)))
        let z190 := (pt z189)
        let z191 := (pt z190)
        let z200 := (pf (pc (@Rules.Scale.K false 4 1) (pc (@Rules.Scale.K false 2 1) (pc (1) (@Pack.Slots.nil 176)))))
        let z202 := (pt z200)
        let z203 := (pt z202)
        let z211 := (pf (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 108)))))
        let z213 := (pt z211)
        let z214 := (pt z213)
        let z221 := (pf (pc (@Rules.L false (2)) (pc (1) (@Pack.Slots.nil 680))))
        let z223 := (pt z221)
        let z233 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 10 (pa z211)) (ppSM 7 (pm z214)) 0 (by decide +kernel) (ppSum (ppLt (ppSM 10 (pm z213)) (ppSP 7 (pa z214)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 10 (pa z221)) (ppSM 7 (pm z223)) 9 (by decide +kernel) (ppLt (ppSM 100 (pm z221)) (ppSP 70 (pa z223)) (@Rules.log_two_false).2))) (ppMul 9 (ppEq (pm z211) (pa z213) (@Rules.Scale.K2 (false))))))
        let z244 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSM 7 (pm z191)) (ppSM 5 (pm z190)) 0 (by decide +kernel) (ppSum (ppLt (ppSM 5 (pm z189)) (ppSP 7 (pa z191)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5 (pa z200)) (ppSM 7 (pm z203)) 1 (by decide +kernel) (ppSum (ppMul 1 (ppLt (ppSM 10 (pm z202)) (ppSP 7 (pa z203)) z233)) (ppMul 9 (ppEq (pm z200) (ppSP 2 (pa z202)) (@Rules.Scale.Kpower (false) 4 2 2 (by decide +kernel))))))) (ppMul 4 (ppRev (@Pack.negM _ _ _ (pa z189)) (pa z190) (@Rules.Scale.Kinv (false) 4)))))
        let z248 := (@Rules.Scale.mul (1) (4⁻¹) (false) 1 1 (false) 1 4 (@Rules.Scale.one) (@Rules.Scale.inv (4) (false) 4 1 (@Rules.Scale.nat 4)))
        let z257 := (pc (1 * 4⁻¹) (pc (1) (@Pack.Slots.nil 20)))
        let z259 := (pf z257)
        let z262 := (pt z259)
        let z269 := (@liftLt (false) (1 * 4⁻¹) (1 * (p.σ.S ^ 7)⁻¹) (@Asym.realNLe (1 / p.σ.S ^ 7) (1 / 4) (hc0)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 20 (@Pack.up 20 (@Pack.up 20 1)) z257)) (pm z259) 3 (by decide +kernel) (ppSum (ppLt (@Pack.zeroM (@Pack.Env.mk 20 (@Pack.up 20 (@Pack.up 20 1)) z257)) (pa z262) (@Rules.one_rule)) (ppRev (pm z262) (ppSP 4 (pa z259)) (@Rules.Scale.linear (1 * 4⁻¹) (1) (false) 1 3 z248)))))
        let z271 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSM 7 (pm z174)) (ppSM 5 (pm z172)) 0 (by decide +kernel) (ppSum (ppLt (@Pack.negM _ _ _ (ppSP 7 (pa z174))) (ppSP 5 (pa z173)) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSM 7 (pm z182)) (ppSM 5 (pm z181)) 0 (by decide +kernel) (ppSum (ppLt (@Pack.negM _ _ _ (ppSP 7 (pa z182))) (ppSP 5 (pa z180)) z244) (ppMul 4 (ppRev (pm z180) (pa z181) (@Rules.Scale.liftUnit (false) (1 * 4⁻¹) (false) 1 4 z248)))))) (ppMul 4 (ppLt (pm z173) (pa z172) z269))))
        let z279 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSM 7 (pm z164)) (ppSM 5 (pm z166)) 0 (by decide +kernel) (ppSum (ppLt (@Pack.negM _ _ _ (ppSP 7 (pa z164))) (ppSP 5 (pa z163)) z271) (ppMul 4 (ppEq (pm z163) (pa z166) (@Rules.compareEq (false) (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (@Rules.Scale.linear (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.σ.S ^ 7)⁻¹) (false) 1 1 (@Rules.Scale.one))))))))
        let z293 := (@Pack.finish _ _ _ _ (ppSum (ppSum (ppMul 34 (ppLt (ppSM 5865 (pm z6)) (ppSP 256 (pa z4)) z145)) (ppMul 255 (ppLt (ppSM 5 (pm z5)) (ppSP 7 z148) (@Pack.concludeLT _ _ _ _ _ _ _ _ (ppSP 5 (pa z153)) (ppSM 7 (pm z156)) 0 (by decide +kernel) (ppSum (ppLt (@Pack.negM _ _ _ (ppSP 7 (pa z156))) (ppSP 5 (pa z155)) z279) (ppMul 4 (ppEq (pm z155) (pm z153) (@Rules.inv_rules (false) (p.σ.S ^ 7)).1))))))) (ppSum (ppMul 203482 (ppLt (@Pack.zeroM (@Pack.Env.mk 862060 (@Pack.up 862060 (@Pack.up 862060 (@Pack.up 862060 1))) z3)) z148 (@Rules.one_rule))) (ppMul 1279 (ppRev (ppSM 7 (pm z4)) (pa z5) (@Rules.npowLit (false) (p.σ.S) (7) (by decide +kernel)).2.2.1)))) (by decide +kernel))
        exact z293))
    · exact (Classical.byContradiction (fun hc0 => by
        let z1 := (pc (p.X) (@Pack.Slots.nil 4))
        let z2 := (pf z1)
        let z10 := (@revLt (@RealTerm.lt (@RealTerm.zero) (p.X ^ 80)) (@RealTerm.zero) ((p.X ^ 80)⁻¹) (@Rules.inv_rules (false) (p.X ^ 80)).2.1 (@chainWW _ _ _ (@RealTerm.eqGe (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))) (@Asym.realNLt (0) (1 / p.X ^ 80) (hc0))))
        let z13 := (@Pack.finish _ _ _ _ (ppSum (ppLt (@Pack.zeroM (@Pack.Env.mk 4 (@Pack.up 4 1) z1)) (pa z2) (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)) (ppLe (pm z2) (@Pack.zeroP (@Pack.Env.mk 4 (@Pack.up 4 1) z1)) (@RealTerm.notLt (@RealTerm.zero) (p.X) (@revLt (@RealTerm.lt (@RealTerm.zero) (p.X)) (@RealTerm.zero) (p.X ^ 80) (@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.1 (@RealTerm.notLt (@RealTerm.zero) (p.X ^ 80) z10))))) (by decide +kernel))
        exact z13))
    · exact (Classical.byContradiction (fun hc0 => by
        let z10 := (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (1 * (p.X ^ 80)⁻¹)) (pc (@Rules.L false (10 ^ 10)) (pc (@Rules.L false ((2 * (p.s : ℝ) ^ 3)⁻¹ * (p.σ.S ^ 7)⁻¹)) (pc (@Rules.L false (2)) (pc (@Rules.L false (p.σ.S)) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false ((p.s : ℝ) ^ 3)) (pc (1) (@Pack.Slots.nil 1057069793762412062005468)))))))))))
        let z20 := (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false ((2 * (p.s : ℝ) ^ 3)⁻¹)) (pc (@Rules.L false (1 / p.σ.S ^ 7 * (2 * (p.s : ℝ) ^ 3)⁻¹)) (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.Scale.K false 5 1) z10))))))))))
        let z27 := (pc (@Rules.L false (p.σ.S ^ 7)) (pc (@Rules.L false (p.X ^ 80)) (pc (@Rules.L false ((p.X ^ 80)⁻¹)) (pc (@Rules.L false ((p.σ.S ^ 7)⁻¹)) (pc (@Rules.L false (2 * (p.s : ℝ) ^ 3)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) z20)))))))
        let z28 := (pf z27)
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
        let z40 := (pt z38)
        let z41 := (pt z40)
        let z42 := (pt z41)
        let z43 := (pt z42)
        let z44 := (pt z43)
        let z45 := (pt z44)
        let z46 := (pt z45)
        let z47 := (pt z46)
        let z48 := (pt z47)
        let z54 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z55 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z54)
        let z56 := (pf z54)
        let z58 := (pt z56)
        let z66 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z55) (pm z56) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z55) (pa z58) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z58)) (pa z56) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))))
        let z69 := ((@Rules.inv_rules (false) (p.σ.S ^ 7)).2.1 ((@Rules.npowLit (false) (p.σ.S) (7) (by decide +kernel)).2.1 (@chainSW _ _ _ (@chainSW _ _ _ z66 (Params.bounds p).1) (@RealTerm.eqGe (p.σ.S) ((p.s : ℝ)) (Params.bounds p).2.2.2.2.2.2.2.1))))
        let z71 := (@Rules.Scale.linear (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.σ.S ^ 7)⁻¹) (false) 1 1 (@Rules.Scale.one)))
        let z75 := (pc (2 * (p.s : ℝ) ^ 3) (pc ((p.s : ℝ) ^ 3) (@Pack.Slots.nil 12)))
        let z77 := (pf z75)
        let z80 := (pt z77)
        let z82 := ((@Rules.npowLit (false) ((p.s : ℝ)) (3) (by decide +kernel)).2.1 (@chainSW _ _ _ z66 (Params.bounds p).1))
        let z85 := (@Rules.Scale.left (2) ((p.s : ℝ) ^ 3) (false) 2 1 (@Rules.Scale.nat 2))
        let z89 := (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 1)) z75)) (pm z77) 0 (by decide +kernel) (ppSum (ppMul 1 (ppLt (@Pack.zeroM (@Pack.Env.mk 12 (@Pack.up 12 (@Pack.up 12 1)) z75)) (pa z80) z82)) (ppRev (ppSM 2 (pm z80)) (pa z77) (@Rules.Scale.linear (2 * (p.s : ℝ) ^ 3) ((p.s : ℝ) ^ 3) (false) 2 0 z85))))
        let z92 := (ppMul 3199 (ppLt (pm z38) (pa z48) (@liftLt (false) (1 / p.σ.S ^ 7 * (2 * (p.s : ℝ) ^ 3)⁻¹) (1 * (p.X ^ 80)⁻¹) (@Asym.realNLe (1 / p.X ^ 80) (1 / p.σ.S ^ 7 / (2 * (p.s : ℝ) ^ 3)) (hc0)) ((@Rules.mul_rules (false) (1 / p.σ.S ^ 7) ((2 * (p.s : ℝ) ^ 3)⁻¹)).1 (@chainSW _ _ _ z69 (@RealTerm.eqGe (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) z71)) ((@Rules.inv_rules (false) (2 * (p.s : ℝ) ^ 3)).2.1 z89)))))
        let z97 := (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 1))))))))))
        let z102 := (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 z97))))))))))
        let z107 := (pt z48)
        let z108 := (pt z107)
        let z109 := (pt z108)
        let z110 := (pt z109)
        let z111 := (pt z110)
        let z112 := (pt z111)
        let z113 := (pt z112)
        let z114 := (pa z113)
        let z119 := (ppSum (ppMul 75394027712407403808666 (ppLt (@Pack.zeroM (@Pack.Env.mk 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 (@Pack.up 1057069793762412062005468 z102))))))) z27)) z114 (@Rules.one_rule))) (ppMul 1095216660479999989342 (ppLt (ppSM 69 (pm z113)) (ppSP 100 (pa z109)) (@Rules.log_two_false).1)))
        let z121 := (pa z35)
        let z138 := (ppSum (ppSum z92 z119) (ppSum (ppSum (ppMul 22399 (ppEq (pm z110) z121 (@Rules.compareEq (false) (p.σ.S) ((p.s : ℝ)) (Params.bounds p).2.2.2.2.2.2.2.1))) (ppMul 167772159999999 (ppRev (pm z43) (pa z44) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2))) (ppSum (ppMul 255999 (ppRev (pm z41) (pa z42) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)) (ppMul 3199 (ppEq (pm z48) (pa z30) (@Rules.compareEq (false) (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))))))))
        let z149 := (ppSum (ppMul 10995116277759999999 (ppRev (ppSM 300 (pm z35)) (pa z36) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1)) (ppSum (ppMul 16777215999 (ppRev (ppSM 10000 (pm z33)) (pa z34) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1)) (ppMul 3199 (ppRev (@Pack.negM _ _ _ (pa z32)) (pa z37) (@Rules.inv_rules (false) (2 * (p.s : ℝ) ^ 3)).1))))
        let z164 := (ppSum z149 (ppSum (ppSum (ppMul 3199 (ppEq (pm z30) (pm z29) (@Rules.inv_rules (false) (p.X ^ 80)).1)) (ppMul 3199 (ppRev (@Pack.negM _ _ _ (pa z28)) (pa z31) (@Rules.inv_rules (false) (p.σ.S ^ 7)).1))) (ppSum (ppMul 3199 (ppRev (ppSM 80 (pm z40)) (pa z29) (@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.2.1)) (ppMul 3199 (ppEq (pm z28) (ppSP 7 (pa z110)) (@Rules.npowLit (false) (p.σ.S) (7) (by decide +kernel)).2.2.1)))))
        let z167 := (pm z109)
        let z168 := (pa z111)
        let z173 := (@Monomial.Proof.merge ((2 * (p.s : ℝ) ^ 3)⁻¹) (1 * (p.σ.S ^ 7)⁻¹) ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1) (1 * (p.σ.S ^ 7)⁻¹ * 1) (1 * (p.σ.S ^ 7)⁻¹ * ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1)) (@Monomial.Proof.single ((2 * (p.s : ℝ) ^ 3)⁻¹)) (@Monomial.Proof.single (1 * (p.σ.S ^ 7)⁻¹)) (@Monomial.Proof.takeR (1 * (p.σ.S ^ 7)⁻¹) ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1) (1) ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1) (@Monomial.Proof.right ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1))))
        let z175 := (@Monomial.Proof.merge (1 * (p.σ.S ^ 7)⁻¹) ((2 * (p.s : ℝ) ^ 3)⁻¹) (1 * (p.σ.S ^ 7)⁻¹ * 1) ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1) (1 * (p.σ.S ^ 7)⁻¹ * ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1)) (@Monomial.Proof.single (1 * (p.σ.S ^ 7)⁻¹)) (@Monomial.Proof.single ((2 * (p.s : ℝ) ^ 3)⁻¹)) (@Monomial.Proof.takeL (1 * (p.σ.S ^ 7)⁻¹) (1) ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1) ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1) (@Monomial.Proof.left ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1))))
        let z178 := (@Monomial.Proof.dist ((2 * (p.s : ℝ) ^ 3)⁻¹) (1 * (p.σ.S ^ 7)⁻¹) ((p.σ.S ^ 7)⁻¹) (1 / p.σ.S ^ 7 * (2 * (p.s : ℝ) ^ 3)⁻¹) ((2 * (p.s : ℝ) ^ 3)⁻¹ * (p.σ.S ^ 7)⁻¹) (@Monomial.Proof.join ((2 * (p.s : ℝ) ^ 3)⁻¹ * (1 * (p.σ.S ^ 7)⁻¹)) (1 / p.σ.S ^ 7 * (2 * (p.s : ℝ) ^ 3)⁻¹) (1 * (p.σ.S ^ 7)⁻¹ * ((2 * (p.s : ℝ) ^ 3)⁻¹ * 1)) z173 z175) (@Monomial.Proof.rfl' ((2 * (p.s : ℝ) ^ 3)⁻¹ * (p.σ.S ^ 7)⁻¹)) z71)
        let z199 := (ppSum (ppSum (ppMul 3298534883327999967999 (ppRev (pm z47) (pa z107) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppMul 3298534883327999967999 (ppRev (ppAM (ppSM 10 (pm z111)) (pm z46)) (pa z47) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))) (ppSum (ppMul 3298534883327999967999 (ppRev (ppSM 10 (pm z45)) (pa z46) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))) (ppMul 128849018879999998749 (ppLe (ppSM 594 z167) (ppSP 256 (pa z45)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1))))
        let z212 := (ppSum (ppMul 3298534883327999967999 (ppLe (pm z107) z121 (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 z66))) (ppSum (ppMul 167772159999999 (ppLe (pm z44) (pa z33) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppMul 255999 (ppLe (pm z42) (pa z40) (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1)))))
        let z223 := (ppSum (ppMul 167772159999999 (ppLt (ppSM 65536 (pm z36)) (ppAP (pa z43) (ppSP 1048576 z114)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppMul 255999 (ppLt (ppSM 65536 (pm z34)) (ppAP (pa z41) (ppSP 1048576 z114)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))))
        let z231 := (@Rules.mul_rules (false) ((2 * (p.s : ℝ) ^ 3)⁻¹) ((p.σ.S ^ 7)⁻¹))
        let z236 := (ppSum (ppSum z138 z164) (ppSum (ppSum (ppSum (ppMul 3199 (ppEq (pm z112) (ppSP 3 z121) (@Rules.npowLit (false) ((p.s : ℝ)) (3) (by decide +kernel)).2.2.1)) (ppSum (ppMul 32985348833279999676799 (ppRev z167 z168 (@Rules.Scale.K2 (false)))) (ppMul 3199 (ppRev (pm z108) (pa z38) (@Rules.compareEq (false) (1 / p.σ.S ^ 7 * (2 * (p.s : ℝ) ^ 3)⁻¹) ((2 * (p.s : ℝ) ^ 3)⁻¹ * (p.σ.S ^ 7)⁻¹) z178))))) z199) (ppSum z212 (ppSum z223 (ppSum (ppMul 3199 (ppEq (pm z32) (ppAP (pa z112) z168) ((@Rules.Scale.lift (false) (2 * (p.s : ℝ) ^ 3) ((p.s : ℝ) ^ 3) (false) 2 1 z85 (by decide +kernel)).1 z82))) (ppMul 3199 (ppRev (ppAM (pm z37) (pm z31)) (pa z108) (z231.2.2.2.2.2.2.2.2.2.2.1 (z231.1 ((@Rules.inv_rules (false) (2 * (p.s : ℝ) ^ 3)).2.1 z89) z69)))))))))
        exact (@Pack.finish _ _ _ _ z236 (by decide +kernel))))
    · exact (Classical.byContradiction (fun hc0 => by
        let z10 := (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.Scale.K false 5 1) (pc (@Rules.Scale.K false 9765625 1) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false (2)) (pc (@Rules.L false (10 ^ 10)) (pc (1) (@Pack.Slots.nil 3086643797786243249905316)))))))))))
        let z21 := (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.L false ((p.s : ℝ) ^ 3)) (pc (@Rules.L false (1 * (p.X ^ 80)⁻¹)) (pc (@Rules.L false (1 / p.X ^ 80 * (p.q : ℝ))) (pc (@Rules.L false ((p.q : ℝ))) (pc (@Rules.L false (p.H)) (pc (@Rules.L false (p.H ^ 3)) (pc (@Rules.L false (p.X)) (pc (@Rules.L false (p.X ^ 1000)) (pc ((p.k : ℝ) ^ 10000) z10)))))))))))
        let z25 := (pc (@Rules.L false (p.X ^ 80)) (pc (@Rules.L false ((p.X ^ 80)⁻¹)) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) z21))))
        let z26 := (pf z25)
        let z27 := (pt z26)
        let z28 := (pt z27)
        let z29 := (pt z28)
        let z30 := (pt z29)
        let z31 := (pt z30)
        let z32 := (pt z31)
        let z33 := (pt z32)
        let z34 := (pt z33)
        let z37 := (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1)
        let z40 := (@Rules.Scale.linear (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 80)⁻¹) (false) 1 1 (@Rules.Scale.one)))
        let z44 := ((@Rules.npowLit (false) (p.H) (3) (by decide +kernel)).2.1 (@chainSW _ _ _ ((@Rules.npowLit (false) (p.X) (1000) (by decide +kernel)).2.1 z37) (@RealTerm.eqGe (p.H) (p.X ^ 1000) (Params.bounds p).2.2.2.1)))
        let z45 := ((@Rules.mul_rules (false) (1 / p.X ^ 80) ((p.q : ℝ))).1 (@chainSW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 80)).2.1 ((@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.1 z37)) (@RealTerm.eqGe (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) z40)) (@chainSW _ _ _ z44 (Params.bounds p).2.2.2.2.1))
        let z52 := (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 1))))))))))
        let z57 := (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 z52))))))))))
        let z61 := (pt z34)
        let z62 := (pt z61)
        let z63 := (pt z62)
        let z64 := (pt z63)
        let z65 := (pt z64)
        let z66 := (pt z65)
        let z67 := (pt z66)
        let z68 := (pt z67)
        let z69 := (pt z68)
        let z70 := (pt z69)
        let z71 := (pt z70)
        let z72 := (pt z71)
        let z73 := (pt z72)
        let z74 := (pt z73)
        let z75 := (pt z74)
        let z76 := (pt z75)
        let z77 := (pa z76)
        let z82 := (ppSum (ppMul 220150560920229621250884 (ppLt (@Pack.zeroM (@Pack.Env.mk 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 (@Pack.up 3086643797786243249905316 z57))))) z25)) z77 (@Rules.one_rule))) (ppMul 3198032648601599999744 (ppLt (ppSM 69 (pm z76)) (ppSP 100 (pa z74)) (@Rules.log_two_false).1)))
        let z94 := (ppSum (ppSum (ppMul 255 (ppLt (pm z34) (pa z32) (@liftLt (false) (1 / p.X ^ 80 * (p.q : ℝ)) ((p.s : ℝ) ^ 3) (@Asym.realNLe ((p.s : ℝ) ^ 3) (1 / p.X ^ 80 * (p.q : ℝ)) (hc0)) z45))) z82) (ppSum (ppMul 767 (ppRev (pm z65) (pa z62) (@Rules.compareEq (false) (p.H) (p.X ^ 1000) (Params.bounds p).2.2.2.1))) (ppSum (ppMul 489894707199999 (ppRev (pm z68) (pa z69) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 747519 (ppRev (pm z66) (pa z67) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2)))))
        let z102 := (pa z31)
        let z119 := (ppSum (ppSum (ppMul 32105739531059199999 (ppRev (ppSM 300 (pm z31)) (pa z30) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1)) (ppMul 48989470719 (ppRev (ppSM 10000 (pm z28)) (pa z29) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1))) (ppSum (ppMul 255 (ppRev (pm z27) (pa z33) (@Rules.compareEq (false) (1 * (p.X ^ 80)⁻¹) ((p.X ^ 80)⁻¹) z40))) (ppMul 255 (ppRev (@Pack.negM _ _ _ (pa z26)) (pa z27) (@Rules.inv_rules (false) (p.X ^ 80)).1))))
        let z122 := (pa z64)
        let z134 := (ppSum (ppMul 255 (ppEq (pm z26) (ppSP 80 z122) (@Rules.npowLit (false) (p.X) (80) (by decide +kernel)).2.2.1)) (ppSum (ppMul 9631721859317759999231 (ppRev (pm z73) (pa z75) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))))) (ppMul 9631721859317759999231 (ppRev (ppAM (ppSM 10 (pm z72)) (pm z71)) (pa z73) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel))))))
        let z135 := (pm z74)
        let z145 := (ppSum (ppMul 96317218593177599992319 (ppRev z135 (pa z72) (@Rules.Scale.K2 (false)))) (ppSum (ppMul 9631721859317759999231 (ppRev (ppSM 10 (pm z70)) (pa z71) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))) (ppMul 376239135129599999969 (ppLe (ppSM 594 z135) (ppSP 256 (pa z70)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1))))
        let z149 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z150 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z149)
        let z151 := (pf z149)
        let z153 := (pt z151)
        let z162 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z150) (pm z151) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z150) (pa z153) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z153)) (pa z151) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z171 := (ppSum (ppMul 9631721859317759999231 (ppLe (pm z75) z102 z162)) (ppSum (ppMul 489894707199999 (ppLe (pm z69) (pa z28) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1))) (ppMul 747519 (ppLe (pm z67) z122 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1)))))
        let z182 := (ppSum (ppMul 489894707199999 (ppLt (ppSM 65536 (pm z30)) (ppAP (pa z68) (ppSP 1048576 z77)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppMul 747519 (ppLt (ppSM 65536 (pm z29)) (ppAP (pa z66) (ppSP 1048576 z77)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))))
        let z194 := (ppSum (ppSum z94 (ppSum (ppSum (ppMul 767 (ppRev (ppSM 1000 (pm z64)) (pa z65) (@Rules.npowLit (false) (p.X) (1000) (by decide +kernel)).2.2.1)) (ppSum (ppMul 255 (ppRev (ppSM 3 (pm z62)) (pa z63) (@Rules.npowLit (false) (p.H) (3) (by decide +kernel)).2.2.1)) (ppMul 255 (ppEq (pm z32) (ppSP 3 z102) (@Rules.npowLit (false) ((p.s : ℝ)) (3) (by decide +kernel)).2.2.1)))) z119)) (ppSum (ppSum z134 z145) (ppSum z171 (ppSum z182 (ppSum (ppMul 255 (ppLe (pm z63) (pa z61) (@liftLe (false) (p.H ^ 3) ((p.q : ℝ)) (Params.bounds p).2.2.2.2.1 z44))) (ppMul 255 (ppRev (ppAM (pm z33) (pm z61)) (pa z34) ((@Rules.mul_rules (false) (1 / p.X ^ 80) ((p.q : ℝ))).2.2.2.2.2.2.2.2.2.2.1 z45))))))))
        exact (@Pack.finish _ _ _ _ z194 (by decide +kernel))))
  have : NeZero m := ⟨hm₀.ne'⟩
  have : NeZero ν := ⟨hν₀.ne'⟩
  exact ⟨{
    I := Box p.s L × Slot m ν
    box := Prod.fst
    even := EvenFibers.fst
    log_card := card hL hm fit hL' hm₀ hν₀
    match_small hx := match_mono (initial_match hL hx) (by 
      exact (Classical.byContradiction (fun hc0 => by
        let z10 := (pc (@Rules.L false ((p.k : ℝ) ^ 10000)) (pc (@Rules.Scale.K false 2 1) (pc (@Rules.L false ((p.s : ℝ))) (pc (@Rules.Scale.K false 10000000000 1) (pc (@Rules.L false ((p.s : ℝ) ^ 300)) (pc (@Rules.L false (1 * (p.X ^ 70)⁻¹)) (pc (@Rules.L false (1 * (p.X ^ 50)⁻¹)) (pc (@Rules.L false (2)) (pc (@Rules.L false (10 ^ 10)) (pc (1) (@Pack.Slots.nil 82583577637688443344)))))))))))
        let z20 := (pc (@Rules.L false (Real.exp ((p.k : ℝ) ^ 10000))) (pc ((p.s : ℝ) ^ 300) (pc (@Rules.L false (Real.exp ((p.s : ℝ) ^ 300))) (pc (@Rules.L false (p.X ^ 70)) (pc (@Rules.L false ((p.X ^ 70)⁻¹)) (pc (@Rules.L false (p.X ^ 50)) (pc (@Rules.L false ((p.X ^ 50)⁻¹)) (pc (@Rules.Scale.K false 5 1) (pc (@Rules.L false ((p.k : ℝ))) (pc (@Rules.Scale.K false 9765625 1) z10))))))))))
        let z22 := (pc (@Rules.L false (p.X)) (pc ((p.k : ℝ) ^ 10000) z20))
        let z23 := (pf z22)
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
        let z47 := (@Rules.Scale.linear (1 * (p.X ^ 50)⁻¹) ((p.X ^ 50)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 50)⁻¹) (false) 1 1 (@Rules.Scale.one)))
        let z55 := (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 1))))))))))))
        let z61 := (@Pack.zeroM (@Pack.Env.mk 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 (@Pack.up 82583577637688443344 z55)))))))))) z22))
        let z62 := (pt z41)
        let z63 := (pt z62)
        let z64 := (pt z63)
        let z65 := (pa z64)
        let z67 := (ppSum (ppLt (pm z41) (pa z40) (@liftLt (false) (1 * (p.X ^ 50)⁻¹) (1 * (p.X ^ 70)⁻¹) (@Asym.realNLe (1 / p.X ^ 70) (1 / p.X ^ 50) (hc0)) (@chainSW _ _ _ ((@Rules.inv_rules (false) (p.X ^ 50)).2.1 ((@Rules.npowLit (false) (p.X) (50) (by decide +kernel)).2.1 (@chainSW _ _ _ (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1 (Params.bounds p).2.2.1))) (@RealTerm.eqGe (1 * (p.X ^ 50)⁻¹) ((p.X ^ 50)⁻¹) z47)))) (ppMul 5890158415031828479 (ppLt z61 z65 (@Rules.one_rule))))
        let z91 := (ppSum (ppRev (pm z31) (pa z41) (@Rules.compareEq (false) (1 * (p.X ^ 50)⁻¹) ((p.X ^ 50)⁻¹) z47)) (ppSum (ppEq (pm z40) (pa z29) (@Rules.compareEq (false) (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) (@Rules.Scale.linear (1 * (p.X ^ 70)⁻¹) ((p.X ^ 70)⁻¹) (false) 1 0 (@Rules.Scale.left (1) ((p.X ^ 70)⁻¹) (false) 1 1 (@Rules.Scale.one))))) (ppMul 858993459199999 (ppRev (ppSM 300 (pm z37)) (pa z39) (@Rules.npowLit (false) ((p.s : ℝ)) (300) (by decide +kernel)).2.2.1))))
        let z102 := (ppSum (ppSum z67 (ppSum (ppMul 85563801599999999 (ppLt (ppSM 69 (pm z64)) (ppSP 100 (pa z62)) (@Rules.log_two_false).1)) (ppSum (ppMul 13107199999 (ppRev (pm z26) (pa z27) (@Rules.exp_false ((p.s : ℝ) ^ 300)).2)) (ppMul 19 (ppRev (pm z24) (pa z25) (@Rules.exp_false ((p.k : ℝ) ^ 10000)).2))))) (ppSum z91 (ppSum (ppMul 1310719 (ppRev (ppSM 10000 (pm z33)) (pa z35) (@Rules.npowLit (false) ((p.k : ℝ)) (10000) (by decide +kernel)).2.2.1)) (ppSum (ppRev (@Pack.negM _ _ _ (pa z30)) (pa z31) (@Rules.inv_rules (false) (p.X ^ 50)).1) (ppEq (pm z29) (pm z28) (@Rules.inv_rules (false) (p.X ^ 70)).1)))))
        let z104 := (pa z23)
        let z113 := (ppSum (ppEq (pm z30) (ppSP 50 z104) (@Rules.npowLit (false) (p.X) (50) (by decide +kernel)).2.2.1) (ppSum (ppRev (ppSM 70 (pm z23)) (pa z28) (@Rules.npowLit (false) (p.X) (70) (by decide +kernel)).2.2.1) (ppMul 257698037759999999 (ppRev (pm z38) (pa z63) (@Rules.Scale.liftUnit (false) (10 ^ 10) (false) 10000000000 1 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z120 := (pm z62)
        let z127 := (ppSum z113 (ppSum (ppMul 257698037759999999 (ppRev (ppAM (ppSM 10 (pm z36)) (pm z34)) (pa z38) (@Rules.Scale.Kproduct (false) 10000000000 10 2 9765625 (by decide +kernel) (by decide +kernel)))) (ppSum (ppMul 2576980377599999999 (ppRev z120 (pa z36) (@Rules.Scale.K2 (false)))) (ppMul 257698037759999999 (ppRev (ppSM 10 (pm z32)) (pa z34) (@Rules.Scale.Kpower (false) 9765625 10 5 (by decide +kernel)))))))
        let z135 := (pc (10 ^ 10) (pc (1) (@Pack.Slots.nil 40000000004)))
        let z136 := (@Pack.Env.mk 40000000004 (@Pack.up 40000000004 (@Pack.up 40000000004 1)) z135)
        let z137 := (pf z135)
        let z139 := (pt z137)
        let z148 := (@liftLe (false) (10 ^ 10) ((p.s : ℝ)) (Params.bounds p).1 (@Pack.concludeLT _ _ _ _ _ _ _ _ (@Pack.zeroP z136) (pm z137) 0 (by decide +kernel) (ppSum (ppMul 9999999999 (ppLt (@Pack.zeroM z136) (pa z139) (@Rules.one_rule))) (ppRev (ppSM 10000000000 (pm z139)) (pa z137) (@Rules.Scale.linear (10 ^ 10) (1) (false) 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)))))))
        let z154 := (ppSum (ppMul 10066329599999999 (ppLe (ppSM 594 z120) (ppSP 256 (pa z32)) (@Rules.Scale.enclose (false) 5 256 594 595 (by decide +kernel) (by decide +kernel)).1)) (ppSum (ppMul 257698037759999999 (ppLe (pm z63) (pa z37) z148)) (ppMul 13107199999 (ppLe (pm z27) (pa z33) (@liftLe (false) (Real.exp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) (Params.bounds p).2.1 (@Rules.exp_false ((p.s : ℝ) ^ 300)).1)))))
        let z168 := (ppSum (ppMul 13107199999 (ppLt (ppSM 65536 (pm z39)) (ppAP (pa z26) (ppSP 1048576 z65)) ((@Rules.log_rules (false) ((p.s : ℝ) ^ 300)).2.1 (@Rules.powEvenRules ((p.s : ℝ)) (300) (@Rules.powEven 150)).1))) (ppMul 19 (ppLt (ppSM 65536 (pm z35)) (ppAP (pa z24) (ppSP 1048576 z65)) ((@Rules.log_rules (false) ((p.k : ℝ) ^ 10000)).2.1 (@Rules.powEvenRules ((p.k : ℝ)) (10000) (@Rules.powEven 5000)).1))))
        exact (@Pack.finish _ _ _ _ (ppSum z102 (ppSum z127 (ppSum z154 (ppSum (ppMul 19 (ppLe (pm z25) z104 (@liftLe (false) (Real.exp ((p.k : ℝ) ^ 10000)) (p.X) (Params.bounds p).2.2.1 (@Rules.exp_false ((p.k : ℝ) ^ 10000)).1))) z168)))) (by decide +kernel)))))
    repair ℓ := repair hL hm fit hP ℓ
  }⟩

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
