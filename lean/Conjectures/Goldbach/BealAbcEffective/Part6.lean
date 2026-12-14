import Conjectures.Goldbach.BealAbcEffective.Repair
import Conjectures.Goldbach.BealAbcEffective.Safe
import Conjectures.Goldbach.BealAbcEffective.Arith1
import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part3
import Conjectures.Goldbach.BealAbcEffective.Part5

open BealLinear OAI.NumberTheory.Transcendence.Arith.Scl

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.
-- OAI.NumberTheory.ABC.Effective.Fold.ElementaryMove
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
def cost (m ν : ℕ) (t : ℤ) : ℝ := 10 * m * ν * log (2 + m + |(t : ℝ)|)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
def shift (t : ℤ) : p.Label → ℤ
  | none => t
  | some ℓ => t % (ℓ.val ^ p.s : ℕ)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
structure Affordable (p : Params) (m ν : ℕ) : Prop where
  small : (m : ℝ) ≤ exp (p.X ^ 2)
  budget (t : ℤ) (ℓ : p.primes) : cost m ν (shift t (some ℓ)) ≤ p.q * p.X ^ 570

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma affordable (hσ : 1 / p.X ^ 510 ≤ σ) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2)
    (hν : (ν : ℝ) ≤ σ * p.q) : Affordable p m ν := by
  have sx := p.s_le_k.trans p.k_le_X
  rw [← spow_eq p.X 510] at hσ
  have small : (m : ℝ) ≤ exp (p.X ^ 2) := by exact (Classical.byContradiction (fun aHx0 => (by let zz61 := (1 * (spow p.X 510)⁻¹ : ℝ); let zz43 := ((spow p.X 510)⁻¹ : ℝ); let zz45 := (Real.exp (p.X ^ 2) : ℝ); let zz33 := (p.X ^ 2 : ℝ); let zz41 := (spow p.X 510 : ℝ); let zz47 := ((σ ^ 2)⁻¹ : ℝ); let zz39 := (σ ^ 2 : ℝ); let zz31 := (p.X : ℝ); let zz37 := ((p.s : ℝ) ^ 2 : ℝ); let zz29 := ((p.s : ℝ) : ℝ); let zz63 := (10 ^ 10 : ℝ); let zz51 := (12 * (p.s : ℝ) ^ 2 * (σ ^ 2)⁻¹ : ℝ); let zz49 := (12 * (p.s : ℝ) ^ 2 : ℝ); let zz294 := (@Rules.inv_rules false zz41); let zz300 := ((@slit false zz31 (510 : ℕ) rfl).2); let zz326 := (@Rules.one_rule); let zz336 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz340 := (arithmetic18 zz63 zz326 (@Rules.Scale.linear zz63 (1 : ℝ) false 10000000000 0 zz336)); let zz342 := (@chainSW (0 : ℝ) zz63 zz29 zz340 p.s_lo); let zz349 := (@Rules.Scale.linear zz61 zz43 false 1 0 (@Rules.Scale.left (1 : ℝ) zz43 false 1 1 (@Rules.Scale.one))); let zz382 := (@Rules.exp_false zz33); let zz429 := ((@Rules.npowLit false zz29 (2 : ℕ) rfl).2); let zz517 := (@Asym.realNLe ((m : ℝ) : ℝ) zz45 aHx0); let zz518 := (zz382.1); let zz549 := (@chainWS (0 : ℝ) zz45 ((m : ℝ) : ℝ) (@RealTerm.weaken (0 : ℝ) zz45 zz518) zz517); exact (arithmetic209 (@Rules.L false zz61) (@Rules.L false (σ : ℝ)) (@Rules.L false (2 : ℝ)) (@Rules.L false zz43) (@Rules.L false zz45) zz33 (@Rules.L false zz41) (@Rules.L false zz47) (@Rules.L false zz39) (@Rules.L false zz33) (@Rules.L false zz31) (@Rules.L false zz37) (@Rules.L false zz29) (@Rules.Scale.K false 12 1) (@Rules.Scale.K false 2 1) (@Rules.Scale.K false 3 1) (@Rules.L false zz63) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 9765625 1) (@Rules.Scale.K false 5 1) (@Rules.L false ((m : ℝ) : ℝ)) (@Rules.L false zz51) (@Rules.L false zz49) (@liftLe false zz61 (σ : ℝ) hσ (@chainSW (0 : ℝ) zz43 zz61 (((zz294.2).1) ((zz300.1) (@chainSW (0 : ℝ) zz29 zz31 zz342 sx))) (@RealTerm.eqGe zz61 zz43 zz349))) zz326 ((@Rules.log_two_false).1) (@Rules.compareEq false zz61 zz43 zz349) (zz382.2) (zz294.1) ((@Rules.inv_rules false zz39).1) ((((@Rules.npowLit false zz31 (2 : ℕ) rfl).2).2).1) ((zz300.2).1) ((zz429.2).1) ((((@Rules.npowLit false (σ : ℝ) (2 : ℕ) rfl).2).2).1) (@Rules.Scale.Kproduct false 12 2 2 3 rfl rfl) (@Rules.Scale.K2 false) ((@Rules.Scale.enclose false 3 256 405 406 rfl rfl).2) (@Rules.Scale.liftUnit false zz63 false 10000000000 1 zz336) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.Kpower false 9765625 10 5 rfl) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@liftLe false zz63 zz29 p.s_lo zz340) (@liftLt false zz45 ((m : ℝ) : ℝ) zz517 zz518) ((((@Rules.log_rules false zz33).2).1) ((@Rules.powEvenRules zz31 (2 : ℕ) (@Rules.powEven 1)).1)) (@liftLe false zz29 zz31 sx zz342) (@liftLe false ((m : ℝ) : ℝ) zz51 hm zz549) (((((((((((((@Rules.mul_rules false zz49 zz47).2).2).2).2).2).2).2).2).2).2).1) (@chainSW (0 : ℝ) ((m : ℝ) : ℝ) zz51 zz549 hm)) (((@Rules.Scale.lift false zz49 zz37 false 12 1 (@Rules.Scale.left (12 : ℝ) zz37 false 12 1 (@Rules.Scale.nat 12)) rfl).1) ((zz429.1) zz342))))))
  refine ⟨small, fun t ℓ => ?_⟩
  have sh : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
  rw [← spow_eq p.X 570]
  exact (Classical.byContradiction (fun aHx0 => (@splitGuard (2 + (m : ℝ) + |↑(shift t (some ℓ))| : ℝ) (2 * (|↑(shift t (some ℓ))| : ℝ)) (fun aHx1 => (by let zz94 := (1 * (spow p.X 510)⁻¹ : ℝ); let zz99 := (@Rules.L false (2 : ℝ)); let zz66 := ((spow p.X 510)⁻¹ : ℝ); let zz64 := (spow p.X 510 : ℝ); let zz84 := ((σ ^ 2)⁻¹ : ℝ); let zz62 := (σ ^ 2 : ℝ); let zz56 := (p.X ^ 2 : ℝ); let zz57 := (@Rules.L false zz56); let zz54 := (p.X : ℝ); let zz55 := (@Rules.L false zz54); let zz74 := (spow p.X 570 : ℝ); let zz60 := ((p.s : ℝ) ^ 2 : ℝ); let zz48 := ((p.s : ℝ) : ℝ); let zz49 := (@Rules.L false zz48); let zz47 := (@Rules.Scale.K false 2 1); let zz40 := (@Rules.Scale.K false 5 1); let zz96 := (10 ^ 10 : ℝ); let zz97 := (@Rules.L false zz96); let zz93 := (@Rules.Scale.K false 10000000000 1); let zz91 := (@Rules.Scale.K false 9765625 1); let zz72 := (10 * (m : ℝ) * (ν : ℝ) * log (2 + (m : ℝ) + |↑(shift t (some ℓ))|) : ℝ); let zz70 := (10 * (m : ℝ) * (ν : ℝ) : ℝ); let zz0 := (2 + (m : ℝ) + |↑(shift t (some ℓ))| : ℝ); let zz68 := (@Rules.L false zz0); let zz86 := (12 * (p.s : ℝ) ^ 2 : ℝ); let zz52 := (10 * (m : ℝ) : ℝ); let zz88 := (12 * (p.s : ℝ) ^ 2 * (σ ^ 2)⁻¹ : ℝ); let zz82 := (σ * (p.q : ℝ) : ℝ); let zz78 := ((p.q : ℝ) : ℝ); let zz76 := ((p.q : ℝ) * spow p.X 570 : ℝ); let zz379 := (@Rules.inv_rules false zz64); let zz380 := (zz379.2); let zz382 := (510 : ℕ); let zz385 := ((@slit false zz54 zz382 rfl).2); let zz411 := (@Rules.one_rule); let zz420 := (@Rules.Scale.nat 10); let zz421 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 zz420); let zz425 := (arithmetic18 zz96 zz411 (@Rules.Scale.linear zz96 (1 : ℝ) false 10000000000 0 zz421)); let zz427 := (@chainSW (0 : ℝ) zz96 zz48 zz425 p.s_lo); let zz429 := (@chainSW (0 : ℝ) zz48 zz54 zz427 sx); let zz434 := (@Rules.Scale.linear zz94 zz66 false 1 0 (@Rules.Scale.left (1 : ℝ) zz66 false 1 1 (@Rules.Scale.one))); let zz454 := (@Rules.log_two_false); let zz455 := (zz454.1); let zz486 := ((@Rules.npowLit false zz54 (2 : ℕ) rfl).2); let zz488 := ((zz486.2).1); let zz495 := (570 : ℕ); let zz497 := ((@slit false zz54 zz495 rfl).2); let zz517 := ((@Rules.npowLit false zz48 (2 : ℕ) rfl).2); let zz546 := (@Rules.Scale.K2 false); let zz575 := ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1); let zz584 := (@Rules.Scale.liftUnit false zz96 false 10000000000 1 zz421); let zz594 := (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl); let zz602 := (@Rules.Scale.Kpower false 9765625 10 5 rfl); let zz606 := (@liftLe false zz96 zz48 p.s_lo zz425); let zz612 := (@liftLe false zz48 zz54 sx zz427); let zz626 := ((((((@Rules.mul_rules false zz70 (log (2 + (m : ℝ) + |↑(shift t (some ℓ))|) : ℝ)).2).2).2).2).2); let zz627 := (zz626.2); let zz633 := (@Rules.mul_rules false zz78 zz74); let zz637 := ((((zz633.2).2).2).2); let zz649 := (@Asym.realNLe zz72 zz76 aHx0); let zz650 := (@chainWS (0 : ℝ) zz76 zz72 (((zz637.1) ((@Rules.nat_rules (p.q : ℕ)).1)) ((@seven zz54 zz495 (@Rules.powEven 285)).1)) zz649); let zz679 := (((((@Rules.mul_rules false zz52 ((ν : ℝ) : ℝ)).2).2).2).2); let zz680 := (zz679.2); let zz720 := ((@Rules.nat_rules (m : ℕ)).1); let zz728 := (@Rules.Scale.left (10 : ℝ) ((m : ℝ) : ℝ) false 10 1 zz420); let zz729 := (@Rules.Scale.linear zz52 ((m : ℝ) : ℝ) false 10 0 zz728); let zz732 := (arithmetic31 zz52 ((m : ℝ) : ℝ) zz720 zz729); let zz755 := ((ν : ℝ) * Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (m : ℝ) : ℝ); let zz756 := ((ν : ℝ) * Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) : ℝ); let zz788 := ((ν : ℝ) * (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (10 * (m : ℝ) * 1)) : ℝ); let zz789 := ((ν : ℝ) * (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * 1) : ℝ); let zz790 := (10 * (m : ℝ) * 1 : ℝ); let zz791 := ((ν : ℝ) * 1 : ℝ); let zz792 := (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * 1 : ℝ); let zz793 := (@Monomial.Proof.single ((ν : ℝ) : ℝ)); let zz794 := (@Monomial.Proof.single zz68); let zz798 := (@Monomial.Proof.single zz52); let zz799 := (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (10 * (m : ℝ) * 1) : ℝ); let zz804 := ((ν : ℝ) * (10 * (m : ℝ) * 1) : ℝ); let zz805 := (@Monomial.Proof.right zz790); let zz817 := (arithmetic211 zz755 zz72 zz650 (@Monomial.Proof.dist zz756 zz52 (10 * ((m : ℝ) : ℝ)) zz72 (10 * zz755) (@Monomial.Proof.join ((ν : ℝ) * Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (10 * (m : ℝ)) : ℝ) zz72 zz788 (@Monomial.Proof.merge zz756 zz52 zz789 zz790 zz788 (@Monomial.Proof.merge ((ν : ℝ) : ℝ) zz68 zz791 zz792 zz789 zz793 zz794 (@Monomial.Proof.takeL ((ν : ℝ) : ℝ) (1 : ℝ) zz792 zz792 (@Monomial.Proof.left zz792))) zz798 (@Monomial.Proof.takeL ((ν : ℝ) : ℝ) zz792 zz790 zz799 (@Monomial.Proof.takeL zz68 (1 : ℝ) zz790 zz790 (@Monomial.Proof.left zz790)))) (@Monomial.Proof.merge zz70 zz68 zz804 zz792 zz788 (@Monomial.Proof.merge zz52 ((ν : ℝ) : ℝ) zz790 zz791 zz804 zz798 zz793 (@Monomial.Proof.takeR ((ν : ℝ) : ℝ) zz790 (1 : ℝ) zz790 zz805)) zz794 (@Monomial.Proof.takeL ((ν : ℝ) : ℝ) zz790 zz792 zz799 (@Monomial.Proof.takeR zz68 zz790 (1 : ℝ) zz790 zz805)))) (@Monomial.Proof.scale zz756 10 ((m : ℝ) : ℝ) zz755 (@Monomial.Proof.rfl' zz755)) zz729)); let zz877 := ((((((@Rules.mul_rules false (σ : ℝ) zz78).2).2).2).2).2); let zz884 := (@chainSW (0 : ℝ) ((ν : ℝ) : ℝ) zz82 (@RealTerm.notLe ((ν : ℝ) : ℝ) (0 : ℝ) (@revLe (@RealTerm.le ((ν : ℝ) : ℝ) (0 : ℝ)) zz70 (0 : ℝ) ((zz680.1) zz732) (@RealTerm.notLe zz70 (0 : ℝ) (@revLe (@RealTerm.le zz70 (0 : ℝ)) zz72 (0 : ℝ) (@skipGuard (@RealTerm.le zz70 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz68) (@RealTerm.le zz72 (0 : ℝ)) (zz627.1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))) zz650)))) hν); let zz909 := (((zz633.1) (@RealTerm.notLe zz78 (0 : ℝ) (@revLe (@RealTerm.le zz78 (0 : ℝ)) zz82 (0 : ℝ) ((zz877.1) (@chainWW (0 : ℝ) zz94 (σ : ℝ) (@chainWW (0 : ℝ) zz66 zz94 ((((zz380.2).2).1) ((@seven zz54 zz382 (@Rules.powEven 255)).1)) (@RealTerm.eqGe zz94 zz66 zz434)) hσ)) zz884))) ((zz497.1) zz429)); let zz942 := (Real.exp (p.X ^ 2) : ℝ); let zz943 := (@Rules.L false zz942); let zz2 := (|↑(shift t (some ℓ))| : ℝ); let zz1008 := (zz454.2); let zz1016 := ((@Rules.exp_false zz56).2); let zz1025 := (@Rules.L false (1 : ℝ)); let zz1125 := (arithmetic25 zz99 zz1008); let zz1339 := (arithmetic15 zz47 zz99 zz455 zz546); let zz1433 := (arithmetic17 zz40 zz99 zz455 zz575); let zz1442 := (arithmetic16 zz91 zz40 zz1433 zz602); let zz1454 := (arithmetic14 zz93 zz47 zz91 zz1339 zz1442 zz594); let zz1461 := (arithmetic13 zz97 zz93 zz1454 zz584); let zz1468 := (arithmetic12 zz49 zz97 zz1461 zz606); let zz1475 := (arithmetic12 zz55 zz49 zz1468 zz612); let zz1484 := (arithmetic214 zz57 zz55 zz1475 zz488); let zz1492 := (arithmetic213 zz1025 zz99 zz57 (@RealTerm.eqLe zz1025 (0 : ℝ) (@Rules.log_one_rule false)) zz1125 zz1484 zz411); let zz1502 := ((@Rules.abs_rules false (↑(shift t (some ℓ)) : ℝ)).1); let zz1520 := (2 + (m : ℝ) : ℝ); let zz1589 := (arithmetic173 (2 : ℝ) zz411 (@Rules.Scale.linear (2 : ℝ) (1 : ℝ) false 2 0 (@Rules.Scale.nat 2))); let zz1603 := (arithmetic105 zz1520 (2 : ℝ) ((m : ℝ) : ℝ) zz1589 zz720 (@Rules.add_rule (2 : ℝ) ((m : ℝ) : ℝ))); let zz1616 := (arithmetic105 zz0 zz1520 zz2 zz1603 zz1502 (@Rules.add_rule zz1520 zz2)); let zz1624 := (arithmetic212 zz68 zz56 zz99 zz943 (@Rules.L false zz2) zz1008 zz411 zz1016 (@RealTerm.notLe zz56 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz56 (18446744073709551616 * (1 : ℝ))) zz57 (zz1025 + (64 * zz99)) (@Rules.compareLe false false false 0 64 zz56 (1 : ℝ) ((zz486.1) zz429)) zz1492)) (@Rules.weak_le false zz2 zz942 sh zz1502 (@chainWW (0 : ℝ) zz56 zz943 ((@Rules.powEvenRules zz54 (2 : ℕ) (@Rules.powEven 1)).1) (@RealTerm.eqGe zz943 zz56 zz1016))) (@Rules.compareLe false false false 0 1 zz0 zz2 zz1616 aHx1)); exact (arithmetic210 (@Rules.L false zz94) (@Rules.L false (σ : ℝ)) zz99 (@Rules.L false zz66) (@Rules.L false zz64) (@Rules.L false zz84) (@Rules.L false zz62) zz57 zz55 (@Rules.L false zz74) (@Rules.L false zz60) zz49 (@Rules.Scale.K false 12 1) zz47 (@Rules.Scale.K false 3 1) (@Rules.Scale.K false 10 1) zz40 zz97 zz93 zz91 (@Rules.L false zz72) (@Rules.L false zz70) (@Rules.L false zz68) (@Rules.L false zz86) (@Rules.L false zz52) (@Rules.L false ((ν : ℝ) : ℝ)) (@Rules.L false ((m : ℝ) : ℝ)) (@Rules.L false zz88) (@Rules.L false zz82) (@Rules.L false zz78) (@Rules.L false zz76) (@liftLe false zz94 (σ : ℝ) hσ (@chainSW (0 : ℝ) zz66 zz94 ((zz380.1) ((zz385.1) zz429)) (@RealTerm.eqGe zz94 zz66 zz434))) zz411 zz455 (@Rules.compareEq false zz94 zz66 zz434) (zz379.1) ((@Rules.inv_rules false zz62).1) zz488 ((zz497.2).1) ((zz385.2).1) ((zz517.2).1) ((((@Rules.npowLit false (σ : ℝ) (2 : ℕ) rfl).2).2).1) (@Rules.Scale.Kproduct false 12 2 2 3 rfl rfl) zz546 ((@Rules.Scale.enclose false 3 256 405 406 rfl rfl).2) (@Rules.Scale.Kproduct false 10 1 2 5 rfl rfl) zz575 zz584 zz594 zz602 zz606 zz612 ((((((zz627.2).2).2).2).1) zz650) (((@Rules.Scale.lift false zz86 zz60 false 12 1 (@Rules.Scale.left (12 : ℝ) zz60 false 12 1 (@Rules.Scale.nat 12)) rfl).1) ((zz517.1) zz427)) (((((((zz680.2).2).2).2).2).1) (@RealTerm.notLe zz70 (0 : ℝ) (@revLe (@RealTerm.le zz70 (0 : ℝ)) zz72 (0 : ℝ) (@skipGuard (@RealTerm.le zz70 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz68) (@RealTerm.le zz72 (0 : ℝ)) (zz627.1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))) zz650))) (@liftLe false ((m : ℝ) : ℝ) zz88 hm (@RealTerm.notLe ((m : ℝ) : ℝ) (0 : ℝ) (@revEq (@RealTerm.le ((m : ℝ) : ℝ) (0 : ℝ)) zz755 (0 : ℝ) ((((((((((((@Rules.mul_rules false zz756 ((m : ℝ) : ℝ)).2).2).2).2).2).2).2).2).2).1) zz720) zz817))) (@liftLe false ((ν : ℝ) : ℝ) zz82 hν (@RealTerm.notLe ((ν : ℝ) : ℝ) (0 : ℝ) (@revLe (@RealTerm.le ((ν : ℝ) : ℝ) (0 : ℝ)) zz70 (0 : ℝ) ((zz680.1) zz732) (@RealTerm.notLe zz70 (0 : ℝ) (@revLe (@RealTerm.le zz70 (0 : ℝ)) zz72 (0 : ℝ) (@skipGuard (@RealTerm.le zz70 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz68) (@RealTerm.le zz72 (0 : ℝ)) (zz627.1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))) zz650))))) (((@Rules.Scale.lift false zz52 ((m : ℝ) : ℝ) false 10 1 zz728 rfl).1) (@RealTerm.notLe ((m : ℝ) : ℝ) (0 : ℝ) (@revEq (@RealTerm.le ((m : ℝ) : ℝ) (0 : ℝ)) zz755 (0 : ℝ) ((((((((((((@Rules.mul_rules false zz756 ((m : ℝ) : ℝ)).2).2).2).2).2).2).2).2).2).1) zz720) zz817))) (((((((((((((@Rules.mul_rules false zz86 zz84).2).2).2).2).2).2).2).2).2).2).1) (@chainSW (0 : ℝ) ((m : ℝ) : ℝ) zz88 (@RealTerm.notLe ((m : ℝ) : ℝ) (0 : ℝ) (@revEq (@RealTerm.le ((m : ℝ) : ℝ) (0 : ℝ)) zz755 (0 : ℝ) ((((((((((((@Rules.mul_rules false zz756 ((m : ℝ) : ℝ)).2).2).2).2).2).2).2).2).2).1) zz720) zz817)) hm)) (((((((zz877.2).2).2).2).2).1) zz884) (@liftLt false zz76 zz72 zz649 zz909) ((((((((zz637.2).2).2).2).2).2).1) zz909) (@Rules.compareLe false false false 0 1 zz68 zz56 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)) zz1624)))) (fun aHx2 => (by let zz94 := (1 * (spow p.X 510)⁻¹ : ℝ); let zz81 := (@Rules.L false (σ : ℝ)); let zz99 := (@Rules.L false (2 : ℝ)); let zz66 := ((spow p.X 510)⁻¹ : ℝ); let zz64 := (spow p.X 510 : ℝ); let zz84 := ((σ ^ 2)⁻¹ : ℝ); let zz85 := (@Rules.L false zz84); let zz62 := (σ ^ 2 : ℝ); let zz63 := (@Rules.L false zz62); let zz74 := (spow p.X 570 : ℝ); let zz75 := (@Rules.L false zz74); let zz54 := (p.X : ℝ); let zz55 := (@Rules.L false zz54); let zz60 := ((p.s : ℝ) ^ 2 : ℝ); let zz61 := (@Rules.L false zz60); let zz48 := ((p.s : ℝ) : ℝ); let zz49 := (@Rules.L false zz48); let zz59 := (@Rules.Scale.K false 12 1); let zz47 := (@Rules.Scale.K false 2 1); let zz46 := (@Rules.Scale.K false 3 1); let zz42 := (@Rules.Scale.K false 10 1); let zz40 := (@Rules.Scale.K false 5 1); let zz96 := (10 ^ 10 : ℝ); let zz97 := (@Rules.L false zz96); let zz93 := (@Rules.Scale.K false 10000000000 1); let zz91 := (@Rules.Scale.K false 9765625 1); let zz72 := (10 * (m : ℝ) * (ν : ℝ) * log (2 + (m : ℝ) + |↑(shift t (some ℓ))|) : ℝ); let zz73 := (@Rules.L false zz72); let zz70 := (10 * (m : ℝ) * (ν : ℝ) : ℝ); let zz71 := (@Rules.L false zz70); let zz0 := (2 + (m : ℝ) + |↑(shift t (some ℓ))| : ℝ); let zz68 := (@Rules.L false zz0); let zz69 := (@Rules.L false zz68); let zz86 := (12 * (p.s : ℝ) ^ 2 : ℝ); let zz87 := (@Rules.L false zz86); let zz52 := (10 * (m : ℝ) : ℝ); let zz53 := (@Rules.L false zz52); let zz51 := (@Rules.L false ((ν : ℝ) : ℝ)); let zz44 := (@Rules.L false ((m : ℝ) : ℝ)); let zz88 := (12 * (p.s : ℝ) ^ 2 * (σ ^ 2)⁻¹ : ℝ); let zz89 := (@Rules.L false zz88); let zz82 := (σ * (p.q : ℝ) : ℝ); let zz83 := (@Rules.L false zz82); let zz78 := ((p.q : ℝ) : ℝ); let zz79 := (@Rules.L false zz78); let zz76 := ((p.q : ℝ) * spow p.X 570 : ℝ); let zz77 := (@Rules.L false zz76); let zz379 := (@Rules.inv_rules false zz64); let zz380 := (zz379.2); let zz382 := (510 : ℕ); let zz385 := ((@slit false zz54 zz382 rfl).2); let zz411 := (@Rules.one_rule); let zz420 := (@Rules.Scale.nat 10); let zz421 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 zz420); let zz425 := (arithmetic18 zz96 zz411 (@Rules.Scale.linear zz96 (1 : ℝ) false 10000000000 0 zz421)); let zz427 := (@chainSW (0 : ℝ) zz96 zz48 zz425 p.s_lo); let zz429 := (@chainSW (0 : ℝ) zz48 zz54 zz427 sx); let zz434 := (@Rules.Scale.linear zz94 zz66 false 1 0 (@Rules.Scale.left (1 : ℝ) zz66 false 1 1 (@Rules.Scale.one))); let zz455 := ((@Rules.log_two_false).1); let zz476 := ((@Rules.inv_rules false zz62).1); let zz495 := (570 : ℕ); let zz497 := ((@slit false zz54 zz495 rfl).2); let zz499 := ((zz497.2).1); let zz517 := ((@Rules.npowLit false zz48 (2 : ℕ) rfl).2); let zz519 := ((zz517.2).1); let zz530 := ((((@Rules.npowLit false (σ : ℝ) (2 : ℕ) rfl).2).2).1); let zz540 := (@Rules.Scale.Kproduct false 12 2 2 3 rfl rfl); let zz546 := (@Rules.Scale.K2 false); let zz556 := ((@Rules.Scale.enclose false 3 256 405 406 rfl rfl).2); let zz566 := (@Rules.Scale.Kproduct false 10 1 2 5 rfl rfl); let zz575 := ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1); let zz584 := (@Rules.Scale.liftUnit false zz96 false 10000000000 1 zz421); let zz594 := (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl); let zz602 := (@Rules.Scale.Kpower false 9765625 10 5 rfl); let zz606 := (@liftLe false zz96 zz48 p.s_lo zz425); let zz612 := (@liftLe false zz48 zz54 sx zz427); let zz626 := ((((((@Rules.mul_rules false zz70 (log (2 + (m : ℝ) + |↑(shift t (some ℓ))|) : ℝ)).2).2).2).2).2); let zz627 := (zz626.2); let zz633 := (@Rules.mul_rules false zz78 zz74); let zz637 := ((((zz633.2).2).2).2); let zz649 := (@Asym.realNLe zz72 zz76 aHx0); let zz650 := (@chainWS (0 : ℝ) zz76 zz72 (((zz637.1) ((@Rules.nat_rules (p.q : ℕ)).1)) ((@seven zz54 zz495 (@Rules.powEven 285)).1)) zz649); let zz651 := ((((((zz627.2).2).2).2).1) zz650); let zz667 := (((@Rules.Scale.lift false zz86 zz60 false 12 1 (@Rules.Scale.left (12 : ℝ) zz60 false 12 1 (@Rules.Scale.nat 12)) rfl).1) ((zz517.1) zz427)); let zz679 := (((((@Rules.mul_rules false zz52 ((ν : ℝ) : ℝ)).2).2).2).2); let zz680 := (zz679.2); let zz720 := ((@Rules.nat_rules (m : ℕ)).1); let zz728 := (@Rules.Scale.left (10 : ℝ) ((m : ℝ) : ℝ) false 10 1 zz420); let zz729 := (@Rules.Scale.linear zz52 ((m : ℝ) : ℝ) false 10 0 zz728); let zz732 := (arithmetic31 zz52 ((m : ℝ) : ℝ) zz720 zz729); let zz745 := (((((((zz680.2).2).2).2).2).1) (@RealTerm.notLe zz70 (0 : ℝ) (@revLe (@RealTerm.le zz70 (0 : ℝ)) zz72 (0 : ℝ) (@skipGuard (@RealTerm.le zz70 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz68) (@RealTerm.le zz72 (0 : ℝ)) (zz627.1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))) zz650))); let zz2086 := ((((@Rules.log_rules false zz68).2).1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))); let zz755 := ((ν : ℝ) * Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (m : ℝ) : ℝ); let zz756 := ((ν : ℝ) * Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) : ℝ); let zz788 := ((ν : ℝ) * (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (10 * (m : ℝ) * 1)) : ℝ); let zz789 := ((ν : ℝ) * (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * 1) : ℝ); let zz790 := (10 * (m : ℝ) * 1 : ℝ); let zz791 := ((ν : ℝ) * 1 : ℝ); let zz792 := (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * 1 : ℝ); let zz793 := (@Monomial.Proof.single ((ν : ℝ) : ℝ)); let zz794 := (@Monomial.Proof.single zz68); let zz798 := (@Monomial.Proof.single zz52); let zz799 := (Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (10 * (m : ℝ) * 1) : ℝ); let zz804 := ((ν : ℝ) * (10 * (m : ℝ) * 1) : ℝ); let zz805 := (@Monomial.Proof.right zz790); let zz817 := (arithmetic211 zz755 zz72 zz650 (@Monomial.Proof.dist zz756 zz52 (10 * ((m : ℝ) : ℝ)) zz72 (10 * zz755) (@Monomial.Proof.join ((ν : ℝ) * Rules.L false (2 + (m : ℝ) + |↑(shift t (some ℓ))|) * (10 * (m : ℝ)) : ℝ) zz72 zz788 (@Monomial.Proof.merge zz756 zz52 zz789 zz790 zz788 (@Monomial.Proof.merge ((ν : ℝ) : ℝ) zz68 zz791 zz792 zz789 zz793 zz794 (@Monomial.Proof.takeL ((ν : ℝ) : ℝ) (1 : ℝ) zz792 zz792 (@Monomial.Proof.left zz792))) zz798 (@Monomial.Proof.takeL ((ν : ℝ) : ℝ) zz792 zz790 zz799 (@Monomial.Proof.takeL zz68 (1 : ℝ) zz790 zz790 (@Monomial.Proof.left zz790)))) (@Monomial.Proof.merge zz70 zz68 zz804 zz792 zz788 (@Monomial.Proof.merge zz52 ((ν : ℝ) : ℝ) zz790 zz791 zz804 zz798 zz793 (@Monomial.Proof.takeR ((ν : ℝ) : ℝ) zz790 (1 : ℝ) zz790 zz805)) zz794 (@Monomial.Proof.takeL ((ν : ℝ) : ℝ) zz790 zz792 zz799 (@Monomial.Proof.takeR zz68 zz790 (1 : ℝ) zz790 zz805)))) (@Monomial.Proof.scale zz756 10 ((m : ℝ) : ℝ) zz755 (@Monomial.Proof.rfl' zz755)) zz729)); let zz820 := (@liftLe false ((m : ℝ) : ℝ) zz88 hm (@RealTerm.notLe ((m : ℝ) : ℝ) (0 : ℝ) (@revEq (@RealTerm.le ((m : ℝ) : ℝ) (0 : ℝ)) zz755 (0 : ℝ) ((((((((((((@Rules.mul_rules false zz756 ((m : ℝ) : ℝ)).2).2).2).2).2).2).2).2).2).1) zz720) zz817))); let zz831 := (@liftLe false ((ν : ℝ) : ℝ) zz82 hν (@RealTerm.notLe ((ν : ℝ) : ℝ) (0 : ℝ) (@revLe (@RealTerm.le ((ν : ℝ) : ℝ) (0 : ℝ)) zz70 (0 : ℝ) ((zz680.1) zz732) (@RealTerm.notLe zz70 (0 : ℝ) (@revLe (@RealTerm.le zz70 (0 : ℝ)) zz72 (0 : ℝ) (@skipGuard (@RealTerm.le zz70 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz68) (@RealTerm.le zz72 (0 : ℝ)) (zz627.1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))) zz650))))); let zz842 := (((@Rules.Scale.lift false zz52 ((m : ℝ) : ℝ) false 10 1 zz728 rfl).1) (@RealTerm.notLe ((m : ℝ) : ℝ) (0 : ℝ) (@revEq (@RealTerm.le ((m : ℝ) : ℝ) (0 : ℝ)) zz755 (0 : ℝ) ((((((((((((@Rules.mul_rules false zz756 ((m : ℝ) : ℝ)).2).2).2).2).2).2).2).2).2).1) zz720) zz817))); let zz863 := (((((((((((((@Rules.mul_rules false zz86 zz84).2).2).2).2).2).2).2).2).2).2).1) (@chainSW (0 : ℝ) ((m : ℝ) : ℝ) zz88 (@RealTerm.notLe ((m : ℝ) : ℝ) (0 : ℝ) (@revEq (@RealTerm.le ((m : ℝ) : ℝ) (0 : ℝ)) zz755 (0 : ℝ) ((((((((((((@Rules.mul_rules false zz756 ((m : ℝ) : ℝ)).2).2).2).2).2).2).2).2).2).1) zz720) zz817)) hm)); let zz877 := ((((((@Rules.mul_rules false (σ : ℝ) zz78).2).2).2).2).2); let zz884 := (@chainSW (0 : ℝ) ((ν : ℝ) : ℝ) zz82 (@RealTerm.notLe ((ν : ℝ) : ℝ) (0 : ℝ) (@revLe (@RealTerm.le ((ν : ℝ) : ℝ) (0 : ℝ)) zz70 (0 : ℝ) ((zz680.1) zz732) (@RealTerm.notLe zz70 (0 : ℝ) (@revLe (@RealTerm.le zz70 (0 : ℝ)) zz72 (0 : ℝ) (@skipGuard (@RealTerm.le zz70 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz68) (@RealTerm.le zz72 (0 : ℝ)) (zz627.1) (@RealTerm.weaken (0 : ℝ) zz68 (@RealTerm.notLe zz68 (0 : ℝ) (@revLe (@RealTerm.le zz68 (0 : ℝ)) zz72 (0 : ℝ) ((zz626.1) (((zz679.1) zz732) ((@Rules.nat_rules (ν : ℕ)).1))) zz650)))) zz650)))) hν); let zz885 := (((((((zz877.2).2).2).2).2).1) zz884); let zz909 := (((zz633.1) (@RealTerm.notLe zz78 (0 : ℝ) (@revLe (@RealTerm.le zz78 (0 : ℝ)) zz82 (0 : ℝ) ((zz877.1) (@chainWW (0 : ℝ) zz94 (σ : ℝ) (@chainWW (0 : ℝ) zz66 zz94 ((((zz380.2).2).1) ((@seven zz54 zz382 (@Rules.powEven 255)).1)) (@RealTerm.eqGe zz94 zz66 zz434)) hσ)) zz884))) ((zz497.1) zz429)); let zz910 := (@liftLt false zz76 zz72 zz649 zz909); let zz926 := ((((((((zz637.2).2).2).2).2).2).1) zz909); let zz1520 := (2 + (m : ℝ) : ℝ); let zz2 := (|↑(shift t (some ℓ))| : ℝ); let zz1586 := (@Rules.Scale.linear (2 : ℝ) (1 : ℝ) false 2 0 (@Rules.Scale.nat 2)); let zz1589 := (arithmetic173 (2 : ℝ) zz411 zz1586); let zz1599 := (@Rules.add_rule (2 : ℝ) ((m : ℝ) : ℝ)); let zz1603 := (arithmetic105 zz1520 (2 : ℝ) ((m : ℝ) : ℝ) zz1589 zz720 zz1599); let zz1612 := (@Rules.add_rule zz1520 zz2); let zz1616 := (arithmetic105 zz0 zz1520 zz2 zz1603 ((@Rules.abs_rules false (↑(shift t (some ℓ)) : ℝ)).1) zz1612); let zz2752 := (arithmetic176 zz0 zz1520 zz2 zz1612 aHx2); let zz2762 := (arithmetic216 zz0 ((m : ℝ) : ℝ) zz53 zz52 zz99 (2 : ℝ) zz85 zz63 zz75 zz55 zz1520 zz2 zz61 zz49 zz81 zz59 zz47 zz46 zz42 zz40 zz97 zz93 zz91 (@Rules.L false zz1520) zz73 zz71 zz69 zz87 zz51 zz68 zz44 zz89 zz83 zz79 zz77 ((((@Rules.log_rules false zz52).2).1) zz732) zz411 zz455 zz1586 zz476 zz499 zz1612 zz519 zz530 zz540 zz729 zz1599 zz546 zz556 zz566 zz575 zz584 zz594 zz602 zz606 ((((@Rules.log_rules false zz1520).2).1) (@RealTerm.weaken (0 : ℝ) zz1520 zz1603)) zz612 zz651 zz667 zz745 zz2086 zz820 zz831 zz842 zz863 zz885 zz910 zz926 aHx2 (@Rules.compareLe false false false 0 1 zz0 zz1520 zz1616 zz2752)); exact (arithmetic215 (@Rules.L false zz94) zz81 zz99 (@Rules.L false zz66) (@Rules.L false zz64) zz85 zz63 zz75 zz55 zz61 zz49 zz59 zz47 zz46 zz42 zz40 zz97 zz93 zz91 zz73 zz71 zz69 zz87 zz53 zz51 zz68 zz44 zz89 zz83 zz79 zz77 (@liftLe false zz94 (σ : ℝ) hσ (@chainSW (0 : ℝ) zz66 zz94 ((zz380.1) ((zz385.1) zz429)) (@RealTerm.eqGe zz94 zz66 zz434))) zz411 zz455 (@Rules.compareEq false zz94 zz66 zz434) (zz379.1) zz476 zz499 ((zz385.2).1) zz519 zz530 zz540 zz546 zz556 zz566 zz575 zz584 zz594 zz602 zz606 zz612 zz651 zz667 zz745 zz2086 zz820 zz831 zz842 zz863 zz885 zz910 zz926 (@Rules.compareLe false false false 0 2 zz0 ((m : ℝ) : ℝ) zz1616 zz2762)))))))

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma shift_zero (i : p.Label) : shift 0 i = 0 := by cases i <;> simp [shift]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma shift_red (t : ℤ) (ℓ : p.primes) :
    (shift t (some ℓ) : ZMod ℓ) = t := by

  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
  exact dvd_trans (b := ((ℓ.val ^ p.s : ℕ) : ℤ))
    (by exact_mod_cast dvd_pow_self ℓ.val (NeZero.ne p.s))
    (by unfold shift; exact Int.dvd_self_sub_emod ..)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
def node (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : Slot m ν) (i : p.Label) :
    G p.s ℤ :=
  rep g i * simple k (shift t i + j.1.val)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
lemma fits_node (A : Affordable p m ν) (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : Slot m ν) :
    FitsLabel (node g k t j) := by
  intro ℓ
  refine ⟨?_, ?_⟩
  · unfold node
    have hj : (j.1.val : ℝ) ≤ exp (p.X ^ 2) :=
      (Nat.cast_le.mpr j.1.isLt.le).trans A.small
    have ht : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
    have sx := p.s_le_k.trans p.k_le_X
    have bound : |((shift t (some ℓ) + (j.1.val : ℤ) : ℤ) : ℝ)| ≤ exp (p.X ^ 3) := by
      push_cast
      refine (abs_add_le ..).trans ?_
      exact (Classical.byContradiction (fun aHx0 => (@splitGuard (Real.exp (p.X ^ 3) : ℝ) (2 * (|↑(shift t (some ℓ))| : ℝ)) (fun aHx1 => (by let zz36 := (@Rules.L false (2 : ℝ)); let zz19 := (@Rules.Scale.K false 5 1); let zz33 := (p.X ^ 2 : ℝ); let zz34 := (@Rules.L false zz33); let zz31 := (p.X : ℝ); let zz32 := (@Rules.L false zz31); let zz29 := (p.X ^ 3 : ℝ); let zz25 := (10 ^ 10 : ℝ); let zz26 := (@Rules.L false zz25); let zz24 := (@Rules.Scale.K false 10000000000 1); let zz22 := (@Rules.Scale.K false 2 1); let zz21 := (@Rules.Scale.K false 9765625 1); let zz27 := ((p.s : ℝ) : ℝ); let zz28 := (@Rules.L false zz27); let zz156 := ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1); let zz163 := (@Rules.one_rule); let zz172 := (@Rules.log_two_false); let zz173 := (zz172.1); let zz184 := ((@Rules.npowLit false zz31 (2 : ℕ) rfl).2); let zz186 := ((zz184.2).1); let zz195 := ((@Rules.npowLit false zz31 (3 : ℕ) rfl).2); let zz205 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz206 := (@Rules.Scale.liftUnit false zz25 false 10000000000 1 zz205); let zz219 := (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl); let zz223 := (@Rules.Scale.K2 false); let zz230 := (@Rules.Scale.Kpower false 9765625 10 5 rfl); let zz271 := (arithmetic18 zz25 zz163 (@Rules.Scale.linear zz25 (1 : ℝ) false 10000000000 0 zz205)); let zz272 := (@liftLe false zz25 zz27 p.s_lo zz271); let zz277 := (@chainSW (0 : ℝ) zz25 zz27 zz271 p.s_lo); let zz278 := (@liftLe false zz27 zz31 sx zz277); let zz288 := (@chainSW (0 : ℝ) zz27 zz31 zz277 sx); let zz299 := (Real.exp (p.X ^ 2) : ℝ); let zz300 := (@Rules.L false zz299); let zz0 := (Real.exp (p.X ^ 3) : ℝ); let zz2 := (|↑(shift t (some ℓ))| : ℝ); let zz375 := (zz172.2); let zz380 := ((@Rules.exp_false zz33).2); let zz387 := (@Rules.exp_false zz29); let zz395 := (@Rules.L false (1 : ℝ)); let zz497 := (arithmetic25 zz36 zz375); let zz707 := (arithmetic15 zz22 zz36 zz173 zz223); let zz801 := (arithmetic17 zz19 zz36 zz173 zz156); let zz810 := (arithmetic16 zz21 zz19 zz801 zz230); let zz822 := (arithmetic14 zz24 zz22 zz21 zz707 zz810 zz219); let zz829 := (arithmetic13 zz26 zz24 zz822 zz206); let zz836 := (arithmetic12 zz28 zz26 zz829 zz272); let zz843 := (arithmetic12 zz32 zz28 zz836 zz278); let zz852 := (arithmetic214 zz34 zz32 zz843 zz186); let zz860 := (arithmetic213 zz395 zz36 zz34 (@RealTerm.eqLe zz395 (0 : ℝ) (@Rules.log_one_rule false)) zz497 zz852 zz163); let zz894 := (arithmetic218 zz29 zz33 zz36 zz300 (@Rules.L false zz0) (@Rules.L false zz2) zz163 zz375 zz380 (zz387.2) (@RealTerm.notLe zz33 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz33 (18446744073709551616 * (1 : ℝ))) zz34 (zz395 + (64 * zz36)) (@Rules.compareLe false false false 0 64 zz33 (1 : ℝ) ((zz184.1) zz288)) zz860)) (@Rules.weak_le false zz2 zz299 ht ((@Rules.abs_rules false (↑(shift t (some ℓ)) : ℝ)).1) (@chainWW (0 : ℝ) zz33 zz300 ((@Rules.powEvenRules zz31 (2 : ℕ) (@Rules.powEven 1)).1) (@RealTerm.eqGe zz300 zz33 zz380))) (@Rules.compareLe false false false 0 1 zz0 zz2 (zz387.1) aHx1)); exact (arithmetic217 zz36 zz19 zz34 zz32 (@Rules.L false zz29) zz26 zz24 zz22 zz21 zz28 zz156 zz163 zz173 zz186 ((zz195.2).1) zz206 zz219 zz223 zz230 zz272 zz278 (@Rules.compareLe false false false 0 1 zz29 zz33 ((zz195.1) zz288) zz894)))) (fun aHx2 => (by let zz36 := (@Rules.L false (2 : ℝ)); let zz19 := (@Rules.Scale.K false 5 1); let zz33 := (p.X ^ 2 : ℝ); let zz34 := (@Rules.L false zz33); let zz31 := (p.X : ℝ); let zz32 := (@Rules.L false zz31); let zz29 := (p.X ^ 3 : ℝ); let zz25 := (10 ^ 10 : ℝ); let zz26 := (@Rules.L false zz25); let zz24 := (@Rules.Scale.K false 10000000000 1); let zz22 := (@Rules.Scale.K false 2 1); let zz21 := (@Rules.Scale.K false 9765625 1); let zz27 := ((p.s : ℝ) : ℝ); let zz28 := (@Rules.L false zz27); let zz156 := ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1); let zz163 := (@Rules.one_rule); let zz172 := (@Rules.log_two_false); let zz173 := (zz172.1); let zz184 := ((@Rules.npowLit false zz31 (2 : ℕ) rfl).2); let zz186 := ((zz184.2).1); let zz195 := ((@Rules.npowLit false zz31 (3 : ℕ) rfl).2); let zz205 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz206 := (@Rules.Scale.liftUnit false zz25 false 10000000000 1 zz205); let zz219 := (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl); let zz223 := (@Rules.Scale.K2 false); let zz230 := (@Rules.Scale.Kpower false 9765625 10 5 rfl); let zz271 := (arithmetic18 zz25 zz163 (@Rules.Scale.linear zz25 (1 : ℝ) false 10000000000 0 zz205)); let zz272 := (@liftLe false zz25 zz27 p.s_lo zz271); let zz277 := (@chainSW (0 : ℝ) zz25 zz27 zz271 p.s_lo); let zz278 := (@liftLe false zz27 zz31 sx zz277); let zz288 := (@chainSW (0 : ℝ) zz27 zz31 zz277 sx); let zz299 := (Real.exp (p.X ^ 2) : ℝ); let zz300 := (@Rules.L false zz299); let zz0 := (Real.exp (p.X ^ 3) : ℝ); let zz913 := (|↑(shift t (some ℓ))| + |(j.1.val : ℝ)| : ℝ); let zz915 := ((j.1.val : ℝ) : ℝ); let zz375 := (zz172.2); let zz380 := ((@Rules.exp_false zz33).2); let zz387 := (@Rules.exp_false zz29); let zz1004 := (@Asym.realNLe zz913 zz0 aHx0); let zz886 := (zz387.1); let zz395 := (@Rules.L false (1 : ℝ)); let zz497 := (arithmetic25 zz36 zz375); let zz707 := (arithmetic15 zz22 zz36 zz173 zz223); let zz801 := (arithmetic17 zz19 zz36 zz173 zz156); let zz810 := (arithmetic16 zz21 zz19 zz801 zz230); let zz822 := (arithmetic14 zz24 zz22 zz21 zz707 zz810 zz219); let zz829 := (arithmetic13 zz26 zz24 zz822 zz206); let zz836 := (arithmetic12 zz28 zz26 zz829 zz272); let zz843 := (arithmetic12 zz32 zz28 zz836 zz278); let zz852 := (arithmetic214 zz34 zz32 zz843 zz186); let zz860 := (arithmetic213 zz395 zz36 zz34 (@RealTerm.eqLe zz395 (0 : ℝ) (@Rules.log_one_rule false)) zz497 zz852 zz163); let zz1018 := ((@Rules.nat_rules (j.1.val : ℕ)).1); let zz1105 := (arithmetic220 zz913 zz915 zz0 (|↑(shift t (some ℓ))| : ℝ) (|(j.1.val : ℝ)| : ℝ) zz1004 (@Rules.add_rule (|↑(shift t (some ℓ))| : ℝ) (|(j.1.val : ℝ)| : ℝ)) ((((((@Rules.abs_rules false zz915).2).2).2).1) zz1018) aHx2); let zz1112 := (arithmetic219 zz29 zz33 zz36 zz300 (@Rules.L false zz0) (@Rules.L false zz913) (@Rules.L false zz915) zz163 zz375 zz380 (zz387.2) (@liftLt false zz0 zz913 zz1004 zz886) (@RealTerm.notLe zz33 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz33 (18446744073709551616 * (1 : ℝ))) zz34 (zz395 + (64 * zz36)) (@Rules.compareLe false false false 0 64 zz33 (1 : ℝ) ((zz184.1) zz288)) zz860)) (@Rules.weak_le false zz915 zz299 hj zz1018 (@chainWW (0 : ℝ) zz33 zz300 ((@Rules.powEvenRules zz31 (2 : ℕ) (@Rules.powEven 1)).1) (@RealTerm.eqGe zz300 zz33 zz380))) (@Rules.compareLe false false false 0 1 zz913 zz915 (@chainWS (0 : ℝ) zz0 zz913 (@RealTerm.weaken (0 : ℝ) zz0 zz886) zz1004) zz1105)); exact (arithmetic217 zz36 zz19 zz34 zz32 (@Rules.L false zz29) zz26 zz24 zz22 zz21 zz28 zz156 zz163 zz173 zz186 ((zz195.2).1) zz206 zz219 zz223 zz230 zz272 zz278 (@Rules.compareLe false false false 0 1 zz29 zz33 ((zz195.1) zz288) zz1112)))))))
    refine ((p.tiny_reduce ℓ g).mul (Tiny.simple k (pow_nonneg p.X_pos.le _) bound)).mono ?_
    exact (Classical.byContradiction (fun aHx0 => (by let zz18 := (p.X ^ 10 : ℝ); let zz19 := (@Rules.L true zz18); let zz14 := (p.X ^ 3 : ℝ); let zz29 := (@Rules.L true (2 : ℝ)); let zz16 := (p.X : ℝ); let zz17 := (@Rules.L true zz16); let zz30 := (10 ^ 10 : ℝ); let zz31 := (@Rules.L true zz30); let zz27 := (@Rules.Scale.K true 10000000000 1); let zz25 := (@Rules.Scale.K true 2 1); let zz23 := (@Rules.Scale.K true 9765625 1); let zz21 := (@Rules.Scale.K true 5 1); let zz33 := ((p.s : ℝ) : ℝ); let zz34 := (@Rules.L true zz33); let zz148 := ((@Rules.npowLit true zz16 (10 : ℕ) rfl).2); let zz175 := (@Rules.one_rule); let zz184 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz188 := (arithmetic18 zz30 zz175 (@Rules.Scale.linear zz30 (1 : ℝ) false 10000000000 0 zz184)); let zz190 := (@chainSW (0 : ℝ) zz30 zz33 zz188 p.s_lo); let zz192 := (@chainSW (0 : ℝ) zz33 zz16 zz190 sx); let zz193 := ((zz148.1) zz192); let zz204 := ((p.s : ℝ) + p.X ^ 2 + p.X ^ 3 : ℝ); let zz203 := ((p.s : ℝ) + p.X ^ 2 : ℝ); let zz202 := (p.X ^ 2 : ℝ); let zz302 := (@Rules.L true zz202); let zz303 := (@Rules.L true (1 : ℝ)); let zz309 := ((@Rules.npowLit true zz16 (2 : ℕ) rfl).2); let zz311 := ((zz309.1) zz192); let zz372 := (@Rules.Scale.linear zz29 (1 : ℝ) false 1 0 (@Rules.Scale.logTwo)); let zz548 := (@Rules.Scale.K2 true); let zz644 := ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1); let zz647 := (arithmetic229 zz21 zz29 (@RealTerm.eqGe zz29 (1 : ℝ) zz372) zz644); let zz654 := (@Rules.Scale.Kpower true 9765625 10 5 rfl); let zz658 := (arithmetic228 zz23 zz21 zz647 zz654); let zz667 := (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 rfl rfl); let zz672 := (arithmetic227 zz27 zz25 zz23 (@chainWW (1 : ℝ) zz29 zz25 (@RealTerm.eqGe zz29 (1 : ℝ) zz372) (@RealTerm.eqGe zz25 zz29 zz548)) zz658 zz667); let zz676 := (@Rules.Scale.liftUnit true zz30 false 10000000000 1 zz184); let zz680 := (arithmetic226 zz31 zz27 zz672 zz676); let zz684 := (@liftLe true zz30 zz33 p.s_lo zz188); let zz688 := (arithmetic225 zz34 zz31 zz680 zz684); let zz692 := (@liftLe true zz33 zz16 sx zz190); let zz696 := (arithmetic225 zz17 zz34 zz688 zz692); let zz704 := ((zz309.2).1); let zz708 := (arithmetic224 zz302 zz17 zz696 zz704); let zz715 := (arithmetic223 zz303 zz29 zz302 (@RealTerm.eqLe zz303 (0 : ℝ) (@Rules.log_one_rule true)) (@RealTerm.eqLe zz29 (1 : ℝ) zz372) zz708 zz175); let zz850 := ((zz148.2).1); let zz900 := (arithmetic230 zz302 zz29 zz19 zz17 zz31 zz27 zz25 zz23 zz21 zz34 zz175 zz372 zz850 zz704 zz676 zz667 zz548 zz654 zz644 zz684 zz692); let zz1056 := (arithmetic231 zz34 zz302 zz29 zz17 zz31 zz27 zz25 zz23 zz21 zz175 zz372 zz704 zz676 zz667 zz548 zz654 zz644 zz684 zz692); let zz1064 := (arithmetic222 zz18 zz14 zz204 zz203 zz33 zz202 zz175 (@Asym.realNLe zz204 zz18 aHx0) (@Rules.add_rule zz203 zz14) (@Rules.add_rule zz33 zz202) (@RealTerm.notLe zz202 (18446744073709551616 * (1 : ℝ)) (@revLe (@RealTerm.le zz202 (18446744073709551616 * (1 : ℝ))) zz302 (zz303 + (64 * zz29)) (@Rules.compareLe true false false 0 64 zz202 (1 : ℝ) zz311) zz715)) (@RealTerm.notLe zz18 (4 * zz202) (@revLe (@RealTerm.le zz18 (4 * zz202)) zz19 (zz302 + (2 * zz29)) (@Rules.compareLe true false false 0 2 zz18 zz202 zz193) zz900)) (@RealTerm.notLe zz202 zz33 (@revLe (@RealTerm.le zz202 zz33) zz302 zz34 (@Rules.compareLe true false false 0 0 zz202 zz33 zz311) zz1056))); exact (arithmetic221 zz19 (@Rules.L true zz14) zz29 zz17 zz31 zz27 zz25 zz23 zz21 zz34 (@Rules.compareLe true false false 0 2 zz18 zz14 zz193 zz1064) zz175 zz372 zz850 ((((@Rules.npowLit true zz16 (3 : ℕ) rfl).2).2).1) zz676 zz667 zz548 zz654 zz644 zz684 zz692))))
  · simp only [node, shift, rep, map_mul, reduceHom_reduce, reduceHom_simple, Int.cast_add,
      ZMod.intCast_mod]

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A


set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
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

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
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
      simp only [← spow_eq p.X 570, ← spow_eq p.X 600, ← spow_eq p.X 200]
      exact (Classical.byContradiction (fun aHx0 => (@splitGuard ((p.q : ℝ) * spow p.X 200 : ℝ) (0 : ℝ) (fun aHx1 => (by let zz5 := ((p.q : ℝ) * spow p.X 570 : ℝ); let zz0 := ((p.q : ℝ) * spow p.X 200 : ℝ); let zz24 := ((p.q : ℝ) * spow p.X 570 + (p.q : ℝ) * spow p.X 200 : ℝ); let zz60 := ((p.q : ℝ) * spow p.X 600 : ℝ); let zz59 := ((p.q : ℝ) * spow p.X 200 + ((p.q : ℝ) * spow p.X 570 + (p.q : ℝ) * spow p.X 200) : ℝ); let zz98 := ((p.q : ℝ) : ℝ); let zz104 := (((((@Rules.mul_rules true zz98 (spow p.X 570 : ℝ)).2).2).2).2); let zz108 := ((@Rules.nat_rules (p.q : ℕ)).1); let zz110 := (p.X : ℝ); let zz115 := ((@seven zz110 (570 : ℕ) (@Rules.powEven 285)).1); let zz135 := (@Rules.add_rule zz5 zz0); let zz156 := (arithmetic233 zz24 zz5 zz60 zz59 zz0 (((zz104.1) zz108) zz115) (@Asym.realNLe zz59 zz60 aHx0) (@Rules.add_rule zz0 zz24) zz135 ((((((((@Rules.mul_rules true zz98 (spow p.X 600 : ℝ)).2).2).2).2).1) zz108) ((@seven zz110 (600 : ℕ) (@Rules.powEven 300)).1))); let zz165 := (arithmetic232 zz5 zz0 zz24 aHx1 zz156 zz135); let zz173 := (spow p.X 200 : ℝ); let zz182 := ((p.s : ℝ) : ℝ); let zz183 := (10 ^ 10 : ℝ); let zz225 := (arithmetic18 zz183 (@Rules.one_rule) (@Rules.Scale.linear zz183 (1 : ℝ) false 10000000000 0 (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)))); exact (arithmetic205 zz5 zz165 (((((zz104.2).2).1) (@RealTerm.notLt (0 : ℝ) zz98 (@revLt (@RealTerm.lt (0 : ℝ) zz98) (0 : ℝ) zz0 (@skipGuard (@RealTerm.lt (0 : ℝ) zz98) (@RealTerm.lt (0 : ℝ) zz173) (@RealTerm.lt (0 : ℝ) zz0) ((@Rules.mul_rules true zz98 zz173).1) ((((@slit true zz110 (200 : ℕ) rfl).2).1) (@chainSW (0 : ℝ) zz182 zz110 (@chainSW (0 : ℝ) zz183 zz182 zz225 p.s_lo) (LE.le.trans (Params.s_le_k p) (Params.k_le_X p))))) aHx1))) zz115)))) (fun aHx2 => (by let zz60 := ((p.q : ℝ) * spow p.X 600 : ℝ); let zz269 := (@Rules.L true zz60); let zz0 := ((p.q : ℝ) * spow p.X 200 : ℝ); let zz271 := (@Rules.L true (2 : ℝ)); let zz138 := (spow p.X 600 : ℝ); let zz267 := (@Rules.L true zz138); let zz110 := (p.X : ℝ); let zz266 := (@Rules.L true zz110); let zz173 := (spow p.X 200 : ℝ); let zz183 := (10 ^ 10 : ℝ); let zz263 := (@Rules.L true zz183); let zz261 := (@Rules.Scale.K true 10000000000 1); let zz260 := (@Rules.Scale.K true 2 1); let zz258 := (@Rules.Scale.K true 9765625 1); let zz256 := (@Rules.Scale.K true 5 1); let zz182 := ((p.s : ℝ) : ℝ); let zz262 := (@Rules.L true zz182); let zz98 := ((p.q : ℝ) : ℝ); let zz268 := (@Rules.L true zz98); let zz139 := (@Rules.mul_rules true zz98 zz138); let zz411 := (((((((@Rules.mul_rules true zz98 zz173).2).2).2).2).2).2); let zz178 := (200 : ℕ); let zz423 := ((@slit true zz110 (600 : ℕ) rfl).2); let zz210 := (@Rules.one_rule); let zz221 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz225 := (arithmetic18 zz183 zz210 (@Rules.Scale.linear zz183 (1 : ℝ) false 10000000000 0 zz221)); let zz227 := (@chainSW (0 : ℝ) zz183 zz182 zz225 p.s_lo); let zz228 := (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)); let zz229 := (@chainSW (0 : ℝ) zz182 zz110 zz227 zz228); let zz426 := (((zz139.1) (@RealTerm.notLe zz98 (0 : ℝ) (@revLe (@RealTerm.le zz98 (0 : ℝ)) zz0 (0 : ℝ) (@skipGuard (@RealTerm.le zz98 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz173) (@RealTerm.le zz0 (0 : ℝ)) (zz411.1) ((@seven zz110 zz178 (@Rules.powEven 100)).1)) aHx2))) ((zz423.1) zz229)); let zz59 := ((p.q : ℝ) * spow p.X 200 + ((p.q : ℝ) * spow p.X 570 + (p.q : ℝ) * spow p.X 200) : ℝ); let zz24 := ((p.q : ℝ) * spow p.X 570 + (p.q : ℝ) * spow p.X 200 : ℝ); let zz5 := ((p.q : ℝ) * spow p.X 570 : ℝ); let zz494 := (@Rules.L true zz5); let zz99 := (spow p.X 570 : ℝ); let zz643 := (@Rules.Scale.linear zz271 (1 : ℝ) false 1 0 (@Rules.Scale.logTwo)); let zz651 := ((zz423.2).1); let zz661 := ((@slit true zz110 (570 : ℕ) rfl).2); let zz668 := (@Rules.Scale.liftUnit true zz183 false 10000000000 1 zz221); let zz678 := (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 rfl rfl); let zz686 := (@Rules.Scale.K2 true); let zz693 := (@Rules.Scale.Kpower true 9765625 10 5 rfl); let zz703 := ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1); let zz710 := (@liftLe true zz183 zz182 p.s_lo zz225); let zz714 := (@liftLe true zz182 zz110 zz228 zz227); let zz730 := ((((((((((((zz139.2).2).2).2).2).2).2).2).2).2).1) zz426); let zz100 := (@Rules.mul_rules true zz98 zz99); let zz755 := (arithmetic236 zz494 zz271 zz269 zz267 zz266 (@Rules.L true zz99) zz263 zz261 zz260 zz258 zz256 zz262 zz268 zz210 zz643 zz651 ((zz661.2).1) zz668 zz678 zz686 zz693 zz703 zz710 zz714 zz730 ((((((((((((zz100.2).2).2).2).2).2).2).2).2).2).1) (((zz100.1) (@RealTerm.notLe zz98 (0 : ℝ) (@revLe (@RealTerm.le zz98 (0 : ℝ)) zz0 (0 : ℝ) (@skipGuard (@RealTerm.le zz98 (0 : ℝ)) (@RealTerm.le (0 : ℝ) zz173) (@RealTerm.le zz0 (0 : ℝ)) (zz411.1) ((@seven zz110 zz178 (@Rules.powEven 100)).1)) aHx2))) ((zz661.1) zz229)))); let zz761 := (arithmetic235 zz60 zz0 zz59 zz24 zz5 (@Asym.realNLe zz59 zz60 aHx0) (@Rules.add_rule zz0 zz24) (@Rules.add_rule zz5 zz0) (@RealTerm.notLe zz60 (2 * zz5) (@revLe (@RealTerm.le zz60 (2 * zz5)) zz269 (zz494 + (1 * zz271)) (@Rules.compareLe true false false 0 1 zz60 zz5 zz426) zz755))); exact (arithmetic234 zz269 (@Rules.L true zz0) zz271 zz267 zz266 (@Rules.L true zz173) zz263 zz261 zz260 zz258 zz256 zz262 zz268 (@Rules.compareLe true false false 0 2 zz60 zz0 zz426 zz761) zz210 zz643 zz651 ((((@slit true zz110 zz178 rfl).2).2).1) zz668 zz678 zz686 zz693 zz703 zz710 zz714 ((((((zz411.2).2).2).2).1) aHx2) zz730))))))
  ·
    rw [add_left_comm]
    gcongr
    exact (Classical.byContradiction (fun aHx0 => (by let zz39 := (@Rules.L true (2 : ℝ)); let zz36 := ((p.X ^ 40)⁻¹ : ℝ); let zz34 := (p.X ^ 40 : ℝ); let zz32 := (p.X : ℝ); let zz30 := ((p.X ^ 50)⁻¹ : ℝ); let zz28 := (p.X ^ 50 : ℝ); let zz26 := (10 ^ 10 : ℝ); let zz24 := ((p.s : ℝ) : ℝ); let zz177 := (@Rules.one_rule); let zz192 := (@Rules.inv_rules true zz34); let zz202 := ((@Rules.npowLit true zz32 (40 : ℕ) rfl).2); let zz234 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz297 := (arithmetic18 zz26 zz177 (@Rules.Scale.linear zz26 (1 : ℝ) false 10000000000 0 zz234)); let zz303 := (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)); let zz304 := (@chainSW (0 : ℝ) zz26 zz24 zz297 p.s_lo); let zz328 := (1 * (p.X ^ 40)⁻¹ : ℝ); let zz327 := (1 / p.X ^ 50 + 1 / p.X ^ 50 : ℝ); let zz326 := (1 * (p.X ^ 50)⁻¹ : ℝ); let zz374 := (@Rules.Scale.one); let zz383 := (1 / p.X ^ 50 : ℝ); let zz394 := (arithmetic238 zz36 zz30 zz328 zz327 zz326 (@Asym.realNLe zz327 (1 / p.X ^ 40 : ℝ) aHx0) (@Rules.Scale.linear zz328 zz36 false 1 0 (@Rules.Scale.left (1 : ℝ) zz36 false 1 1 zz374)) (@Rules.add_rule zz383 zz383) (@Rules.Scale.linear zz326 zz30 false 1 0 (@Rules.Scale.left (1 : ℝ) zz30 false 1 1 zz374))); exact (arithmetic237 zz39 (@Rules.Scale.K true 5 1) (@Rules.L true zz36) (@Rules.L true zz34) (@Rules.L true zz32) (@Rules.L true zz30) (@Rules.L true zz28) (@Rules.L true zz26) (@Rules.Scale.K true 10000000000 1) (@Rules.Scale.K true 2 1) (@Rules.Scale.K true 9765625 1) (@Rules.L true zz24) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1) zz177 (@Rules.Scale.linear zz39 (1 : ℝ) false 1 0 (@Rules.Scale.logTwo)) (zz192.1) ((zz202.2).1) ((@Rules.inv_rules true zz28).1) ((((@Rules.npowLit true zz32 (50 : ℕ) rfl).2).2).1) (@Rules.Scale.liftUnit true zz26 false 10000000000 1 zz234) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 rfl) (@liftLe true zz26 zz24 p.s_lo zz297) (@liftLe true zz24 zz32 zz303 zz304) (@Rules.compareLe true false false 0 1 zz36 zz30 (((zz192.2).1) ((zz202.1) (@chainSW (0 : ℝ) zz24 zz32 zz304 zz303))) zz394)))))

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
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

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
theorem canMove : CanMove p b.routing := by
  intro σ hσ hσ'
  have hs : 2 ≤ p.s := by exact_mod_cast (le_trans (by norm_num) p.s_lo : (2 : ℝ) ≤ p.s)
  have ha : 0 < p.σ.a ∧ p.σ.a ≤ 1 / 4 := by
    change 0 < 1 / (p.s : ℝ) ^ 7 ∧ 1 / (p.s : ℝ) ^ 7 ≤ 1 / 4
    constructor
    · exact (Classical.byContradiction (fun aHx0 => (by let zz4 := ((p.s : ℝ) : ℝ); let zz33 := (10 ^ 10 : ℝ); let zz53 := ((p.s : ℝ) ^ 7 : ℝ); let zz60 := (((p.s : ℝ) ^ 7)⁻¹ : ℝ); let zz64 := (1 * ((p.s : ℝ) ^ 7)⁻¹ : ℝ); exact (arithmetic239 zz4 (@chainWW (10000000000 * (1 : ℝ)) zz33 zz4 (@RealTerm.eqGe zz33 (10000000000 * (1 : ℝ)) (@Rules.Scale.linear zz33 (1 : ℝ) false 10000000000 0 (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)))) p.s_lo) (@Rules.one_rule) (@RealTerm.notLt (0 : ℝ) zz4 (@revLt (@RealTerm.lt (0 : ℝ) zz4) (0 : ℝ) zz53 (((@Rules.npowLit true zz4 (7 : ℕ) rfl).2).1) (@RealTerm.notLt (0 : ℝ) zz53 (@revLt (@RealTerm.lt (0 : ℝ) zz53) (0 : ℝ) zz60 (((@Rules.inv_rules true zz53).2).1) (@chainWW zz60 zz64 (0 : ℝ) (@RealTerm.eqGe zz64 zz60 (@Rules.Scale.linear zz64 zz60 false 1 0 (@Rules.Scale.left (1 : ℝ) zz60 false 1 1 (@Rules.Scale.one)))) (@Asym.realNLt (0 : ℝ) (1 / (p.s : ℝ) ^ 7 : ℝ) aHx0))))))))))
    · exact (Classical.byContradiction (fun aHx0 => (by let zz6 := ((p.s : ℝ) : ℝ); let zz7 := (@Rules.L true zz6); let zz8 := ((p.s : ℝ) ^ 7 : ℝ); let zz9 := (@Rules.L true zz8); let zz62 := (10 ^ 10 : ℝ); let zz63 := (@Rules.L true zz62); let zz97 := (@Rules.Scale.K true 10000000000 1); let zz126 := (@Rules.Scale.K true 2 1); let zz125 := (@Rules.Scale.K true 9765625 1); let zz169 := (@Rules.L true (2 : ℝ)); let zz171 := (@Rules.Scale.linear zz169 (1 : ℝ) false 1 0 (@Rules.Scale.logTwo)); let zz173 := (@Rules.Scale.K2 true); let zz188 := (@Rules.Scale.K true 5 1); let zz278 := (arithmetic229 zz188 zz169 (@RealTerm.eqGe zz169 (1 : ℝ) zz171) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)); let zz289 := (arithmetic228 zz125 zz188 zz278 (@Rules.Scale.Kpower true 9765625 10 5 rfl)); let zz303 := (arithmetic227 zz97 zz126 zz125 (@chainWW (1 : ℝ) zz169 zz126 (@RealTerm.eqGe zz169 (1 : ℝ) zz171) (@RealTerm.eqGe zz126 zz169 zz173)) zz289 (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 rfl rfl)); let zz310 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz315 := (arithmetic226 zz63 zz97 zz303 (@Rules.Scale.liftUnit true zz62 false 10000000000 1 zz310)); let zz345 := (@Rules.one_rule); let zz355 := (arithmetic18 zz62 zz345 (@Rules.Scale.linear zz62 (1 : ℝ) false 10000000000 0 zz310)); let zz360 := (arithmetic225 zz7 zz63 zz315 (@liftLe true zz62 zz6 p.s_lo zz355)); let zz371 := (((p.s : ℝ) ^ 7)⁻¹ : ℝ); let zz372 := (@Rules.L true zz371); let zz400 := (1 * ((p.s : ℝ) ^ 7)⁻¹ : ℝ); let zz401 := (@Rules.L true zz400); let zz402 := (1 * 4⁻¹ : ℝ); let zz403 := (@Rules.L true zz402); let zz405 := (@Rules.Scale.K true 1 4); let zz406 := (@Rules.Scale.K true 4 1); let zz464 := (arithmetic243 zz406 zz126 (@chainWW zz126 zz169 (1 : ℝ) (@RealTerm.eqLe zz126 zz169 zz173) (@RealTerm.eqLe zz169 (1 : ℝ) zz171)) (@Rules.Scale.Kpower true 4 2 2 rfl)); let zz473 := (arithmetic242 zz405 zz406 zz464 (@Rules.Scale.Kinv true 4)); let zz475 := (@Rules.Scale.one); let zz479 := (@Rules.Scale.mul (1 : ℝ) (4⁻¹ : ℝ) false 1 1 false 1 4 zz475 (@Rules.Scale.inv (4 : ℝ) false 4 1 (@Rules.Scale.nat 4))); let zz512 := (arithmetic204 zz402 zz345 (@Rules.Scale.linear zz402 (1 : ℝ) false 1 3 zz479)); let zz528 := (arithmetic241 zz9 zz372 (@chainSW (-(2 * (1 : ℝ))) zz401 zz372 (@chainWS (-(2 * (1 : ℝ))) zz403 zz401 (@chainWW (-(2 * (1 : ℝ))) zz405 zz403 zz473 (@RealTerm.eqGe zz403 zz405 (@Rules.Scale.liftUnit true zz402 false 1 4 zz479))) (@liftLt true zz402 zz400 (@Asym.realNLe (1 / (p.s : ℝ) ^ 7 : ℝ) (1 / 4 : ℝ) aHx0) zz512)) (@RealTerm.eqLe zz401 zz372 (@Rules.compareEq true zz400 zz371 (@Rules.Scale.linear zz400 zz371 false 1 0 (@Rules.Scale.left (1 : ℝ) zz371 false 1 1 zz475))))) ((@Rules.inv_rules true zz8).1)); exact (arithmetic240 zz7 zz9 zz360 zz528 zz345 ((((@Rules.npowLit true zz6 (7 : ℕ) rfl).2).2).1)))))
  have hq : (p.s : ℝ) ^ 3 ≤ σ * p.q := by
    rw [← spow_eq p.X 510] at hσ
    exact (Classical.byContradiction (fun aHx0 => (by let zz42 := (σ * (p.q : ℝ) : ℝ); let zz36 := ((p.s : ℝ) ^ 3 : ℝ); let zz48 := (p.H : ℝ); let zz46 := (spow p.X 1000 : ℝ); let zz53 := (@Rules.L true (2 : ℝ)); let zz50 := (p.H ^ 3 : ℝ); let zz44 := (p.X : ℝ); let zz26 := (1 * (spow p.X 510)⁻¹ : ℝ); let zz32 := ((spow p.X 510)⁻¹ : ℝ); let zz34 := ((p.s : ℝ) : ℝ); let zz30 := (spow p.X 510 : ℝ); let zz28 := (10 ^ 10 : ℝ); let zz38 := ((p.q : ℝ) : ℝ); let zz224 := (@Rules.mul_rules true (σ : ℝ) zz38); let zz227 := (@Rules.inv_rules true zz30); let zz233 := ((@slit true zz44 (510 : ℕ) rfl).2); let zz259 := (@Rules.one_rule); let zz269 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz273 := (arithmetic18 zz28 zz259 (@Rules.Scale.linear zz28 (1 : ℝ) false 10000000000 0 zz269)); let zz275 := (@chainSW (0 : ℝ) zz28 zz34 zz273 p.s_lo); let zz276 := (LE.le.trans (Params.s_le_k p) (Params.k_le_X p)); let zz277 := (@chainSW (0 : ℝ) zz34 zz44 zz275 zz276); let zz282 := (@Rules.Scale.linear zz26 zz32 false 1 0 (@Rules.Scale.left (1 : ℝ) zz32 false 1 1 (@Rules.Scale.one))); let zz284 := (@chainSW (0 : ℝ) zz32 zz26 (((zz227.2).1) ((zz233.1) zz277)) (@RealTerm.eqGe zz26 zz32 zz282)); let zz290 := ((@Rules.npowLit true zz48 (3 : ℕ) rfl).2); let zz294 := ((@slit true zz44 (1000 : ℕ) rfl).2); let zz300 := ((zz290.1) (@chainSW (0 : ℝ) zz46 zz48 ((zz294.1) zz277) (@RealTerm.eqGe zz48 zz46 (p.H_eq.trans (spow_eq p.X 1000).symm)))); let zz303 := (((zz224.1) (@chainSW (0 : ℝ) zz26 (σ : ℝ) zz284 hσ)) (@chainSW (0 : ℝ) zz50 zz38 zz300 p.q_lo)); exact (arithmetic244 (@Rules.L true zz42) (@Rules.L true zz36) (@Rules.L true zz48) (@Rules.L true zz46) zz53 (@Rules.L true zz50) (@Rules.L true zz44) (@Rules.L true zz26) (@Rules.L true zz32) (@Rules.L true zz34) (@Rules.L true zz30) (@Rules.L true zz28) (@Rules.Scale.K true 10000000000 1) (@Rules.Scale.K true 2 1) (@Rules.Scale.K true 9765625 1) (@Rules.Scale.K true 5 1) (@Rules.L true zz38) (@Rules.L true (σ : ℝ)) (@liftLt true zz42 zz36 (@Asym.realNLe zz36 zz42 aHx0) zz303) zz259 (@Rules.compareEq true zz48 zz46 (p.H_eq.trans (spow_eq p.X 1000).symm)) (@Rules.Scale.linear zz53 (1 : ℝ) false 1 0 (@Rules.Scale.logTwo)) ((zz290.2).1) ((zz294.2).1) (@Rules.compareEq true zz26 zz32 zz282) ((((@Rules.npowLit true zz34 (3 : ℕ) rfl).2).2).1) (zz227.1) ((zz233.2).1) (@Rules.Scale.liftUnit true zz28 false 10000000000 1 zz269) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 rfl) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1) (@liftLe true zz28 zz34 p.s_lo zz273) (@liftLe true zz34 zz44 zz276 zz275) (@liftLe true zz50 zz38 p.q_lo zz300) (@liftLe true zz26 (σ : ℝ) hσ zz284) ((((((((((((zz224.2).2).2).2).2).2).2).2).2).2).1) zz303)))))
  have hσ₀ := lt_of_lt_of_le (one_div_pos.mpr (pow_pos p.X_pos _)) hσ
  obtain ⟨m, ν, mp, νp, hm, fit⟩ := choose_parameters hs ha.1 ha.2 hσ₀ hσ' hq
  exact ⟨m, ν, mp, νp, hm, fit.many, b.move str fit (affordable hσ hm fit.many)⟩

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.BoxExpansion
section


namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Expansion Real

variable (p : Params)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma s_big : 1000 ≤ p.s := by
  have h : (1000 : ℝ) ≤ p.s := le_trans (by norm_num) p.s_lo
  exact_mod_cast h

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma X_big : 10 ≤ p.X :=
  (le_trans (by norm_num) p.s_lo).trans (p.s_le_k.trans p.k_le_X)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma s_fourth : (p.s : ℝ) ^ 4 ≤ p.X :=
  (pow_le_pow_right₀ p.one_le_s (by decide : 4 ≤ 300)).trans (p.s_pow.trans p.k_le_X)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma exp_control {C : ℝ} (h : C ≤ (p.s : ℝ) ^ 300) : exp C ≤ p.X :=
  (exp_le_exp.mpr h).trans (p.k_lo.trans p.k_le_X)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma grid_mono {A : ℝ} (h : 1 ≤ A) : Monotone (level p.s A) :=
  fun _ _ he =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) he)
      (zero_le_one.trans h)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma step_count {A : ℝ} (j : ℕ)
    (hA : 1 ≤ A) (hj : level p.s A j ≤ p.H) :
    (j : ℝ) ≤ p.X ^ 2 := by
  have hs2 : (p.s : ℝ) ^ 2 ≤ p.X :=
    (pow_le_pow_right₀ p.one_le_s (by decide)).trans (s_fourth p)
  have hden : 8 * (p.s : ℝ) + 1 ≤ p.X := by
    refine le_trans ?_ hs2
    nlinarith only [p.s_lo]
  have hr : 1 / p.X ≤ log (1 + 1 / (8 * p.s)) := calc
    _ ≤ 1 / (8 * (p.s : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hden
    _ = 1 - (1 + 1 / (8 * (p.s : ℝ)))⁻¹ := by
      have := p.s_pos
      field_simp
      ring
    _ ≤ _ := one_sub_inv_le_log_of_pos (by positivity)
  rw [sq, ← div_le_iff₀ p.X_pos]
  calc
    _ ≤ log ((1 + 1 / (8 * (p.s : ℝ))) ^ j) := by
      rw [log_pow, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ log p.H := log_le_log (by positivity)
      ((le_mul_of_one_le_right (by positivity) hA).trans hj)
    _ ≤ _ := p.log_H

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma box_size {C : ℝ} (hc : (p.s : ℝ) ^ 4 ≤ C) (hC : C ≤ p.H) :
    log (Fintype.card (Box p.s C)) ≤ p.X * p.H := by
  have : 4 * (p.s : ℝ) ^ 3 ≤ p.X := by
    refine le_trans ?_ (s_fourth p)
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (by positivity)
  exact (boxTheorems.log_card (s_big p) hc).trans
    (mul_le_mul this hC ((by positivity : (0 : ℝ) ≤ (p.s : ℝ) ^ 4).trans hc) p.X_pos.le)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma allowance {A d : ℝ} (hA : A ≤ (p.s : ℝ) ^ 300) (hd : 1 ≤ d) :
    1 / p.X ≤ exp (-A / d) := by
  have : A / d ≤ (p.s : ℝ) ^ 300 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hd)]
    exact hA.trans (le_mul_of_one_le_right (by positivity) hd)
  rw [neg_div, exp_neg, one_div]
  exact (inv_le_inv₀ p.X_pos (exp_pos _)).mpr (exp_control p this)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma sigma_floor {A C B : ℝ}
    (hA : A ≤ (p.s : ℝ) ^ 300) (hc : 1 ≤ C) (hb : 0 < B) (hB : B ≤ p.H) :
    1 / p.X ^ 510 ≤ strip p.s A * √(C / B) := by
  have hs : 1 / p.X ≤ strip p.s A := allowance p hA (by linarith only [p.s_lo])
  have hX := p.one_le_X
  have ht : 1 / p.X ^ 500 ≤ √(C / B) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, one_pow, ← pow_mul, show 500 * 2 = 1000 from rfl, ← p.H_eq]
    exact div_le_div₀ (zero_le_one.trans hc) hc hb hB
  calc
    _ ≤ 1 / p.X ^ 501 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hX (by decide))
    _ = (1 / p.X) * (1 / p.X ^ 500) := by rw [pow_succ' _ 500, one_div_mul_one_div]
    _ ≤ _ := mul_le_mul hs ht (by positivity) (exp_pos _).le

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma step_size {C C' : ℝ}
    (hc : (p.s : ℝ) ^ 4 ≤ C) (h : C ≤ C') (hC : C' ≤ p.H)
    {m ν : ℕ} (mp : 0 < m) (νp : 0 < ν)
    (hm : (m : ℝ) ≤ exp (C / 4)) (hν : (ν : ℝ) ≤ p.q) :
    log (Fintype.card (Box p.s C' × Box p.s C × Fin m × Fin ν)) ≤ p.X ^ 2 * p.H := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hn : log ν ≤ 4 * p.H := calc
    _ ≤ log (p.H ^ 4) := log_le_log (by positivity) (hν.trans p.q_hi)
    _ ≤ _ := by
      rw [log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_self p.H_pos.le) (by norm_num)
  have hmin : 10 * p.H ≤ p.X * p.H :=
    mul_le_mul_of_nonneg_right (X_big p) p.H_pos.le
  have hp := p.H_pos.le
  calc
    _ ≤ p.X * p.H + (p.X * p.H + (C / 4 + 4 * p.H)) := by
      rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      exact add_le_add (box_size p (hc.trans h) hC)
        (add_le_add (box_size p hc (h.trans hC))
          (add_le_add ((log_le_iff_le_exp (by positivity)).mpr hm) hn))
    _ ≤ 10 * (p.X * p.H) := by linarith only [hmin, h, hC, hp]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (X_big p) (mul_nonneg p.X_pos.le hp)

variable {I : Type} {R : Routing (G p.s ℤ) (Option I → ℝ)}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma step (can : CanMove p R) {C C' σ h ℓ : ℝ}
    (next : C' = (1 + 1 / (8 * (p.s : ℝ))) * C) (hle : C ≤ C') (hC : C' ≤ p.H)
    (budget : Funded p.s p.σ.a C σ h ℓ) (floor : 1 / p.X ^ 510 ≤ σ) :
    ∃ D : ℕ, log D ≤ p.X ^ 2 * p.H ∧
      Routing.Shuttle R (fun g : Box p.s C => g.val) (fun g : Box p.s C' => g.val)
        (labelCost (p.q * h) (p.X * (p.q * p.X ^ 600))) (ℓ + p.X * (1 / p.X ^ 40)) D := by
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := can σ floor budget.small
  have : NeZero m := ⟨mp.ne'⟩
  have : NeZero ν := ⟨νp.ne'⟩
  have hm := nodes.trans budget.offsets
  have lines : Lines R (fun j : Fin m × Fin ν => (j.1.val : ℤ)) C
      (labelCost (charge C m ν) (p.q * p.X ^ 600))
      (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a + 1 / p.X ^ 40) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans hm
    · intro i g t ht
      have r := moves i g t
      simp only [simple_add, ← mul_assoc] at r
      apply R.mono r _ le_rfl
      rintro (_ | i')
      · rw [labelCost_none, labelCost_none, charge]
        gcongr
      · exact le_rfl
  have length := boxTheorems.wordLength_le (s_big p)
  have length' : (wordLength p.s : ℝ) ≤ p.X :=
    length.trans (exp_control p (pow_le_pow_right₀ p.one_le_s (by decide)))
  have hX := p.X_pos
  have sh := word_shuttle boxTheorems (s_big p) budget.scale next lines
  refine ⟨_, ?_, sh.mono ?_ ?_⟩
  · exact step_size p budget.scale hle hC mp νp hm
      (samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny))
  · rintro (_ | i)
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_none, labelCost_none]
      exact budget.height (by positivity) length
        (by positivity) (by positivity) (by positivity) nodes samples
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_some, labelCost_some]
      exact mul_le_mul_of_nonneg_right length' (by positivity)
  · have clean := budget.leakage (by positivity) length
    unfold fee at clean
    linear_combination clean + (1 / p.X ^ 40) * length'

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private lemma path (can : CanMove p R)
    {A : ℝ} (hA : (p.s : ℝ) ^ 4 ≤ A) (j : ℕ) (hj : level p.s A j ≤ p.H)
    {σ h ℓ : ℕ → ℝ}
    (budget : ∀ i < j, Funded p.s p.σ.a (level p.s A i) (σ i) (h i) (ℓ i))
    (floor : ∀ i < j, 1 / p.X ^ 510 ≤ σ i) :
    ∃ D : ℕ, log D ≤ (j + 1 : ℝ) * (p.X ^ 2 * p.H) ∧
      Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s (level p.s A j) => g.val)
        (labelCost (p.q * ∑ i ∈ Finset.range j, h i) (j * (p.X * (p.q * p.X ^ 600))))
        ((∑ i ∈ Finset.range j, ℓ i) + j * (p.X * (1 / p.X ^ 40))) D := by
  induction j with
  | zero =>
    rw [show level p.s A 0 = A from by simp [level]] at hj ⊢
    simp only [Nat.cast_zero, zero_add, zero_mul, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show labelCost (I := I) 0 0 = 0 by funext i; cases i <;> rfl]
    refine ⟨_, ?_, Routing.Shuttle.refl _ _⟩
    exact (box_size p hA hj).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ p.one_le_X (by decide)) p.H_pos.le)
  | succ j ih =>
    have hle := grid_mono p ((one_le_pow₀ p.one_le_s).trans hA) (Nat.le_succ j)
    obtain ⟨D, size, sh⟩ := ih (hle.trans hj)
      (fun i hi => budget i (Nat.lt_succ_of_lt hi))
      (fun i hi => floor i (Nat.lt_succ_of_lt hi))
    obtain ⟨D', size', sh'⟩ := step p can (level_succ p.s A j) hle hj
      (budget j (Nat.lt_succ_self _)) (floor j (Nat.lt_succ_self _))
    rw [Nat.cast_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨_, ?_, (sh.trans sh').mono ?_ ?_⟩
    · rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr sh.pos.ne')
        (Nat.cast_ne_zero.mpr sh'.pos.ne'), add_mul, one_mul]
      exact add_le_add size size'
    · rintro (_ | i)
      · rw [Pi.add_apply, labelCost_none, labelCost_none, labelCost_none, mul_add]
      · rw [Pi.add_apply, labelCost_some, labelCost_some, labelCost_some, add_mul, one_mul]
    · rw [add_mul, one_mul, add_add_add_comm]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
theorem expand (can : CanMove p R) : CanExpand p R := by
  intro A j B lo hi grid hj
  subst B
  rw [← p.H_eq] at hj
  have hs : 10 ^ 6 ≤ (p.s : ℝ) := le_trans (by norm_num) p.s_lo
  have ha : p.σ.a = 1 / (p.s : ℝ) ^ 7 := rfl
  obtain ⟨σ, h, ℓ, floor, budget, height, leak⟩ :=
    scheduled_with_lower_bound (L := A) hs (a := p.σ.a) (by rw [ha]; positivity)
      (le_self_pow₀ p.one_le_s (by decide : 7 ≠ 0)) (by rw [ha, one_div_one_div])
      (by rw [← pow_mul]; exact lo) j
  have low : (p.s : ℝ) ^ 4 ≤ A := (pow_le_pow_right₀ p.one_le_s (by decide)).trans lo
  have one : 1 ≤ A := (one_le_pow₀ p.one_le_s).trans low
  have high := hi.trans (pow_le_pow_right₀ p.one_le_s (by decide : 220 ≤ 300))
  have hlev (i : ℕ) : 1 ≤ level p.s A i := le_trans
    (by simpa [level] using one) (grid_mono p one (Nat.zero_le i))
  have count := step_count p j one hj
  obtain ⟨D, size, sh⟩ := path p can low j hj budget (fun i hi' =>
    (sigma_floor p high (hlev i) (zero_lt_one.trans_le (hlev j)) hj).trans (floor i hi'))
  have hX := p.one_le_X
  refine ⟨D, size.trans ?_, sh.mono ?_ ?_⟩
  · have hcount : (j + 1 : ℝ) ≤ p.X ^ 3 := calc
      _ ≤ 2 * p.X ^ 2 := by linarith only [count, one_le_pow₀ (n := 2) hX]
      _ ≤ _ := by
        rw [pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (X_big p)) (sq_nonneg _)
    rw [p.H_eq]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hX (by decide)
  · rintro (_ | i)
    · rw [labelCost_none, labelCost_none, mul_assoc]
      exact mul_le_mul_of_nonneg_left height (by positivity)
    · rw [labelCost_some, labelCost_some, mul_left_comm p.X (p.q : ℝ), mul_left_comm _ (p.q : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
      rw [← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ hX (by decide)
  · rw [two_mul]
    refine add_le_add leak (le_trans ?_ (allowance p high (by linarith only [p.s_lo])))
    refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
    rw [← mul_assoc, mul_one_div, ← pow_succ, div_le_div_iff₀ (by positivity) p.X_pos,
      one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hX (by decide)

end OAI.NumberTheory.ABC.Effective.Fold
end

-- OAI.NumberTheory.ABC.Effective.Fold.SimultaneousTransport
section


namespace OAI.NumberTheory.ABC.Effective.Fold

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    (by exact (Classical.byContradiction (fun aHx0 => (by let zz3 := (r.pad : ℝ); let zz19 := (p.X ^ 100 : ℝ); let zz32 := ((((((r.bounds.2).2).2).2).2).1); let zz35 := (@Asym.realNLe zz19 zz3 aHx0); let zz36 := (@chainWS (0 : ℝ) zz3 zz19 (@chainWW (0 : ℝ) zz19 zz3 ((@Rules.powEvenRules (p.X : ℝ) (100 : ℕ) (@Rules.powEven 50)).1) zz32) zz35); exact (arithmetic205 zz3 (@chainSW (0 : ℝ) zz19 zz3 zz36 zz32) (@RealTerm.notLt (0 : ℝ) zz3 (@revLt (@RealTerm.lt (0 : ℝ) zz3) (@Rules.L false zz3) (@Rules.L false zz19) (@liftLt false zz3 zz19 zz35) (@liftLe false zz19 zz3 zz32 zz36)))))))) (by exact (Classical.byContradiction (fun aHx0 => (by let zz23 := (r.pad : ℝ); let zz56 := (2 * p.X ^ 100 : ℝ); let zz53 := (Real.exp (spow p.s 300) : ℝ); let zz29 := (spow p.s 300 : ℝ); let zz47 := (Real.exp (spow p.k 10000) : ℝ); let zz27 := (spow p.k 10000 : ℝ); let zz33 := (p.X ^ 100 : ℝ); let zz39 := (p.X : ℝ); let zz31 := (p.X ^ 101 : ℝ); let zz35 := ((p.s : ℝ) : ℝ); let zz25 := ((p.k : ℝ) : ℝ); let zz37 := (10 ^ 10 : ℝ); let zz256 := (((((r.bounds.2).2).2).2).2); let zz262 := ((@Rules.npowLit false zz39 (100 : ℕ) rfl).2); let zz264 := (@Rules.exp_false zz27); let zz265 := (zz264.1); let zz266 := (boundsSafe p); let zz267 := (zz266.2); let zz269 := ((zz267.2).1); let zz270 := (@chainSW (0 : ℝ) zz47 zz39 zz265 zz269); let zz271 := ((zz262.1) zz270); let zz279 := (@Rules.one_rule); let zz295 := (@Rules.exp_false zz29); let zz321 := ((@Rules.npowLit false zz39 (101 : ℕ) rfl).2); let zz331 := (300 : ℕ); let zz342 := (10000 : ℕ); let zz373 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz431 := (arithmetic18 zz37 zz279 (@Rules.Scale.linear zz37 (1 : ℝ) false 10000000000 0 zz373)); exact (arithmetic245 (@Rules.L false zz23) (@Rules.L false zz56) (@Rules.L false (2 : ℝ)) (@Rules.L false zz53) zz29 (@Rules.L false zz47) zz27 (@Rules.L false zz33) (@Rules.L false zz39) (@Rules.L false zz31) (@Rules.L false zz29) (@Rules.L false zz35) (@Rules.L false zz27) (@Rules.L false zz25) (@Rules.Scale.K false 2 1) (@Rules.Scale.K false 5 1) (@Rules.L false zz37) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 9765625 1) (@liftLe false zz23 zz56 (zz256.2) (@chainSW (0 : ℝ) zz33 zz23 zz271 (zz256.1))) zz279 ((@Rules.log_two_false).1) (zz295.2) (zz264.2) ((zz262.2).1) ((zz321.2).1) ((((@slit false zz35 zz331 rfl).2).2).1) ((((@slit false zz25 zz342 rfl).2).2).1) (@Rules.Scale.K2 false) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@Rules.Scale.liftUnit false zz37 false 10000000000 1 zz373) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.Kpower false 9765625 10 5 rfl) (@liftLe false zz37 zz35 (zz266.1) zz431) (@liftLe false zz53 zz25 (zz267.1) (zz295.1)) (@liftLe false zz47 zz39 zz269 zz265) ((((@Rules.log_rules false zz29).2).1) ((@seven zz35 zz331 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz27).2).1) ((@seven zz25 zz342 (@Rules.powEven 5000)).1)) (@liftLt false zz31 zz23 (@Asym.realNLe zz23 zz31 aHx0) ((zz321.1) zz270)) (((@Rules.Scale.lift false zz56 zz33 false 2 1 (@Rules.Scale.left (2 : ℝ) zz33 false 2 1 (@Rules.Scale.nat 2)) rfl).1) zz271))))))
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.Effective.Fold
end
