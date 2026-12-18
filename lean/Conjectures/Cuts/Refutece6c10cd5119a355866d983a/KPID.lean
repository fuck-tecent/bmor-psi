import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KNorm

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Ideal
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem L6 : L^6= -3 := by apply inc_inj;simpa [map_ofNat] using ρ6
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Z2 : Z^2+Z+1=0 := by apply inc_inj;simpa using ζ2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Z3 : Z^3=1 := by apply inc_inj;simpa using ζ3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem G3 : G^3=3 := by apply inc_inj;simpa [map_ofNat] using θ3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem f_unit : IsUnit F := by
  have e : F*(4+3*G+2*G^2)=1 := by apply inc_inj;simpa [map_ofNat] using norm_f
  exact ⟨⟨F, _, e, (mul_comm ..).trans e⟩,rfl⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem twoO : p*q*r=2*F := by apply inc_inj;simpa [map_ofNat] using two

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma smallres (I : Ideal O) {n : ℕ} (pr : n.Prime) (e : absNorm I=n) :
    (∃ x : ZMod n, x^6= -3) ∧ (∃ y : ZMod n, y^2+y+1 = 0) := by
  have : Finite (O ⧸ I) := (absNorm_ne_zero_iff I).mp (by rw [e];exact pr.ne_zero)
  let _ := Fintype.ofFinite (O ⧸ I)
  have cnt : Fintype.card (O ⧸ I)=n := by rw [←Nat.card_eq_fintype_card, ←Ideal.absNorm_eq_natCard I];exact e
  let h := (ZMod.ringEquivOfPrime _ pr cnt).symm.toRingHom.comp (Ideal.Quotient.mk I)
  constructor
  · exact ⟨h L, by rw [←map_pow,L6,map_neg,map_ofNat]⟩
  · exact ⟨h Z, by rw [←map_pow,←map_add,←map_one h,←map_add,Z2,map_zero]⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma noTwo (I : Ideal O) : absNorm I ≠ 2 := by
  intro e
  exact (by decide : ¬∃ y : ZMod 2, y^2+y+1 = 0) (smallres I Nat.prime_two e).2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma max_small {I : Ideal O} (sm : absNorm I=3 ∨ absNorm I=4) : I.IsMaximal := by
  refine ⟨?_,?_⟩
  · intro h;rw [h,absNorm_top] at sm;omega
  intro J h
  obtain ⟨K,eq⟩ := Ideal.dvd_iff_le.mpr h.le
  have e := congrArg absNorm eq
  rw [map_mul] at e
  have l : absNorm J ≤ 4 := (Nat.le_of_dvd (show 0<absNorm I by omega) ⟨_,e⟩).trans (by omega)
  have b : absNorm K ≠ 1 := by
    intro hk
    rw [absNorm_eq_one_iff.mp hk,←Ideal.one_eq_top,mul_one] at eq
    exact h.ne eq
  have c := noTwo J
  apply absNorm_eq_one_iff.mp
  generalize absNorm J=j at *
  interval_cases j <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma prime_small {a : O} (hs : absNorm (sp a)=3 ∨ absNorm (sp a)=4) : Prime a := by
  have ha : a≠0 := by
    intro h;rw [sp,h,span_singleton_eq_bot.mpr rfl,absNorm_bot] at hs;omega
  exact (span_singleton_prime ha).mp (max_small hs).isPrime

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem primeL : Prime L := prime_small (.inl nL)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem primep : Prime p := prime_small (.inr np)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem primeq : Prime q := prime_small (.inr nq)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem primer : Prime r := prime_small (.inr nr)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma small_princ (I : Ideal O) (hi : I.IsPrime) (h0 : 0<absNorm I) (h : absNorm I<16) :
    Submodule.IsPrincipal I := by
  have goal {a : O} (ha : absNorm (sp a)=3 ∨ absNorm (sp a)=4)
      (hm : a∈I) : Submodule.IsPrincipal I :=
    ⟨⟨a,((max_small ha).eq_of_le hi.ne_top ((span_singleton_le_iff_mem I).mpr hm)).symm⟩⟩
  have j := absNorm_mem I
  by_cases m2 : 2∣absNorm I
  · have f2 : (2:O)∈I := by
      have ds : ∀ v : Fin 16, 0<v.val → 2∣v.val → v.val∣2^3*105 := by decide
      obtain ⟨n,e⟩ := ds ⟨_,h⟩ h0 m2
      have a := I.mul_mem_right (n:O) j
      rw [←Nat.cast_mul,←show 2^3*105=absNorm I*n from e,Nat.cast_mul,Nat.cast_pow] at a
      rcases hi.mem_or_mem a with b|b
      · simpa using hi.mem_of_pow_mem 3 b
      · have s := (show (2:ℤ)∣↑(absNorm I) by exact_mod_cast m2).trans (Ideal.absNorm_dvd_norm_of_mem b)
        rw [Algebra.norm_natCast,RingOfIntegers.rank,dim] at s
        norm_num at s
    have s : p*q*r ∈ I := by rw [twoO];exact I.mul_mem_right _ f2
    rcases hi.mem_or_mem s with g|g
    · rcases hi.mem_or_mem g with z|z
      · exact goal (.inr np) z
      · exact goal (.inr nq) z
    · exact goal (.inr nr) g
  by_cases m3 : 3∣absNorm I
  · have f3 : (3:O)∈I := by
      have ds : ∀ v : Fin 16, 0<v.val → 3∣v.val → v.val∣3^2*20 := by decide
      obtain ⟨n,e⟩ := ds ⟨_,h⟩ h0 m3
      have a := I.mul_mem_right (n:O) j
      rw [←Nat.cast_mul,←show 3^2*20=absNorm I*n from e,Nat.cast_mul,Nat.cast_pow] at a
      rcases hi.mem_or_mem a with b|b
      · simpa using hi.mem_of_pow_mem 2 b
      · have s := (show (3:ℤ)∣↑(absNorm I) by exact_mod_cast m3).trans (Ideal.absNorm_dvd_norm_of_mem b)
        rw [Algebra.norm_natCast,RingOfIntegers.rank,dim] at s
        norm_num at s
    exact goal (.inl nL) (hi.mem_of_pow_mem 6 (by rw [L6];exact I.neg_mem f3))
  have l : absNorm I≠1 := mt absNorm_eq_one_iff.mp hi.ne_top
  have alt : absNorm I=5 ∨ absNorm I=7 ∨ absNorm I=11 ∨ absNorm I=13 := by omega
  rcases alt with he|he|he|he
  · exact ((by decide : ¬∃ x : ZMod 5,x^6= -3) (smallres I (by decide) he).1).elim
  · exact ((by decide : ¬∃ x : ZMod 7,x^6= -3) (smallres I (by decide) he).1).elim
  · exact ((by decide : ¬∃ x : ZMod 11,x^6= -3) (smallres I (by decide) he).1).elim
  · exact ((by decide : ¬∃ x : ZMod 13,x^6= -3) (smallres I (by decide) he).1).elim

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
instance pid : IsPrincipalIdealRing O := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hb
  exact small_princ I hi (absNorm_pos_of_nonZeroDivisors I)
    (by exact_mod_cast hb.trans_lt minkowski)

end Next672.K6
end

end
