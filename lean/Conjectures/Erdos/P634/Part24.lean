import Mathlib
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Real.StarOrdered
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part18
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part23

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_24_01
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSR2a

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit)
open Erdos634.LemmaSElim (classSum regroup)
open Erdos634.LemmaSFC (fullPts dm_eq_iff)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.LemmaSIso (conductor_changeLevel_of_isPrimitive primChar_ne_zero)
open Erdos634.LemmaSL (exists_good_psi primChar_lift euler_sub)
open Erdos634.LemmaSR3 (setup3 top_equal small_cop kX_ne tau_eq_zero)
open Erdos634.LemmaSGprime (Sp tau lemmaG' Sp_mul tau_mul Sp_pp tau_pp)

section R2a
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem level_eq (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    {f : ℕ} [NeZero f] (hfm : f ∣ m) (hE2 : eulerPrimes m f ⊆ {2})
    (x y t : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (hβ : (y : ZMod (p ^ r)) = x)
    (ht : t ∈ univ.image a) (hpt : ¬ p ∣ t) (htx : t ≠ x) (hty : t ≠ y)
    (hfd : f ∣ dm m t) (hEul : eulerPrimes (dm m t) f = eulerPrimes m f)
    (hbt : (t / m.gcd t).Coprime m)
    (hTX : ((t / m.gcd t : ℕ) : ZMod (p ^ r)) = -(x : ZMod (p ^ r)))
    (hdie : ∀ w ∈ univ.image a, w ≠ x → w ≠ y → w ≠ t → False) :
    ∀ η₀ : DirichletCharacter ℂ f, η₀.IsPrimitive →
      ((classSum a e x : ℚ) : ℂ) * η₀ (x : ZMod f) + ((classSum a e y : ℚ) : ℂ) * η₀ (y : ZMod f)
        - η₀ (-1) * ((m.totient : ℂ) / ((dm m t).totient : ℂ)) * ((classSum a e t : ℚ) : ℂ) *
          η₀ ((t / m.gcd t : ℕ) : ZMod f) = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro η₀ hη₀
  set η : DirichletCharacter ℂ m := changeLevel hfm η₀
  have hηc : η.conductor = f := conductor_changeLevel_of_isPrimitive hfm hη₀
  set ε : ℂ := -η (-1)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases η.even_or_odd with h | h
    · right; simp only [ε, show η (-1) = 1 from h]
    · left; simp only [ε, show η (-1) = -1 from h, neg_neg]
  have hη2 : η (-1) * η (-1) = 1 := by
    rcases η.even_or_odd with h | h
    · rw [show η (-1) = 1 from h]; ring
    · rw [show η (-1) = -1 from h]; ring
  have hηm1 : η (-1) = η₀ (-1) := by simp only [η, Erdos634.LemmaSG2.changeLevel_neg_one]
  have hE' : eulerPrimes m η.conductor ⊆ {2} := by rw [hηc]; exact hE2
  obtain ⟨ψ, hψ, hψε, hEul0⟩ := exists_good_psi hp7 hr hε (Or.inl rfl) (eulerPrimes m η.conductor) hE'
    (fun ℓ => η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
  set Eul := ∏ ℓ ∈ eulerPrimes m η.conductor,
    (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
  have hodd : (chi ψ η).Odd := by
    show (chi ψ η) (-1) = -1
    rw [MulChar.coeToFun_mul, Pi.mul_apply,
      Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
      Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) η, hψε]
    simp only [ε]; linear_combination -hη2
  have hsum := hP (chi ψ η) hodd (by rw [conductor_chi hpm hψ η]; exact Nat.dvd_mul_right _ _)
  rw [regroup, sum_coe_sort (univ.image a)
    (fun w => ((classSum a e w : ℚ) : ℂ) * bracket (chi ψ η) w)] at hsum
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  have hsub : ({x, y, t} : Finset ℕ) ⊆ univ.image a := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hxf.1
    · exact hyf.1
    · exact ht
  rw [← sum_subset hsub (fun w hw hw' => by
    simp only [mem_insert, mem_singleton, not_or] at hw'
    exact (hdie w hw hw'.1 hw'.2.1 hw'.2.2).elim)] at hsum
  rw [sum_insert (by simp [hxy, htx.symm]), sum_insert (by simp [hty.symm]), sum_singleton] at hsum
  have hterm : ∀ s : ℕ, s ∈ fullPts p m a →
      bracket (chi ψ η) s = ψ (s : ZMod (p ^ r)) * η₀ (s : ZMod f) * Eul := by
    intro s hs
    have hsf := mem_filter.1 hs
    have hdm : dm m s = m := (dm_eq_iff s).2 hsf.2.2
    have hg : m.gcd s = 1 := Nat.coprime_comm.1 hsf.2.2
    rw [bracket_unit hpm hψ η s hsf.2.1, if_pos (by rw [hηc, hdm]; exact hfm), hg, Nat.div_one, hdm,
      primChar_lift hfm η₀ s hsf.2.2,
      div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne'),
      one_mul]
  have htt : bracket (chi ψ η) t = ((m.totient : ℂ) / ((dm m t).totient : ℂ)) *
      ψ ((t / m.gcd t : ℕ) : ZMod (p ^ r)) * η₀ ((t / m.gcd t : ℕ) : ZMod f) * Eul := by
    have hEul' : eulerPrimes (dm m t) η.conductor = eulerPrimes m η.conductor := by
      rw [hηc]; exact hEul
    rw [bracket_unit hpm hψ η t hpt, if_pos (by rw [hηc]; exact hfd), hEul',
      primChar_lift hfm η₀ _ hbt]
  rw [hterm x hx, hterm y hy, htt, hβ, hTX] at hsum
  have hψx : ψ (x : ZMod (p ^ r)) ≠ 0 := by
    have hxP : x.Coprime (p ^ r) :=
      Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
    rw [← ZMod.coe_unitOfCoprime x hxP]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hneg : ψ (-(x : ZMod (p ^ r))) = ε * ψ (x : ZMod (p ^ r)) := by
    rw [neg_eq_neg_one_mul, map_mul, hψε]
  rw [hneg] at hsum
  have hfac : ψ (x : ZMod (p ^ r)) * Eul *
      (((classSum a e x : ℚ) : ℂ) * η₀ (x : ZMod f) + ((classSum a e y : ℚ) : ℂ) * η₀ (y : ZMod f)
        - η₀ (-1) * ((m.totient : ℂ) / ((dm m t).totient : ℂ)) * ((classSum a e t : ℚ) : ℂ) *
          η₀ ((t / m.gcd t : ℕ) : ZMod f)) = 0 := by
    simp only [ε, hηm1] at hsum
    linear_combination hsum
  exact (mul_eq_zero.1 hfac).resolve_left (mul_ne_zero hψx hEul0)

theorem Sp_of_one {d : ℕ} {z : ℤ} (hz : z ≡ 1 [ZMOD d]) : Sp d z := by
  intro q _
  left
  exact hz.of_dvd (by exact_mod_cast Nat.ordProj_dvd d q)

theorem primeFactors_two_pow_mul {k m' : ℕ} (hk : 1 ≤ k) (hm' : m' ≠ 0) :
    (2 ^ k * m').primeFactors = {2} ∪ m'.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ (by norm_num)) hm', Nat.primeFactors_prime_pow (by omega)
    Nat.prime_two]

theorem lemmaR2a (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {v m' : ℕ} (hv : 3 ≤ v)
    (hm : m = 2 ^ v * m') (hm'odd : (HMod.hMod (m') (2)) = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y t : ℕ) (himg : univ.image a = {x, y, t}) (hsum : x + y + t = p ^ r * m)
    (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y) (hpt : ¬ p ∣ t) (hxm : x.Coprime m) (hym : y.Coprime m)
    (hgt : m.gcd t = 2) (hxy : x ≠ y) (hβ : (y : ZMod (p ^ r)) = x)
    (hxym' : x ≡ y [MOD m']) (hg2 : x ≡ y * (1 + 2 ^ (v - 1)) [MOD 2 ^ v]) :
    classSum a e x = 0 ∧ classSum a e y = 0 ∧ classSum a e t = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) (by omega)⟩
  have hm'0 : m' ≠ 0 := by omega
  haveI : NeZero m' := ⟨hm'0⟩
  
  have hv1 : v = (v - 1) + 1 := by omega
  have h2v : (2 : ℕ) ^ v = 2 * 2 ^ (v - 1) := by rw [hv1, pow_succ]; simp [mul_comm]
  set f1 := 2 ^ (v - 1) * m' with hf1
  haveI : NeZero f1 := ⟨Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hm'0⟩
  have hmf1 : m = 2 * f1 := by rw [hm, h2v, hf1]; ring
  have h4f1 : 4 ∣ f1 := dvd_mul_of_dvd_left (by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)) _
  have h2f1 : 2 ∣ f1 := dvd_trans (by norm_num) h4f1
  have hm4 : (HMod.hMod (m) (4)) ≠ 2 := by rw [hmf1]; omega
  have h2m : 2 ∣ m := by rw [hmf1]; exact dvd_mul_right 2 f1
  have hxodd : ¬ 2 ∣ x := fun h => by
    have := Nat.dvd_gcd h h2m; rw [hxm.gcd_eq_one] at this; omega
  have hyodd : ¬ 2 ∣ y := fun h => by
    have := Nat.dvd_gcd h h2m; rw [hym.gcd_eq_one] at this; omega
  
  set T := t / m.gcd t with hTdef
  have ht2 : t = 2 * T := by
    rw [hTdef, hgt]; exact (Nat.mul_div_cancel' (hgt ▸ Nat.gcd_dvd_right m t)).symm
  have hTodd : ¬ 2 ∣ T := by
    intro h
    have h4t : 4 ∣ t := by rw [ht2]; exact Nat.mul_dvd_mul_left 2 h
    have h4m : 4 ∣ m := by rw [hmf1]; exact Nat.mul_dvd_mul_left 2 h2f1
    have := Nat.dvd_gcd h4m h4t; rw [hgt] at this; omega
  have hbt : T.Coprime m := by
    have hg1 : (m / 2).gcd (t / 2) = 1 := by
      rw [Nat.gcd_div h2m (hgt ▸ Nat.gcd_dvd_right m t), hgt]
    rw [hmf1, Nat.coprime_mul_iff_right]
    refine ⟨(Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hTodd)), ?_⟩
    rw [hmf1, Nat.mul_div_cancel_left _ (by norm_num), ← hgt, ← hTdef] at hg1
    · exact Nat.coprime_comm.1 hg1
  have htm : ¬ t.Coprime m := fun h => by rw [Nat.coprime_comm] at h; rw [h] at hgt; omega
  obtain ⟨hx, hy, hsep, hN, hdie⟩ := setup3 hp7 hr a e x y t himg hpx hpy hxm hym htm hβ
  have htx : t ≠ x := fun h => by rw [h, Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hxm)] at hgt; omega
  have hty : t ≠ y := fun h => by rw [h, Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hym)] at hgt; omega
  have hpt' : ¬ p ∣ t := hpt
  
  have hTX : ((T : ℕ) : ZMod (p ^ r)) = -(x : ZMod (p ^ r)) := by
    have hs : ((x + y + t : ℕ) : ZMod (p ^ r)) = 0 := by
      rw [hsum, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [ht2] at hs; push_cast at hs; rw [hβ] at hs
    have h2 : IsUnit ((2 : ℕ) : ZMod (p ^ r)) :=
      (ZMod.isUnit_iff_coprime 2 _).2 (small_cop (by norm_num) (by norm_num) hp7)
    push_cast at h2
    have := (h2.mul_right_eq_zero).1 (show (2 : ZMod (p ^ r)) * (T + x) = 0 by linear_combination hs)
    linear_combination this
  
  have hxyq : ¬ x ≡ y [MOD 2 ^ v] := by
    intro h
    have h1 := (h.symm.trans hg2)
    have hdvd : (2 : ℤ) ^ v ∣ (y : ℤ) * 2 ^ (v - 1) := by
      have := (Nat.modEq_iff_dvd.1 h1); push_cast at this
      have e : (y : ℤ) * (1 + 2 ^ (v - 1)) - y = y * 2 ^ (v - 1) := by ring
      rw [e] at this; exact this
    rw [show (2 : ℤ) ^ v = 2 ^ (v - 1) * 2 by rw [← pow_succ, ← hv1], mul_comm (y : ℤ)] at hdvd
    have := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by norm_num)) hdvd
    exact hyodd (by exact_mod_cast this)
  have hEq := top_equal hp7 hr hpm hm4 (q := 2) (v := v) (m' := m') Nat.prime_two (by omega) hm
    (by omega) a e hP x y hx hy hxy hβ hsep hN hxym' hxyq
  
  have hdt : dm m t = f1 := by
    rw [dm, hgt, hmf1, Nat.mul_div_cancel_left _ (by norm_num)]
  have hw : ((m.totient : ℂ) / ((dm m t).totient : ℂ)) = 2 := by
    rw [hdt, hmf1, Nat.totient_mul_of_dvd h2f1]
    push_cast
    rw [mul_div_assoc, div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero
      (NeZero.ne f1))).ne'), mul_one]
  
  have hxy2 : x ≡ y [MOD 2 ^ (v - 1)] := by
    have h1 : y * (1 + 2 ^ (v - 1)) ≡ y [MOD 2 ^ (v - 1)] := by
      rw [Nat.modEq_iff_dvd]; push_cast; exact ⟨-(y : ℤ), by ring⟩
    exact (hg2.of_dvd (by rw [h2v]; exact dvd_mul_left _ _)).trans h1
  have hcop2 : (2 ^ (v - 1)).Coprime m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  have hxyf1 : x ≡ y [MOD f1] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2).1 ⟨hxy2, hxym'⟩
  have hTm' : ((T : ℕ) : ZMod m') = -(x : ZMod m') := by
    have hs : ((x + y + t : ℕ) : ZMod m') = 0 := by
      rw [hsum, hm, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)]
    rw [ht2] at hs; push_cast at hs
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hxym'.symm] at hs
    have h2 : IsUnit ((2 : ℕ) : ZMod m') := (ZMod.isUnit_iff_coprime 2 _).2
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    push_cast at h2
    have := (h2.mul_right_eq_zero).1 (show (2 : ZMod m') * (T + x) = 0 by linear_combination hs)
    linear_combination this
  
  have hfm1 : f1 ∣ m := by rw [hmf1]; exact dvd_mul_left _ _
  have hEm1 : eulerPrimes m f1 = ∅ := by
    ext ℓ
    simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hl, hld, -⟩, hn⟩
    rw [hmf1] at hld
    rcases hl.dvd_mul.1 hld with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h] at hn; exact hn h2f1
    · exact hn h
  have hEf1 : eulerPrimes f1 f1 = ∅ := by
    ext ℓ
    simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨-, hld, -⟩, hn⟩; exact hn hld
  have heq1 := level_eq hp7 hr hpm a e hP (f := f1) hfm1 (by rw [hEm1]; exact empty_subset _)
    x y t hx hy hxy hβ (by rw [himg]; simp) hpt htx hty (by rw [hdt]) (by rw [hdt, hEf1, hEm1])
    hbt hTX (fun w hw h1 h2 h3 => hdie w hw h1 h2 h3)
  rw [hw] at heq1
  have hxf1 : x.Coprime f1 := hxm.coprime_dvd_right hfm1
  have hTf1 : T.Coprime f1 := hbt.coprime_dvd_right hfm1
  set zf : ZMod f1 := -(T : ZMod f1) * (x : ZMod f1)⁻¹
  set z : ℤ := (zf.val : ℤ)
  have hzx : ((z : ℤ) : ZMod f1) * (x : ZMod f1) = -(T : ZMod f1) := by
    simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val, zf, mul_assoc]
    rw [mul_comm ((x : ZMod f1))⁻¹, ZMod.coe_mul_inv_eq_one x hxf1, mul_one]
  
  have hm'f1 : m' ∣ f1 := dvd_mul_left _ _
  have c1 : z ≡ 1 [ZMOD m'] := by
    have h := congrArg (ZMod.castHom hm'f1 (ZMod m')) hzx
    rw [map_mul, map_intCast, map_natCast, map_neg, map_natCast, hTm', neg_neg] at h
    have hxu : IsUnit ((x : ℕ) : ZMod m') :=
      (ZMod.isUnit_iff_coprime x m').2 (hxm.coprime_dvd_right (by rw [hm]; exact dvd_mul_left _ _))
    obtain ⟨u, hu⟩ := hxu
    rw [← hu] at h
    have h1 : ((z : ℤ) : ZMod m') = 1 := by
      have := congrArg (· * ((u⁻¹ : (ZMod m')ˣ) : ZMod m')) h
      simpa [mul_assoc] using this
    rw [← ZMod.intCast_eq_intCast_iff, h1, Int.cast_one]
  
  set B : ℕ := 2 ^ (v - 2) with hB
  have hB1 : (2 : ℕ) ^ (v - 1) = 2 * B := by
    rw [hB, ← pow_succ']; congr 1; omega
  have hB2 : (2 : ℕ) ^ v = 4 * B := by rw [h2v, hB1]; ring
  have hint : ((2 * B : ℕ) : ℤ) ∣ (x : ℤ) * (1 + B) + T := by
    obtain ⟨k, hk⟩ : ((4 * B : ℕ) : ℤ) ∣ ((y * (1 + 2 ^ (v - 1)) : ℕ) : ℤ) - x := by
      rw [← hB2]; exact_mod_cast Nat.modEq_iff_dvd.1 hg2
    obtain ⟨s', hs'⟩ : ∃ s' : ℕ, x + y = 2 * s' := ⟨(x + y) / 2, by omega⟩
    have hsum' : ((x + y + t : ℕ) : ℤ) = ((p ^ r * (4 * B * m') : ℕ) : ℤ) := by
      rw [hsum, hm, hB2]
    refine ⟨s' - k + ((p ^ r : ℕ) : ℤ) * m', ?_⟩
    have ht2' : (t : ℤ) = 2 * T := by exact_mod_cast ht2
    have hs'' : (x : ℤ) + y = 2 * s' := by exact_mod_cast hs'
    rw [hB1] at hk
    push_cast at hk hsum' ⊢
    have h2 : (2 : ℤ) * ((x : ℤ) * (1 + B) + T) = 2 * (2 * B * (s' - k + (p : ℤ) ^ r * m')) := by
      linear_combination -hk + 2 * (B : ℤ) * hs'' + hsum' - ht2'
    exact mul_left_cancel₀ (two_ne_zero) h2
  have h2f1' : 2 ^ (v - 1) ∣ f1 := dvd_mul_right _ _
  have c2 : z ≡ 1 + 2 ^ (v - 1 - 1) [ZMOD 2 ^ (v - 1)] := by
    have h := congrArg (ZMod.castHom h2f1' (ZMod (2 ^ (v - 1)))) hzx
    rw [map_mul, map_intCast, map_natCast, map_neg, map_natCast] at h
    have hT2 : ((T : ℕ) : ZMod (2 ^ (v - 1))) = -((x : ZMod (2 ^ (v - 1))) * (1 + B)) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (v - 1))).2 (hB1 ▸ hint)
      push_cast at this
      linear_combination this
    rw [hT2, neg_neg] at h
    have hxu : IsUnit ((x : ℕ) : ZMod (2 ^ (v - 1))) :=
      (ZMod.isUnit_iff_coprime x _).2 (Nat.Coprime.pow_right _
        (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hxodd)))
    obtain ⟨u, hu⟩ := hxu
    rw [← hu] at h
    have h1 : ((z : ℤ) : ZMod (2 ^ (v - 1))) = 1 + (B : ZMod (2 ^ (v - 1))) := by
      have := congrArg (· * ((u⁻¹ : (ZMod (2 ^ (v - 1)))ˣ) : ZMod (2 ^ (v - 1)))) h
      simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
      have hu1 : (u : ZMod (2 ^ (v - 1))) * ((u⁻¹ : (ZMod (2 ^ (v - 1)))ˣ) : ZMod (2 ^ (v - 1))) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [this]; linear_combination ((B : ZMod (2 ^ (v - 1))) + 1) * hu1
    rw [show v - 1 - 1 = v - 2 by omega]
    have := (ZMod.intCast_eq_intCast_iff z (1 + (B : ℤ)) (2 ^ (v - 1))).1 (by push_cast; exact h1)
    push_cast at this; exact this
  have hzne : ¬ z ≡ 1 [ZMOD (2 : ℤ) ^ (v - 1)] := by
    intro h
    have h3 := c2.symm.trans h
    rw [Int.modEq_iff_dvd] at h3
    have : (2 : ℤ) ^ (v - 1) ∣ 2 ^ (v - 1 - 1) := by
      have e : (1 : ℤ) - (1 + 2 ^ (v - 1 - 1)) = -(2 ^ (v - 1 - 1)) := by ring
      rw [e] at h3; exact (dvd_neg).1 h3
    have := Int.le_of_dvd (by positivity) this
    have : (2 : ℤ) ^ (v - 1 - 1) < 2 ^ (v - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    omega
  have hcop2' : (2 ^ (v - 1)).Coprime m' := hcop2
  have hSp : Sp f1 z := by
    rw [hf1]
    refine (Sp_mul hcop2' (pow_ne_zero _ (by norm_num)) hm'0 z).2 ⟨?_, Sp_of_one c1⟩
    rw [Sp_pp Nat.prime_two (by omega)]
    right; right; exact ⟨rfl, by omega, by exact_mod_cast c2⟩
  have htau : tau f1 z = 1 := by
    rw [hf1, tau_mul hcop2' (pow_ne_zero _ (by norm_num)) hm'0, tau_pp Nat.prime_two (by omega),
      if_neg (by exact_mod_cast hzne), tau_eq_zero c1]
  have hgu : IsUnit ((z : ℤ) : ZMod f1) := by
    have hTu : IsUnit (-(T : ZMod f1)) := ((ZMod.isUnit_iff_coprime T f1).2 hTf1).neg
    rw [← hzx] at hTu
    exact isUnit_of_mul_isUnit_left hTu
  obtain ⟨-, G2⟩ := lemmaG' (NeZero.ne f1) (by omega) hgu.unit z hgu.unit_spec.symm
  obtain ⟨η₀, hη₀⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne f1) (by omega)
  have hval := G2 hSp η₀ hη₀
  rw [htau, IsUnit.unit_spec, pow_one] at hval
  have hE1 := heq1 η₀ hη₀
  have hyx : ((y : ℕ) : ZMod f1) = x := ((ZMod.natCast_eq_natCast_iff _ _ _).2 hxyf1).symm
  have hmT : η₀ (-1) * η₀ ((T : ℕ) : ZMod f1) = -η₀ ((x : ℕ) : ZMod f1) := by
    rw [← map_mul, show (-1 : ZMod f1) * T = -(T : ZMod f1) by ring, ← hzx, map_mul, hval]; ring
  rw [hyx, hEq] at hE1
  have hηx : η₀ ((x : ℕ) : ZMod f1) ≠ 0 := by
    rw [← ZMod.coe_unitOfCoprime x hxf1]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hA : ((classSum a e x + classSum a e t : ℚ) : ℂ) * η₀ ((x : ℕ) : ZMod f1) = 0 := by
    push_cast
    have : (2 : ℂ) * (((classSum a e x : ℚ) : ℂ) + ((classSum a e t : ℚ) : ℂ)) *
        η₀ ((x : ℕ) : ZMod f1) = 0 := by
      linear_combination hE1 + 2 * ((classSum a e t : ℚ) : ℂ) * hmT
    have h2 := (mul_eq_zero.1 this).resolve_right hηx
    rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_mul]
  have hsum1 : classSum a e x + classSum a e t = 0 := by
    exact_mod_cast (mul_eq_zero.1 hA).resolve_right hηx
  
  have hm'm : m' ∣ m := by rw [hm]; exact dvd_mul_left _ _
  have hE2' : eulerPrimes m m' ⊆ {2} := fun ℓ hl => mem_singleton.2
    (euler_sub (v := v) (v' := 0) Nat.prime_two (by rwa [pow_zero, one_mul, ← hm]))
  have hEul2 : eulerPrimes (dm m t) m' = eulerPrimes m m' := by
    rw [hdt]; unfold eulerPrimes
    rw [hf1, hm, primeFactors_two_pow_mul (by omega) hm'0, primeFactors_two_pow_mul (by omega) hm'0]
  have heq2 := level_eq hp7 hr hpm a e hP (f := m') hm'm hE2' x y t hx hy hxy hβ
    (by rw [himg]; simp) hpt htx hty (by rw [hdt]; exact hm'f1) hEul2 hbt hTX
    (fun w hw h1 h2 h3 => hdie w hw h1 h2 h3)
  rw [hw] at heq2
  obtain ⟨η₁, hη₁⟩ := Erdos634.LemmaSGprime.exists_primitive hm'0 (by omega)
  have hE2 := heq2 η₁ hη₁
  have hyx' : ((y : ℕ) : ZMod m') = x := ((ZMod.natCast_eq_natCast_iff _ _ _).2 hxym').symm
  have hmT' : η₁ (-1) * η₁ ((T : ℕ) : ZMod m') = η₁ ((x : ℕ) : ZMod m') := by
    rw [← map_mul, hTm']; congr 1; ring
  rw [hyx', hEq] at hE2
  have hηx' : η₁ ((x : ℕ) : ZMod m') ≠ 0 := by
    rw [← ZMod.coe_unitOfCoprime x (hxm.coprime_dvd_right hm'm)]
    exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hB' : ((classSum a e x - classSum a e t : ℚ) : ℂ) * η₁ ((x : ℕ) : ZMod m') = 0 := by
    push_cast
    have : (2 : ℂ) * (((classSum a e x : ℚ) : ℂ) - ((classSum a e t : ℚ) : ℂ)) *
        η₁ ((x : ℕ) : ZMod m') = 0 := by
      linear_combination hE2 + 2 * ((classSum a e t : ℚ) : ℂ) * hmT'
    have h2 := (mul_eq_zero.1 this).resolve_right hηx'
    rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_mul]
  have hdiff : classSum a e x - classSum a e t = 0 := by
    exact_mod_cast (mul_eq_zero.1 hB').resolve_right hηx'
  have hx0 : classSum a e x = 0 := by linarith
  refine ⟨hx0, by rw [hEq, hx0], by linarith⟩

end R2a

theorem consequence_R2a_56 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 8), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![29, 1, 26] : Fin 3 → ℕ) j) = 0) :
    classSum ![29, 1, 26] e 29 = 0 ∧ classSum ![29, 1, 26] e 1 = 0 ∧
      classSum ![29, 1, 26] e 26 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaR2a (p := 7) (r := 1) (m := 8) (v := 3) (m' := 1) (by norm_num) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) _ e hP 29 1 26 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

theorem consequence_R2a_112 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 16), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![57, 1, 54] : Fin 3 → ℕ) j) = 0) :
    classSum ![57, 1, 54] e 57 = 0 ∧ classSum ![57, 1, 54] e 1 = 0 ∧
      classSum ![57, 1, 54] e 54 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaR2a (p := 7) (r := 1) (m := 16) (v := 4) (m' := 1) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ e hP 57 1 54 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

end Erdos634.LemmaSR2a
end PackMod_24_01

section PackMod_24_02
namespace Erdos634.WallEndpoints

open Erdos634.Geometry Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BaseChain
open Erdos634.Placement Erdos634.WallInjective Set

theorem shadow_subset_Icc {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane)
    (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (p : Fin N × Fin 3) (hp : Erdos634.WallEdges.WallEdge D g c p) :
    dir '' ((D.tile p.1).edge p.2) ⊆ Icc (dir a) (dir b) := by
  have himg : dir '' (segment ℝ a b) = Icc (dir a) (dir b) := by
    have h := image_segment ℝ dir.toAffineMap a b
    simp only [LinearMap.coe_toAffineMap] at h
    rw [h, segment_eq_uIcc, uIcc_of_le hdirab]
  rw [← himg]
  rintro y ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  have hxt : x ∈ (D.tile p.1).carrier :=
    (D.tile p.1).edge_subset_carrier p.2 (by rw [Tri.edge]; exact hx)
  have hxc : g x = c := by
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
    have hx' : u • (D.tile p.1).pts p.2 + v • (D.tile p.1).pts (p.2 + 1)
        = AffineMap.lineMap ((D.tile p.1).pts p.2) ((D.tile p.1).pts (p.2 + 1)) v := by
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
      have : u = 1 - v := by linarith
      rw [this]; module
    rw [hx', AffineMap.apply_lineMap, hp.1, hp.2]
    simp
  exact hface x (Erdos634.BaseSelection.tile_subset_target D p.1 hxt) hxc

theorem chain_starts_at_a {N : ℕ} (hN : 0 < N) (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ wallList D g c, g ((D.tile p.1).pts (p.2 + 2)) < c) :
    ∃ E : ℕ → Fin N × Fin 3, 0 < (wallList D g c).length ∧ edgeWest D dir (E 0) = a ∧
      (∀ m, m < (wallList D g c).length → E m ∈ wallList D g c) ∧
      (∀ m1 m2, m1 ≤ m2 → m2 < (wallList D g c).length →
        edgePos D dir (E m1) ≤ edgePos D dir (E m2)) ∧
      (∀ x ∈ wallList D g c, ∃ i < (wallList D g c).length, E i = x) := by
  classical
  haveI : Inhabited (Fin N × Fin 3) := ⟨(⟨0, hN⟩, 0)⟩
  obtain ⟨E, hmono, hmem, hsurj, hinj⟩ :=
    Erdos634.ChainEnum.exists_sorted_enum (wallList D g c) (fun p => edgePos D dir p)
      (wallList_nodup D g c)
  
  have hacov := Erdos634.WallEdges.base_covered_by_wall_edges D g c hwall a b hab hbase hline
    (left_mem_segment ℝ a b)
  simp only [mem_iUnion, mem_setOf_eq] at hacov
  obtain ⟨p, hp, hap⟩ := hacov
  obtain ⟨i, hilt, rfl⟩ := hsurj p ((mem_wallList D g c p).mpr hp)
  have hn0 : 0 < (wallList D g c).length := lt_of_le_of_lt (Nat.zero_le i) hilt
  refine ⟨E, hn0, ?_, hmem, hmono, hsurj⟩
  have hwi := (mem_wallList D g c (E i)).mp (hmem i hilt)
  have hndi : edgePos D dir (E i) < edgeEnd D dir (E i) :=
    shadow_nondegenerate D g dir c hker (E i).1 (E i).2 hwi.1 hwi.2
  
  have hlb : ∀ j < (wallList D g c).length, dir a ≤ edgePos D dir (E j) := by
    intro j hj
    have hwj := (mem_wallList D g c (E j)).mp (hmem j hj)
    have hndj : edgePos D dir (E j) < edgeEnd D dir (E j) :=
      shadow_nondegenerate D g dir c hker (E j).1 (E j).2 hwj.1 hwj.2
    have hsub := shadow_subset_Icc D g c dir hwall a b hdirab hbase hline hface (E j) hwj
    have hmemIcc : edgePos D dir (E j) ∈ dir '' ((D.tile (E j).1).edge (E j).2) := by
      rw [edge_image_eq_Icc]; exact ⟨le_refl _, hndj.le⟩
    exact (hsub hmemIcc).1
  
  have hap_dir : dir a ∈ dir '' ((D.tile (E i).1).edge (E i).2) := ⟨a, hap, rfl⟩
  have hsub_i := shadow_subset_Icc D g c dir hwall a b hdirab hbase hline hface (E i) hwi
  rw [edge_image_eq_Icc] at hap_dir
  have heqpos : edgePos D dir (E i) = dir a := le_antisymm hap_dir.1 (hlb i hilt)
  
  have hwmem : (edgeWest D dir (E i)) ∈ {y : Plane | g y = c} := by
    unfold edgeWest
    split
    · exact hwi.1
    · exact hwi.2
  have hamem : a ∈ {y : Plane | g y = c} := hline a (left_mem_segment ℝ a b)
  have hdireq : dir (edgeWest D dir (E i)) = dir a := by
    rw [dir_edgeWest]; exact heqpos
  have hweq : edgeWest D dir (E i) = a :=
    dir_injOn_wall g dir c hker hwmem hamem hdireq
  
  have hi0 : i = 0 := by
    by_contra hine
    have h0i : edgePos D dir (E 0) ≤ edgePos D dir (E i) := hmono 0 i (Nat.zero_le i) hilt
    have h0lb := hlb 0 hn0
    rw [heqpos] at h0i
    have heq0 : edgePos D dir (E 0) = dir a := le_antisymm h0i h0lb
    have hne : E 0 ≠ E i := by
      intro heq
      exact hine (hinj 0 i hn0 hilt heq).symm
    have hw0 := (mem_wallList D g c (E 0)).mp (hmem 0 hn0)
    have ht0 := hthird (E 0) (hmem 0 hn0)
    have hti := hthird (E i) (hmem i hilt)
    have htne : (E 0).1 ≠ (E i).1 :=
      fun h => Erdos634.WallSide.wall_edges_same_tile D g c
        ⟨(D.tile (E i).1).pts ((E i).2 + 2), ne_of_lt hti⟩ (E 0) (E i) hne h hw0 hwi
    have hnd0 : edgePos D dir (E 0) < edgeEnd D dir (E 0) :=
      shadow_nondegenerate D g dir c hker (E 0).1 (E 0).2 hw0.1 hw0.2
    have hd := shadows_disjoint D g dir c hker (E 0).1 (E i).1 htne (E 0).2 (E i).2
      hw0.1 hw0.2 ht0 hwi.1 hwi.2 hti
    rcases hd with h | h
    · rw [heq0] at hnd0; rw [heqpos] at h; linarith
    · rw [heqpos] at hndi; rw [heq0] at h; linarith
  rw [hi0] at hweq
  exact hweq

theorem chain_ends_at_b {N : ℕ} (hN : 0 < N) (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ wallList D g c, g ((D.tile p.1).pts (p.2 + 2)) < c) :
    ∃ E : ℕ → Fin N × Fin 3, ∃ n : ℕ, n = (wallList D g c).length ∧ 0 < n ∧
      edgeEast D dir (E (n - 1)) = b ∧
      (∀ m, m < n → E m ∈ wallList D g c) ∧
      (∀ m1 m2, m1 ≤ m2 → m2 < n → edgePos D dir (E m1) ≤ edgePos D dir (E m2)) ∧
      (∀ x ∈ wallList D g c, ∃ i < n, E i = x) := by
  classical
  haveI : Inhabited (Fin N × Fin 3) := ⟨(⟨0, hN⟩, 0)⟩
  obtain ⟨E, hmono, hmem, hsurj, hinj⟩ :=
    Erdos634.ChainEnum.exists_sorted_enum (wallList D g c) (fun p => edgePos D dir p)
      (wallList_nodup D g c)
  set n := (wallList D g c).length with hn
  have hbcov := Erdos634.WallEdges.base_covered_by_wall_edges D g c hwall a b hab hbase hline
    (right_mem_segment ℝ a b)
  simp only [mem_iUnion, mem_setOf_eq] at hbcov
  obtain ⟨p, hp, hbp⟩ := hbcov
  obtain ⟨i, hilt, rfl⟩ := hsurj p ((mem_wallList D g c p).mpr hp)
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le i) hilt
  refine ⟨E, n, rfl, hn0, ?_, hmem, hmono, hsurj⟩
  have hwi := (mem_wallList D g c (E i)).mp (hmem i hilt)
  have hndi : edgePos D dir (E i) < edgeEnd D dir (E i) :=
    shadow_nondegenerate D g dir c hker (E i).1 (E i).2 hwi.1 hwi.2
  
  have hub : ∀ j < n, edgeEnd D dir (E j) ≤ dir b := by
    intro j hj
    have hwj := (mem_wallList D g c (E j)).mp (hmem j hj)
    have hndj : edgePos D dir (E j) < edgeEnd D dir (E j) :=
      shadow_nondegenerate D g dir c hker (E j).1 (E j).2 hwj.1 hwj.2
    have hsub := shadow_subset_Icc D g c dir hwall a b hdirab hbase hline hface (E j) hwj
    have hmemIcc : edgeEnd D dir (E j) ∈ dir '' ((D.tile (E j).1).edge (E j).2) := by
      rw [edge_image_eq_Icc]; exact ⟨hndj.le, le_refl _⟩
    exact (hsub hmemIcc).2
  
  have hbp_dir : dir b ∈ dir '' ((D.tile (E i).1).edge (E i).2) := ⟨b, hbp, rfl⟩
  rw [edge_image_eq_Icc] at hbp_dir
  have heqend : edgeEnd D dir (E i) = dir b := le_antisymm (hub i hilt) hbp_dir.2
  
  have hwmem : (edgeEast D dir (E i)) ∈ {y : Plane | g y = c} := by
    unfold edgeEast
    split
    · exact hwi.2
    · exact hwi.1
  have hbmem : b ∈ {y : Plane | g y = c} := hline b (right_mem_segment ℝ a b)
  have hdireq : dir (edgeEast D dir (E i)) = dir b := by
    rw [dir_edgeEast]; exact heqend
  have hbeq : edgeEast D dir (E i) = b :=
    dir_injOn_wall g dir c hker hwmem hbmem hdireq
  
  have hi1 : i = n - 1 := by
    by_contra hine
    have hilt' : i < n - 1 := by
      have : i ≤ n - 1 := by omega
      omega
    have hjlt : n - 1 < n := by omega
    have hij : i ≤ n - 1 := le_of_lt hilt'
    have hwj := (mem_wallList D g c (E (n - 1))).mp (hmem (n - 1) hjlt)
    have htj := hthird (E (n - 1)) (hmem (n - 1) hjlt)
    have hti := hthird (E i) (hmem i hilt)
    have hne : E i ≠ E (n - 1) := by
      intro heq
      have := hinj i (n - 1) hilt hjlt heq
      omega
    have htne : (E i).1 ≠ (E (n - 1)).1 :=
      fun h => Erdos634.WallSide.wall_edges_same_tile D g c
        ⟨(D.tile (E i).1).pts ((E i).2 + 2), ne_of_lt hti⟩ (E i) (E (n - 1)) hne h hwi hwj
    have hndj : edgePos D dir (E (n - 1)) < edgeEnd D dir (E (n - 1)) :=
      shadow_nondegenerate D g dir c hker (E (n - 1)).1 (E (n - 1)).2 hwj.1 hwj.2
    have hposj_le : edgePos D dir (E (n - 1)) ≤ dir b := hub (n - 1) hjlt |>.trans' hndj.le
    have hmonoij : edgePos D dir (E i) ≤ edgePos D dir (E (n - 1)) := hmono i (n - 1) hij hjlt
    have hd := shadows_disjoint D g dir c hker (E i).1 (E (n - 1)).1 htne (E i).2 (E (n - 1)).2
      hwi.1 hwi.2 hti hwj.1 hwj.2 htj
    rcases hd with h | h
    · 
      
      rw [heqend] at h
      have hle := hub (n - 1) hjlt
      linarith [hndj, h, hle]
    · 
      
      linarith [hmonoij, hndj]
  rw [hi1] at hbeq
  exact hbeq

theorem chain_endpoints {N : ℕ} (hN : 0 < N) (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ wallList D g c, g ((D.tile p.1).pts (p.2 + 2)) < c) :
    ∃ E : ℕ → Fin N × Fin 3, ∃ n : ℕ, n = (wallList D g c).length ∧ 0 < n ∧
      edgeWest D dir (E 0) = a ∧ edgeEast D dir (E (n - 1)) = b ∧
      (∀ m, m + 1 < n → edgeEast D dir (E m) = edgeWest D dir (E (m + 1))) ∧
      (∀ m, m < n → E m ∈ wallList D g c) ∧
      (∀ m1 m2, m1 < n → m2 < n → E m1 = E m2 → m1 = m2) ∧
      (∀ m, 0 < m → m < n → dir a < edgePos D dir (E m)) ∧
      (∀ m, m + 1 < n → edgeEnd D dir (E m) < dir b) ∧
      (∀ m, m < n → edgePos D dir (E m) < edgeEnd D dir (E m)) ∧
      (∀ x ∈ wallList D g c, ∃ i < n, E i = x) := by
  classical
  haveI : Inhabited (Fin N × Fin 3) := ⟨(⟨0, hN⟩, 0)⟩
  obtain ⟨E, hmono, hmem, hsurj, hinj⟩ :=
    Erdos634.ChainEnum.exists_sorted_enum (wallList D g c) (fun p => edgePos D dir p)
      (wallList_nodup D g c)
  set n := (wallList D g c).length with hn
  
  have hacov := Erdos634.WallEdges.base_covered_by_wall_edges D g c hwall a b hab hbase hline
    (left_mem_segment ℝ a b)
  simp only [mem_iUnion, mem_setOf_eq] at hacov
  obtain ⟨pa, hpa, hap⟩ := hacov
  obtain ⟨ia, hialt, hiaeq⟩ := hsurj pa ((mem_wallList D g c pa).mpr hpa)
  subst hiaeq
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le ia) hialt
  have hwia := hpa
  have hndia : edgePos D dir (E ia) < edgeEnd D dir (E ia) :=
    shadow_nondegenerate D g dir c hker (E ia).1 (E ia).2 hwia.1 hwia.2
  have hlb : ∀ j < n, dir a ≤ edgePos D dir (E j) := by
    intro j hj
    have hwj := (mem_wallList D g c (E j)).mp (hmem j hj)
    have hndj : edgePos D dir (E j) < edgeEnd D dir (E j) :=
      shadow_nondegenerate D g dir c hker (E j).1 (E j).2 hwj.1 hwj.2
    have hsub := shadow_subset_Icc D g c dir hwall a b hdirab hbase hline hface (E j) hwj
    have hmemIcc : edgePos D dir (E j) ∈ dir '' ((D.tile (E j).1).edge (E j).2) := by
      rw [edge_image_eq_Icc]; exact ⟨le_refl _, hndj.le⟩
    exact (hsub hmemIcc).1
  have hap_dir : dir a ∈ dir '' ((D.tile (E ia).1).edge (E ia).2) := ⟨a, hap, rfl⟩
  rw [edge_image_eq_Icc] at hap_dir
  have heqpos : edgePos D dir (E ia) = dir a := le_antisymm hap_dir.1 (hlb ia hialt)
  have hwmema : edgeWest D dir (E ia) ∈ {y : Plane | g y = c} := by
    unfold edgeWest; split
    · exact hwia.1
    · exact hwia.2
  have hameme : a ∈ {y : Plane | g y = c} := hline a (left_mem_segment ℝ a b)
  have hdireqa : dir (edgeWest D dir (E ia)) = dir a := by rw [dir_edgeWest]; exact heqpos
  have hweqa : edgeWest D dir (E ia) = a := dir_injOn_wall g dir c hker hwmema hameme hdireqa
  have hia0 : ia = 0 := by
    by_contra hine
    have h0i : edgePos D dir (E 0) ≤ edgePos D dir (E ia) := hmono 0 ia (Nat.zero_le ia) hialt
    have h0lb := hlb 0 hn0
    rw [heqpos] at h0i
    have heq0 : edgePos D dir (E 0) = dir a := le_antisymm h0i h0lb
    have hne : E 0 ≠ E ia := by
      intro heq; exact hine (hinj 0 ia hn0 hialt heq).symm
    have hw0 := (mem_wallList D g c (E 0)).mp (hmem 0 hn0)
    have ht0 := hthird (E 0) (hmem 0 hn0)
    have htia := hthird (E ia) ((mem_wallList D g c (E ia)).mpr hpa)
    have htne : (E 0).1 ≠ (E ia).1 :=
      fun h => Erdos634.WallSide.wall_edges_same_tile D g c
        ⟨(D.tile (E ia).1).pts ((E ia).2 + 2), ne_of_lt htia⟩ (E 0) (E ia) hne h hw0 hwia
    have hnd0 : edgePos D dir (E 0) < edgeEnd D dir (E 0) :=
      shadow_nondegenerate D g dir c hker (E 0).1 (E 0).2 hw0.1 hw0.2
    have hd := shadows_disjoint D g dir c hker (E 0).1 (E ia).1 htne (E 0).2 (E ia).2
      hw0.1 hw0.2 ht0 hwia.1 hwia.2 htia
    rcases hd with h | h
    · rw [heq0] at hnd0; rw [heqpos] at h; linarith
    · rw [heqpos] at hndia; rw [heq0] at h; linarith
  
  have hbcov := Erdos634.WallEdges.base_covered_by_wall_edges D g c hwall a b hab hbase hline
    (right_mem_segment ℝ a b)
  simp only [mem_iUnion, mem_setOf_eq] at hbcov
  obtain ⟨pb, hpb, hbp⟩ := hbcov
  obtain ⟨ib, hiblt, hibeq⟩ := hsurj pb ((mem_wallList D g c pb).mpr hpb)
  subst hibeq
  have hwib := hpb
  have hndib : edgePos D dir (E ib) < edgeEnd D dir (E ib) :=
    shadow_nondegenerate D g dir c hker (E ib).1 (E ib).2 hwib.1 hwib.2
  have hub : ∀ j < n, edgeEnd D dir (E j) ≤ dir b := by
    intro j hj
    have hwj := (mem_wallList D g c (E j)).mp (hmem j hj)
    have hndj : edgePos D dir (E j) < edgeEnd D dir (E j) :=
      shadow_nondegenerate D g dir c hker (E j).1 (E j).2 hwj.1 hwj.2
    have hsub := shadow_subset_Icc D g c dir hwall a b hdirab hbase hline hface (E j) hwj
    have hmemIcc : edgeEnd D dir (E j) ∈ dir '' ((D.tile (E j).1).edge (E j).2) := by
      rw [edge_image_eq_Icc]; exact ⟨hndj.le, le_refl _⟩
    exact (hsub hmemIcc).2
  have hbp_dir : dir b ∈ dir '' ((D.tile (E ib).1).edge (E ib).2) := ⟨b, hbp, rfl⟩
  rw [edge_image_eq_Icc] at hbp_dir
  have heqend : edgeEnd D dir (E ib) = dir b := le_antisymm (hub ib hiblt) hbp_dir.2
  have hwmemb : edgeEast D dir (E ib) ∈ {y : Plane | g y = c} := by
    unfold edgeEast; split
    · exact hwib.2
    · exact hwib.1
  have hbmemb : b ∈ {y : Plane | g y = c} := hline b (right_mem_segment ℝ a b)
  have hdireqb : dir (edgeEast D dir (E ib)) = dir b := by rw [dir_edgeEast]; exact heqend
  have hbeqb : edgeEast D dir (E ib) = b := dir_injOn_wall g dir c hker hwmemb hbmemb hdireqb
  have hib1 : ib = n - 1 := by
    by_contra hine
    have hilt' : ib < n - 1 := by omega
    have hjlt : n - 1 < n := by omega
    have hij : ib ≤ n - 1 := le_of_lt hilt'
    have hwj := (mem_wallList D g c (E (n - 1))).mp (hmem (n - 1) hjlt)
    have htj := hthird (E (n - 1)) (hmem (n - 1) hjlt)
    have htib := hthird (E ib) ((mem_wallList D g c (E ib)).mpr hpb)
    have hne : E ib ≠ E (n - 1) := by
      intro heq
      have := hinj ib (n - 1) hiblt hjlt heq; omega
    have htne : (E ib).1 ≠ (E (n - 1)).1 :=
      fun h => Erdos634.WallSide.wall_edges_same_tile D g c
        ⟨(D.tile (E ib).1).pts ((E ib).2 + 2), ne_of_lt htib⟩ (E ib) (E (n - 1)) hne h
        hwib hwj
    have hndj : edgePos D dir (E (n - 1)) < edgeEnd D dir (E (n - 1)) :=
      shadow_nondegenerate D g dir c hker (E (n - 1)).1 (E (n - 1)).2 hwj.1 hwj.2
    have hmonoib : edgePos D dir (E ib) ≤ edgePos D dir (E (n - 1)) := hmono ib (n - 1) hij hjlt
    have hd := shadows_disjoint D g dir c hker (E ib).1 (E (n - 1)).1 htne (E ib).2
      (E (n - 1)).2 hwib.1 hwib.2 htib hwj.1 hwj.2 htj
    rcases hd with h | h
    · rw [heqend] at h
      have hle := hub (n - 1) hjlt
      linarith [hndj, h, hle]
    · rw [heqend] at hndib
      linarith [hmonoib, hndj]
  have hlin : ∃ y, g y ≠ c := by
    refine ⟨(D.tile (E ia).1).pts ((E ia).2 + 2), ?_⟩
    have h3 := hthird (E ia) (hmem ia hialt)
    linarith
  have hnondeg : ∀ jj, jj < n → edgePos D dir (E jj) < edgeEnd D dir (E jj) := by
    intro jj hj
    have hw := (mem_wallList D g c (E jj)).mp (hmem jj hj)
    exact shadow_nondegenerate D g dir c hker (E jj).1 (E jj).2 hw.1 hw.2
  have hnoov : ∀ ii jj, ii < jj → jj < n → edgeEnd D dir (E ii) ≤ edgePos D dir (E jj) := by
    intro ii jj hiijj hj
    have hii : ii < n := lt_trans hiijj hj
    have hwii := (mem_wallList D g c (E ii)).mp (hmem ii hii)
    have hwjj := (mem_wallList D g c (E jj)).mp (hmem jj hj)
    have hne : E ii ≠ E jj := fun h => absurd (hinj ii jj hii hj h) (Nat.ne_of_lt hiijj)
    have htile : (E ii).1 ≠ (E jj).1 := by
      intro h
      exact Erdos634.WallSide.wall_edges_same_tile D g c hlin (E ii) (E jj) hne h hwii hwjj
    have hdisj := shadows_disjoint D g dir c hker (E ii).1 (E jj).1 htile (E ii).2 (E jj).2
      hwii.1 hwii.2 (hthird (E ii) (hmem ii hii)) hwjj.1 hwjj.2 (hthird (E jj) (hmem jj hj))
    rcases hdisj with h | h
    · exact h
    · exact absurd h
        (not_le.mpr (lt_of_le_of_lt (hmono ii jj (le_of_lt hiijj) hj) (hnondeg jj hj)))
  refine ⟨E, n, rfl, hn0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hia0] at hweqa
  · rwa [hib1] at hbeqb
  · intro m hm1
    have hreach := base_chain_reach D g c dir hwall a b hab hbase hline hface E hmono hmem hsurj
      m hm1
    have hcontig : edgeEnd D dir (E m) = edgePos D dir (E (m + 1)) :=
      Erdos634.Placement.contiguous_of_no_gap (fun jj => edgePos D dir (E jj))
        (fun jj => edgeEnd D dir (E jj)) n m hm1
        (fun jj _ => edgePos_le_edgeEnd D dir (E jj)) (fun ii jj hij hj => hmono ii jj hij hj)
        hnoov hreach
    have hwm := (mem_wallList D g c (E m)).mp (hmem m (by omega))
    have hwm1 := (mem_wallList D g c (E (m + 1))).mp (hmem (m + 1) hm1)
    exact Erdos634.Placement.shared_junction D dir {y : Plane | g y = c}
      (dir_injOn_wall g dir c hker) (E m) (E (m + 1))
      ((Erdos634.BridgeC.g_ends D g c dir (E m) hwm).2)
      ((Erdos634.BridgeC.g_ends D g c dir (E (m + 1)) hwm1).1) hcontig

  · exact fun m hm => hmem m hm
  · exact fun m1 m2 hm1 hm2 heq => hinj m1 m2 hm1 hm2 heq
  · 
    intro m hm0 hmn
    have h1 : edgeEnd D dir (E 0) ≤ edgePos D dir (E m) := hnoov 0 m hm0 hmn
    have hw0 := (mem_wallList D g c (E 0)).mp (hmem 0 hn0)
    have h2 : edgePos D dir (E 0) < edgeEnd D dir (E 0) :=
      shadow_nondegenerate D g dir c hker (E 0).1 (E 0).2 hw0.1 hw0.2
    have h3 : edgePos D dir (E 0) = dir a := by
      have := hweqa; rw [← this]; exact (dir_edgeWest D dir (E ia)).symm ▸ (by
        rw [hia0] at hweqa ⊢)
    linarith [h1, h2, h3.symm ▸ h2]
  · 
    intro m hm1
    have h1 : edgeEnd D dir (E m) ≤ edgePos D dir (E (n - 1)) := hnoov m (n - 1) (by omega) (by omega)
    have hwn1 := (mem_wallList D g c (E (n - 1))).mp (hmem (n - 1) (by omega))
    have h2 : edgePos D dir (E (n - 1)) < edgeEnd D dir (E (n - 1)) :=
      shadow_nondegenerate D g dir c hker (E (n - 1)).1 (E (n - 1)).2 hwn1.1 hwn1.2
    have h3 : edgeEnd D dir (E (n - 1)) = dir b := by
      rw [hib1] at hbeqb; rw [← dir_edgeEast D dir (E (n-1))]; rw [hbeqb]
    linarith [h1, h2, h3]
  · intro m hm
    have hw := (mem_wallList D g c (E m)).mp (hmem m hm)
    exact shadow_nondegenerate D g dir c hker (E m).1 (E m).2 hw.1 hw.2
  · intro x hx
    obtain ⟨i, hi, hie⟩ := hsurj x hx
    exact ⟨i, hi, hie⟩

end Erdos634.WallEndpoints
end PackMod_24_02

section PackMod_24_03
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSEvenTop

open DirichletCharacter
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSN (pred_dvd lemmaN_b lemmaN_c)
open Erdos634.LemmaSEvenT (Phi5 theoremT)
open Erdos634.LemmaSEvenComp

def G {N : ℕ} (x : ZMod N) (L : List ℤ) : Finset (ZMod N) :=
  (L.map (fun k : ℤ => (k : ZMod N) * x)).toFinset

theorem mem_G {N : ℕ} {x v : ZMod N} {L : List ℤ} (k : ℤ) (hk : k ∈ L)
    (hv : v = (k : ZMod N) * x) : v ∈ G x L := by
  unfold G; rw [List.mem_toFinset, List.mem_map]; exact ⟨k, hk, hv.symm⟩

noncomputable def PhiTop (p r m' : ℕ) (η : DirichletCharacter ℂ m') (a : Fin 3 → ℕ)
    (e : Fin 3 → ℚ) (i j k : Fin 3) (u : ZMod (p ^ r)) : ℂ :=
  Phi5 (cT p m' η a e i) (cT p m' η a e j) (cT p m' η a e k) (η 2)⁻¹
    ((2 : ZMod (p ^ r))⁻¹ * a i) (a j) ((2 : ZMod (p ^ r))⁻¹ * a j)
    ((a k / 2 : ℕ) : ZMod (p ^ r)) u

section
variable {p r m m' : ℕ} [hp : Fact p.Prime] [NeZero m] [NeZero m']

theorem PhiTop_supp (hp7 : 7 ≤ p) (η : DirichletCharacter ℂ m') (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (i j k : Fin 3) (u : ZMod (p ^ r)) (h : PhiTop p r m' η a e i j k u ≠ 0) :
    u = 2 * ((2 : ZMod (p ^ r))⁻¹ * a i) ∨ u = (2 : ZMod (p ^ r))⁻¹ * a i ∨
      u = 2 * ((2 : ZMod (p ^ r))⁻¹ * a j) ∨ u = (2 : ZMod (p ^ r))⁻¹ * a j ∨
      u = ((a k / 2 : ℕ) : ZMod (p ^ r)) := by
  have hh := two_mul_half (r := r) hp7
  have hy : (a j : ZMod (p ^ r)) = 2 * ((2 : ZMod (p ^ r))⁻¹ * a j) := by
    rw [← mul_assoc, hh, one_mul]
  rcases Erdos634.LemmaSEvenComp.Phi5_supp h with ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ | ⟨-, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl (h1.trans hy)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

theorem top_sym (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) {η : DirichletCharacter ℂ m'} (hη : η.IsPrimitive)
    (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : (HMod.hMod (a i) (2)) = 1)
    (hj : (HMod.hMod (a j) (2)) = 1) (hk : (HMod.hMod (a k) (2)) = 0)
    (hcase : 2 ≤ r ∨ (r = 1 ∧ (η.Even ∨ ∃ P : Finset (ZMod (p ^ r)),
      (∀ v : ZMod (p ^ r), IsUnit v → (PhiTop p r m' η a e i j k v ≠ 0 ∨
        PhiTop p r m' η a e i j k (-v) ≠ 0) → v ∈ P) ∧ P.card < p - 1))) :
    ∀ u : ZMod (p ^ r), IsUnit u →
      PhiTop p r m' η a e i j k u = η (-1) * PhiTop p r m' η a e i j k (-u) := by
  have hvan := top_vanish hp7 hr hpm hm hodd hdvd hη a e hP i j k hij hik hjk hi hj hk
  set Φ : (ZMod (p ^ r))ˣ → ℂ := fun v => PhiTop p r m' η a e i j k (v : ZMod (p ^ r)) with hΦ
  have hΦneg : ∀ v : (ZMod (p ^ r))ˣ, Φ (-v) = PhiTop p r m' η a e i j k (-(v : ZMod (p ^ r))) :=
    fun v => by simp only [Φ, Units.val_neg]
  have hvan' : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = -η (-1) →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Φ u = 0 := hvan
  intro u hu
  obtain ⟨U, rfl⟩ := hu
  rw [← hΦneg]
  change Φ U = η (-1) * Φ (-U)
  rcases hcase with hr2 | ⟨rfl, hc⟩
  · have hε : -η (-1) = 1 ∨ -η (-1) = -1 := by
      rcases η.even_or_odd with h | h
      · right; rw [show η (-1) = 1 from h]
      · left; rw [show η (-1) = -1 from h, neg_neg]
    have hh := two_mul_half (r := r) hp7
    set w := (2 : ZMod (p ^ r))⁻¹ * (a i : ZMod (p ^ r))
    set y' := (2 : ZMod (p ^ r))⁻¹ * (a j : ZMod (p ^ r))
    set V := ((a k / 2 : ℕ) : ZMod (p ^ r))
    let T : Fin 3 → Finset (ZMod (p ^ r)) :=
      ![G w [2, -2, 1, -1], G y' [2, -2, 1, -1], G V [1, -1]]
    have hsupp : ∀ v : (ZMod (p ^ r))ˣ, Φ v ≠ 0 ∨ Φ (-v) ≠ 0 → ∃ i, (v : ZMod (p ^ r)) ∈ T i := by
      intro v hv
      rcases hv with hv | hv
      · rcases PhiTop_supp hp7 η a e i j k _ hv with h1 | h1 | h1 | h1 | h1
        · exact ⟨0, mem_G 2 (by simp) (by rw [h1]; push_cast; ring)⟩
        · exact ⟨0, mem_G 1 (by simp) (by rw [h1]; push_cast; ring)⟩
        · exact ⟨1, mem_G 2 (by simp) (by rw [h1]; push_cast; ring)⟩
        · exact ⟨1, mem_G 1 (by simp) (by rw [h1]; push_cast; ring)⟩
        · exact ⟨2, mem_G 1 (by simp) (by rw [h1]; push_cast; ring)⟩
      · rw [hΦneg] at hv
        rcases PhiTop_supp hp7 η a e i j k _ hv with h1 | h1 | h1 | h1 | h1
        · exact ⟨0, mem_G (-2) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
        · exact ⟨0, mem_G (-1) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
        · exact ⟨1, mem_G (-2) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
        · exact ⟨1, mem_G (-1) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
        · exact ⟨2, mem_G (-1) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
    have hinj : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, IsUnit x → IsUnit y →
        ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) x =
          ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) y → x = y := by
      intro t
      fin_cases t
      · exact inj_group hp7 (by omega) [2, -2, 1, -1] (by decide) w
      · exact inj_group hp7 (by omega) [2, -2, 1, -1] (by decide) y'
      · exact inj_group hp7 (by omega) [1, -1] (by decide) V
    have := lemmaN_groups hr2 Φ hε hvan' (k := 3) (by omega) T hsupp hinj U
    rw [this, neg_neg]
  · rcases η.even_or_odd with hev | hod
    · have := lemmaN_b Φ (fun ψ hψ h1 => hvan' ψ hψ (by rw [h1, show η (-1) = 1 from hev])) U
      rw [this, show η (-1) = 1 from hev, one_mul]
    · rcases hc with hc | ⟨P, hPs, hPc⟩
      · exfalso
        have h1 : η (-1) = 1 := hc
        have h2 : η (-1) = -1 := hod
        rw [h1] at h2; norm_num at h2
      · have hcard : (univ.filter (fun v : (ZMod (p ^ 1))ˣ => Φ v + Φ (-v) ≠ 0)).card < p - 1 := by
          refine lt_of_le_of_lt ?_ hPc
          calc _ ≤ (univ.filter (fun v : (ZMod (p ^ 1))ˣ => (v : ZMod (p ^ 1)) ∈ P)).card := by
                refine card_le_card (fun v hv => ?_)
                have hv' := (mem_filter.1 hv).2
                refine mem_filter.2 ⟨mem_univ _, hPs _ v.isUnit ?_⟩
                by_contra hno
                push Not at hno
                apply hv'
                rw [hΦneg]; simp only [Φ, hno.1, hno.2, add_zero]
            _ ≤ P.card := by
                refine card_le_card_of_injOn (fun v => (v : ZMod (p ^ 1))) ?_ ?_
                · intro v hv; exact (mem_filter.1 hv).2
                · intro v _ w _ hvw; exact Units.ext hvw
        have := lemmaN_c Φ (fun ψ hψ h1 => hvan' ψ hψ
          (by rw [h1, show η (-1) = -1 from hod, neg_neg])) hcard U
        rw [this, show η (-1) = -1 from hod]; ring

theorem top_T (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) {η : DirichletCharacter ℂ m'} (hη : η.IsPrimitive)
    (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) (hsum : a 0 + a 1 + a 2 = p ^ r * m)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : (HMod.hMod (a k) (2)) = 0)
    (hsym : ∀ u : ZMod (p ^ r), IsUnit u →
      PhiTop p r m' η a e i j k u = η (-1) * PhiTop p r m' η a e i j k (-u)) :
    cT p m' η a e k = 0 ∧
      ((cT p m' η a e i = 0 ∧ cT p m' η a e j = 0) ∨
        ((a j : ZMod (p ^ r)) = a i ∧ cT p m' η a e i + cT p m' η a e j = 0) ∨
        ((a j : ZMod (p ^ r)) = -(a i : ZMod (p ^ r)) ∧
          cT p m' η a e i = η (-1) * cT p m' η a e j)) := by
  have hh := two_mul_half (r := r) hp7
  have u2 : IsUnit (2 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  have u3 : IsUnit (3 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 3) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  have u5 : IsUnit (5 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 5) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  have uh : IsUnit ((2 : ZMod (p ^ r))⁻¹) := IsUnit.of_mul_eq_one_right _ hh
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  have hunit : ∀ t, ¬ p ∣ a t → IsUnit ((a t : ℕ) : ZMod (p ^ r)) := fun t h =>
    (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm)
  have hunit' : ∀ b : ℕ, ¬ p ∣ b → IsUnit ((b : ℕ) : ZMod (p ^ r)) := fun b h =>
    (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm)
  have hcT : ∀ t, cT p m' η a e t ≠ 0 → ¬ p ∣ a t := by
    intro t h hpa; apply h; unfold cT; rw [if_neg (fun h' => h'.1 hpa)]
  have hsum3 : ((a i : ℕ) : ZMod (p ^ r)) + a j + a k = 0 := by
    have h0 : ((a 0 + a 1 + a 2 : ℕ) : ZMod (p ^ r)) = 0 := by
      rw [hsum, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    push_cast at h0
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 ⊢; linear_combination h0)
  set V := ((a k / 2 : ℕ) : ZMod (p ^ r)) with hV
  have h2V : (2 : ZMod (p ^ r)) * V = a k := by
    rw [hV, show (2 : ZMod (p ^ r)) = ((2 : ℕ) : ZMod (p ^ r)) by norm_num, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)]
  have hrel : 2 * ((2 : ZMod (p ^ r))⁻¹ * a i) + a j + 2 * V = 0 := by
    rw [← mul_assoc, hh, one_mul, h2V]; exact hsum3
  have hy' : 2 * ((2 : ZMod (p ^ r))⁻¹ * a j) = a j := by rw [← mul_assoc, hh, one_mul]
  have hz : (η 2)⁻¹ ≠ 0 := by
    have hu : IsUnit (2 : ZMod m') := by
      have := (ZMod.isUnit_iff_coprime 2 m').2 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd))
      rwa [Nat.cast_ofNat] at this
    obtain ⟨u2', hu2'⟩ := hu
    rw [← hu2']
    exact inv_ne_zero (Erdos634.DirichletCRT.unit_val_ne_zero η u2')
  have hc1 : cT p m' η a e i ≠ 0 → IsUnit ((2 : ZMod (p ^ r))⁻¹ * a i) :=
    fun h => uh.mul (hunit i (hcT i h))
  have hc2 : cT p m' η a e j ≠ 0 → IsUnit ((2 : ZMod (p ^ r))⁻¹ * a j) :=
    fun h => uh.mul (hunit j (hcT j h))
  have hc3 : cT p m' η a e k ≠ 0 → IsUnit V := by
    intro h
    have hpk := hcT k h
    have hpk2 : ¬ p ∣ a k / 2 := fun hd => hpk (by
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)]; exact dvd_mul_of_dvd_right hd 2)
    exact hunit' _ hpk2
  obtain ⟨h3, h⟩ := theoremT u2 u3 u5 hrel hy' hz hc1 hc2 hc3 hsym
  refine ⟨h3, ?_⟩
  rcases h with h | ⟨hy, hs⟩ | ⟨hy, hs⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨by rw [hy, ← mul_assoc, hh, one_mul], hs⟩)
  · exact Or.inr (Or.inr ⟨by rw [hy, ← mul_assoc, hh, one_mul], hs⟩)

theorem sum3_zmod (a : Fin 3 → ℕ) (hsum : a 0 + a 1 + a 2 = p ^ r * m) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((a i : ℕ) : ZMod (p ^ r)) + a j + a k = 0 := by
  have h0 : ((a 0 + a 1 + a 2 : ℕ) : ZMod (p ^ r)) = 0 := by
    rw [hsum, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at h0
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 ⊢; linear_combination h0)

theorem top_rel_all (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (hsum : a 0 + a 1 + a 2 = p ^ r * m)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : (HMod.hMod (a i) (2)) = 1)
    (hj : (HMod.hMod (a j) (2)) = 1) (hk : (HMod.hMod (a k) (2)) = 0)
    (hfi : ¬ p ∣ a i ∧ (a i).Coprime m') (hfj : ¬ p ∣ a j ∧ (a j).Coprime m')
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hβ : (a j : ZMod (p ^ r)) = (σ : ZMod (p ^ r)) * a i) :
    ∀ η : DirichletCharacter ℂ m', η.IsPrimitive →
      ((e i : ℚ) : ℂ) * η (a i : ZMod m') + (σ : ℂ) * (e j : ℚ) * η (((σ * a j : ℤ)) : ZMod m') = 0 := by
  intro η hη
  have hh := two_mul_half (r := r) hp7
  have hh' : (2 : ZMod (p ^ r))⁻¹ * 2 = 1 := by rw [mul_comm]; exact hh
  have u2 : IsUnit (2 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  have hui : IsUnit ((a i : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hfi.1).symm)
  set w := (2 : ZMod (p ^ r))⁻¹ * (a i : ZMod (p ^ r)) with hw
  have hwu : IsUnit w := (IsUnit.of_mul_eq_one_right _ hh).mul hui
  have hai : (a i : ZMod (p ^ r)) = 2 * w := by rw [hw, ← mul_assoc, hh, one_mul]
  have hy' : (2 : ZMod (p ^ r))⁻¹ * a j = (σ : ZMod (p ^ r)) * w := by
    rw [hβ, hai, hw]; linear_combination ((σ : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹ * a i) * hh'
  have h3 := sum3_zmod (m := m) a hsum i j k hij hik hjk
  have hV : ((a k / 2 : ℕ) : ZMod (p ^ r)) = -(1 + (σ : ZMod (p ^ r))) * w := by
    apply u2.mul_left_cancel
    have h2V : (2 : ZMod (p ^ r)) * ((a k / 2 : ℕ) : ZMod (p ^ r)) = a k := by
      rw [show (2 : ZMod (p ^ r)) = ((2 : ℕ) : ZMod (p ^ r)) by norm_num, ← Nat.cast_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)]
    rw [h2V]
    have : (a j : ZMod (p ^ r)) = σ * (2 * w) := by rw [hβ, hai]
    linear_combination h3 - hai - this
  set P : Finset (ZMod (p ^ r)) := {2 * w, -(2 * w), w, -w} with hPdef
  have hPc : P.card < p - 1 := lt_of_le_of_lt Finset.card_le_four (by omega)
  have hPs : ∀ v : ZMod (p ^ r), IsUnit v → (PhiTop p r m' η a e i j k v ≠ 0 ∨
      PhiTop p r m' η a e i j k (-v) ≠ 0) → v ∈ P := by
    intro v hv hne
    have key : ∀ t : ZMod (p ^ r), IsUnit t → PhiTop p r m' η a e i j k t ≠ 0 →
        t = 2 * w ∨ t = w ∨ t = -(2 * w) ∨ t = -w := by
      intro t ht hne'
      rcases PhiTop_supp hp7 η a e i j k t hne' with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · rw [hy'] at h1
        rcases hσ with rfl | rfl
        · left; rw [h1]; push_cast; ring
        · right; right; left; rw [h1]; push_cast; ring
      · rw [hy'] at h1
        rcases hσ with rfl | rfl
        · right; left; rw [h1]; push_cast; ring
        · right; right; right; rw [h1]; push_cast; ring
      · rw [hV] at h1
        rcases hσ with rfl | rfl
        · right; right; left; rw [h1]; push_cast; ring
        · exfalso; rw [h1] at ht; push_cast at ht; simp at ht
    rcases hne with h | h
    · rcases key v hv h with h1 | h1 | h1 | h1 <;> rw [h1] <;> simp [P]
    · rcases key (-v) hv.neg h with h1 | h1 | h1 | h1
      · rw [← neg_neg v, h1]; simp [P]
      · rw [← neg_neg v, h1]; simp [P]
      · rw [← neg_neg v, h1, neg_neg]; simp [P]
      · rw [← neg_neg v, h1, neg_neg]; simp [P]
  have hsym := top_sym hp7 hr hpm hm hodd hdvd hη a e hP i j k hij hik hjk hi hj hk
    (by rcases Nat.lt_or_ge r 2 with h | h
        · exact Or.inr ⟨by omega, Or.inr ⟨P, hPs, hPc⟩⟩
        · exact Or.inl h)
  obtain ⟨-, h⟩ := top_T hp7 hr hpm hm hodd hdvd hη a e hsum i j k hij hik hjk hk hsym
  have hci : cT p m' η a e i = (e i : ℂ) * η (a i : ZMod m') := by
    unfold cT; rw [if_pos hfi, if_pos hi]
  have hcj : cT p m' η a e j = (e j : ℂ) * η (a j : ZMod m') := by
    unfold cT; rw [if_pos hfj, if_pos hj]
  have hne2 : (a i : ZMod (p ^ r)) ≠ -(a i : ZMod (p ^ r)) := by
    intro h0
    have : (2 : ZMod (p ^ r)) * a i = 0 := by linear_combination h0
    exact (u2.mul hui).ne_zero this
  rw [hci, hcj] at h
  rcases hσ with rfl | rfl
  · have hβ' : (a j : ZMod (p ^ r)) = a i := by rw [hβ]; push_cast; ring
    rcases h with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
    · push_cast; rw [one_mul, one_mul]; linear_combination h1 + h2
    · push_cast; rw [one_mul, one_mul]; linear_combination h2
    · exact absurd (hβ'.symm.trans h1) hne2
  · have hβ' : (a j : ZMod (p ^ r)) = -(a i) := by rw [hβ]; push_cast; ring
    have hneg : η ((((-1 : ℤ) * a j : ℤ)) : ZMod m') = η (-1) * η (a j : ZMod m') := by
      rw [← map_mul]; congr 1; push_cast; ring
    rw [hneg]
    rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
    · push_cast; linear_combination h1 - η (-1) * h2
    · exact absurd (h1.symm.trans hβ') hne2
    · push_cast; linear_combination h2

end

end Erdos634.LemmaSEvenTop
end PackMod_24_03

section PackMod_24_04
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSR2b12

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit sum_indicator)
open Erdos634.LemmaSElim (classSum regroup)
open Erdos634.LemmaSFC (fullPts dm_eq_iff card_val_le_one card_N)
open Erdos634.LemmaSN (pred_dvd lemmaN_a lemmaN_b)
open Erdos634.LemmaSIso (conductor_changeLevel_of_isPrimitive primChar_ne_zero)
open Erdos634.LemmaSR3 (Phi2 psi_Phi2 setup3 top_equal small_cop kX_ne)

section L3
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem level2_three_anti (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    {f : ℕ} [NeZero f] (hfm : f ∣ m) (hf3 : f = 3)
    {q : ℕ} (hq : q = 2 ∨ q = 3) (hE : eulerPrimes m f ⊆ {q})
    (x y t : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (hβ : (y : ZMod (p ^ r)) = x) (hxyf : x ≡ y [MOD f])
    (ht : t ∈ univ.image a) (hpt : ¬ p ∣ t) (hdt : dm m t = f) (htx : t ≠ x) (hty : t ≠ y)
    (hdie : ∀ w ∈ univ.image a, w ≠ x → w ≠ y → w ≠ t → ¬ p ∣ w → classSum a e w ≠ 0 →
      ¬ f ∣ dm m w)
    (hsep : let X := (x : ZMod (p ^ r)); let Q := (q : ZMod (p ^ r));
      let T := ((t / m.gcd t : ℕ) : ZMod (p ^ r));
      X * Q ≠ X ∧ X ≠ T ∧ -X ≠ X ∧ -X * Q ≠ X ∧ -X ≠ T ∧ T * Q ≠ X ∧ -T ≠ T ∧ -T * Q = X) :
    classSum a e t = 0 ∧ classSum a e x + classSum a e y = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hsep
  set X : ZMod (p ^ r) := (x : ZMod (p ^ r))
  set Q : ZMod (p ^ r) := (q : ZMod (p ^ r))
  set bt := t / m.gcd t
  set T : ZMod (p ^ r) := (bt : ZMod (p ^ r))
  obtain ⟨η₀, hη₀⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne f) (by rw [hf3]; norm_num)
  have hev : η₀ (-1) = -1 := by
    rcases η₀.even_or_odd with h | h
    · exfalso
      have hno := (Erdos634.LemmaSParity.exists_even_primitive_iff (d := f) (NeZero.ne f)
        (by rw [hf3]; norm_num)).1 ⟨η₀, hη₀, h⟩
      exact hno.1 hf3
    · exact h
  set η : DirichletCharacter ℂ m := changeLevel hfm η₀
  have hηc : η.conductor = f := conductor_changeLevel_of_isPrimitive hfm hη₀
  have hηev : η (-1) = -1 := by
    simp only [η, Erdos634.LemmaSG2.changeLevel_neg_one]; exact hev
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  have hqP : q.Coprime (p ^ r) := Nat.Coprime.pow_right r
    ((Nat.coprime_primes (by rcases hq with rfl | rfl <;> norm_num) hp.out).2 (by omega))
  have hQu : IsUnit Q := (ZMod.isUnit_iff_coprime q _).2 hqP
  
  set c' : ℂ := if q ∈ eulerPrimes m η.conductor then
    η.primitiveCharacter⁻¹ (q : ZMod η.conductor) else 0
  have hEul : ∀ ψ : DirichletCharacter ℂ (p ^ r),
      ∏ ℓ ∈ eulerPrimes m η.conductor,
        (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
        = 1 - ψ⁻¹ (q : ZMod (p ^ r)) * c' := by
    intro ψ
    have hE' : eulerPrimes m η.conductor ⊆ {q} := by rw [hηc]; exact hE
    rcases subset_singleton_iff.1 hE' with h0 | h1
    · rw [h0, prod_empty]; simp [c', h0]
    · rw [h1, prod_singleton]; simp [c', h1]
  
  set wt : ℂ := (m.totient : ℂ) / (f.totient : ℂ)
  set A : ℂ := ((classSum a e x : ℚ) : ℂ) * η.primitiveCharacter (x : ZMod η.conductor) +
    ((classSum a e y : ℚ) : ℂ) * η.primitiveCharacter (y : ZMod η.conductor)
  set B : ℂ := ((classSum a e t : ℚ) : ℂ) * wt * η.primitiveCharacter (bt : ZMod η.conductor)
  have hcomp : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = 1 →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Phi2 A B c' X Q T u = 0 := by
    intro ψ hψ hψo
    have hodd : (chi ψ η).Odd := by
      show (chi ψ η) (-1) = -1
      rw [MulChar.coeToFun_mul, Pi.mul_apply,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) η, hψo, hηev, one_mul]
    have hsum := hP (chi ψ η) hodd (by rw [conductor_chi hpm hψ η]; exact Nat.dvd_mul_right _ _)
    rw [regroup, sum_coe_sort (univ.image a)
      (fun w => ((classSum a e w : ℚ) : ℂ) * bracket (chi ψ η) w)] at hsum
    have hsub : ({x, y, t} : Finset ℕ) ⊆ univ.image a := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hxf.1
      · exact hyf.1
      · exact ht
    rw [← sum_subset hsub (fun w hw hw' => by
      simp only [mem_insert, mem_singleton, not_or] at hw'
      obtain ⟨hwx, hwy, hwt⟩ := hw'
      by_cases hpw : p ∣ w
      · rw [bracket_p_dvd hr hpm hψ η w hpw, mul_zero]
      by_cases hEw : classSum a e w = 0
      · rw [hEw]; simp
      rw [bracket_unit hpm hψ η w hpw,
        if_neg (by rw [hηc]; exact hdie w hw hwx hwy hwt hpw hEw), mul_zero])] at hsum
    rw [sum_insert (by simp [hxy, htx.symm]), sum_insert (by simp [hty.symm]), sum_singleton]
      at hsum
    have hterm : ∀ s : ℕ, s ∈ fullPts p m a →
        bracket (chi ψ η) s = ψ (s : ZMod (p ^ r)) * η.primitiveCharacter (s : ZMod η.conductor) *
          (1 - ψ⁻¹ (q : ZMod (p ^ r)) * c') := by
      intro s hs
      have hsf := mem_filter.1 hs
      have hdm : dm m s = m := (dm_eq_iff s).2 hsf.2.2
      have hg : m.gcd s = 1 := Nat.coprime_comm.1 hsf.2.2
      rw [bracket_unit hpm hψ η s hsf.2.1, if_pos (by rw [hηc, hdm]; exact hfm), hg, Nat.div_one,
        hdm, hEul ψ,
        div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne'),
        one_mul]
    have htt : bracket (chi ψ η) t = wt * ψ T * η.primitiveCharacter (bt : ZMod η.conductor) := by
      rw [bracket_unit hpm hψ η t hpt, if_pos (by rw [hηc, hdt]), hdt]
      have hE0 : eulerPrimes f η.conductor = ∅ := by
        rw [hηc]; ext ℓ
        simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
        rintro ⟨⟨-, h, -⟩, h'⟩; exact h' h
      rw [hE0, prod_empty, mul_one]
    rw [hterm x hx, hterm y hy, htt, hβ] at hsum
    rw [psi_Phi2 ψ A B c' X Q T hQu, MulChar.inv_apply_eq_inv' ψ] at *
    simp only [A, B]
    linear_combination hsum
  
  obtain ⟨Qu, hQu'⟩ := id hQu
  have hY : ∀ w : ZMod (p ^ r), w * Q = X → w = -T := by
    intro w hw
    have : w * Q = -T * Q := by rw [hw, hs8]
    rw [← hQu'] at this
    exact (Units.mul_left_inj Qu).1 this
  have hsupp : ∀ v : (ZMod (p ^ r))ˣ, Phi2 A B c' X Q T v ≠ 0 →
      (v : ZMod (p ^ r)) = X ∨ (v : ZMod (p ^ r)) = -T ∨ (v : ZMod (p ^ r)) = T := by
    intro v hv
    by_contra hc; push Not at hc
    apply hv; unfold Phi2
    rw [if_neg hc.1, if_neg (fun h' => hc.2.1 (hY _ h')), if_neg hc.2.2]; ring
  set S4 : Finset (ZMod (p ^ r)) := {X, -T, T, -X}
  have h4 : S4.card ≤ 4 := by
    refine (card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    simp
  have hmapS : ∀ v : (ZMod (p ^ r))ˣ, (Phi2 A B c' X Q T v ≠ 0 ∨ Phi2 A B c' X Q T (-v) ≠ 0) →
      (v : ZMod (p ^ r)) ∈ S4 := by
    intro v hv
    simp only [S4, mem_insert, mem_singleton]
    rcases hv with h | h
    · rcases hsupp v h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · rcases hsupp (-v) h with h1 | h1 | h1 <;> simp only [Units.val_neg] at h1
      · right; right; right; rw [← h1, neg_neg]
      · right; right; left; rw [← neg_neg (v : ZMod (p ^ r)), h1, neg_neg]
      · right; left; rw [← h1, neg_neg]
  have hanti : ∀ u, Phi2 A B c' X Q T u = -Phi2 A B c' X Q T (-u) := by
    rcases Nat.lt_or_ge r 2 with h1 | h2
    · obtain rfl : r = 1 := by omega
      refine Erdos634.LemmaSN.lemmaN_c _ hcomp ?_
      refine lt_of_le_of_lt ?_ (show 4 < p - 1 by omega)
      refine le_trans (card_le_card_of_injOn (fun v : (ZMod (p ^ 1))ˣ => (v : ZMod (p ^ 1)))
        (t := S4) (fun v hv => ?_) (fun v _ w _ h => Units.ext h)) h4
      have hv' := (mem_filter.1 hv).2
      apply hmapS
      by_contra hc; push Not at hc; apply hv'; rw [hc.1, hc.2, add_zero]
    · intro u
      have := lemmaN_a hr (Phi2 A B c' X Q T) (Or.inl rfl) hcomp (fun u => ?_) u
      · rw [this]; ring
      rw [card_N hr, if_neg (by omega)]
      refine lt_of_le_of_lt ?_ (show 4 < p by omega)
      refine le_trans (card_le_card_of_injOn (fun v : (ZMod (p ^ r))ˣ => (v : ZMod (p ^ r)))
        (t := S4) (fun v hv => hmapS v (mem_filter.1 hv).2.2) (fun v _ w _ h => Units.ext h)) h4
  
  have hxP : x.Coprime (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
  have hbtP : bt.Coprime (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2
      (fun h => hpt (dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m t))))).symm
  set uX : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime x hxP
  set uT : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime bt hbtP
  have huX : (uX : ZMod (p ^ r)) = X := ZMod.coe_unitOfCoprime x hxP
  have huT : (uT : ZMod (p ^ r)) = T := ZMod.coe_unitOfCoprime bt hbtP
  have hA : A = 0 := by
    have h := hanti uX
    unfold Phi2 at h
    simp only [Units.val_neg, huX] at h
    rw [if_pos trivial, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4, if_neg hs5] at h
    linear_combination h
  have hB : B = 0 := by
    have h := hanti uT
    unfold Phi2 at h
    simp only [Units.val_neg, huT, hA, zero_mul, zero_sub, mul_zero, neg_zero, zero_add] at h
    rw [if_pos trivial, if_neg hs7] at h
    linear_combination h
  
  have hgpos : 0 < m.gcd t := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hbtf : bt.Coprime η.conductor := by
    rw [hηc, ← hdt]; exact (Nat.coprime_div_gcd_div_gcd hgpos).symm
  have hwt : wt ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne')
    (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne f))).ne')
  have hEt : classSum a e t = 0 := by
    have := (mul_eq_zero.1 hB).resolve_right (primChar_ne_zero η bt hbtf)
    exact_mod_cast (mul_eq_zero.1 this).resolve_right hwt
  have hxc : x.Coprime η.conductor := by rw [hηc]; exact hxf.2.2.coprime_dvd_right hfm
  have hxy' : (x : ZMod η.conductor) = (y : ZMod η.conductor) := by
    rw [ZMod.natCast_eq_natCast_iff, hηc]; exact hxyf
  simp only [A, ← hxy'] at hA
  have : ((classSum a e x + classSum a e y : ℚ) : ℂ) *
      η.primitiveCharacter (x : ZMod η.conductor) = 0 := by push_cast; linear_combination hA
  exact ⟨hEt, by exact_mod_cast (mul_eq_zero.1 this).resolve_right (primChar_ne_zero η x hxc)⟩

theorem lemmaR2b_12 (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {m' : ℕ} (hm : m = 4 * m')
    (hm'3 : m' = 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y t : ℕ) (himg : univ.image a = {x, y, t}) (hsum : x + y + t = p ^ r * m)
    (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y) (hpt : ¬ p ∣ t) (hxm : x.Coprime m) (hym : y.Coprime m)
    (hgt : m.gcd t = 4) (hxy : x ≠ y) (hβ : (y : ZMod (p ^ r)) = x)
    (hxym' : x ≡ y [MOD m']) (hxy4 : ¬ x ≡ y [MOD 4]) :
    classSum a e x = 0 ∧ classSum a e y = 0 ∧ classSum a e t = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) (by omega)⟩
  have hm'odd : (HMod.hMod (m') (2)) = 1 := by omega
  have hm'0 : m' ≠ 0 := by omega
  haveI : NeZero m' := ⟨hm'0⟩
  have htm : ¬ t.Coprime m := fun h => by rw [Nat.coprime_comm] at h; rw [h] at hgt; omega
  obtain ⟨hx, hy, hsep, hN, hdie⟩ := setup3 hp7 hr a e x y t himg hpx hpy hxm hym htm hβ
  have hEq := top_equal hp7 hr hpm (by omega) (q := 2) (v := 2) (m' := m') Nat.prime_two
    (by norm_num) (by rw [hm]; norm_num) (by omega) a e hP x y hx hy hxy hβ hsep hN hxym'
    (by norm_num; exact hxy4)
  have hdt : dm m t = m' := by
    rw [dm, hgt, hm, Nat.mul_div_cancel_left _ (by norm_num)]
  have htx : t ≠ x := fun h => by rw [h, Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hxm)] at hgt; omega
  have hty : t ≠ y := fun h => by rw [h, Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hym)] at hgt; omega
  have hE : eulerPrimes m m' ⊆ {2} := fun ℓ hl => mem_singleton.2
    (Erdos634.LemmaSL.euler_sub (v := 2) (v' := 0) Nat.prime_two
      (by rw [pow_zero, one_mul, show (2 : ℕ) ^ 2 * m' = m by rw [hm]; norm_num]; exact hl))
  have hX : IsUnit ((x : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime x _).2
    (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpx).symm)
  have hT : (x : ZMod (p ^ r)) + 2 * ((t / m.gcd t : ℕ) : ZMod (p ^ r)) = 0 := by
    have h4t : t / m.gcd t * 4 = t := by rw [hgt]; exact Nat.div_mul_cancel (hgt ▸ Nat.gcd_dvd_right m t)
    have hs : ((x + y + t : ℕ) : ZMod (p ^ r)) = 0 := by
      rw [hsum, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [← h4t] at hs; push_cast at hs; rw [hβ] at hs
    have h2 : IsUnit ((2 : ℕ) : ZMod (p ^ r)) :=
      (ZMod.isUnit_iff_coprime 2 _).2 (small_cop (by norm_num) (by norm_num) hp7)
    push_cast at h2
    exact (h2.mul_right_eq_zero).1 (by linear_combination hs)
  obtain ⟨hEt, hExy⟩ := level2_three_anti hp7 hr hpm a e hP (f := m') (by rw [hm]; exact Nat.dvd_mul_left _ _)
    hm'3 (Or.inl rfl) hE x y t hx hy hxy hβ hxym'
    ((by rw [himg]; simp)) hpt hdt htx hty (fun w hw h1 h2 h4 _ _ _ => (hdie w hw h1 h2 h4).elim)
    (by
      intro X Q T
      have c1 := kX_ne hX 1 (small_cop (by norm_num) (by norm_num) hp7)
      have c2 := kX_ne hX 2 (small_cop (by norm_num) (by norm_num) hp7)
      have c3 := kX_ne hX 3 (small_cop (by norm_num) (by norm_num) hp7)
      push_cast at c1 c2 c3
      refine ⟨fun h => c1 (by linear_combination h), fun h => c3 (by linear_combination 2 * h + hT),
        fun h => c2 (by linear_combination -h), fun h => c3 (by linear_combination -h),
        fun h => c1 (by linear_combination -hT - 2 * h), fun h => c2 (by linear_combination hT - h),
        fun h => c1 (by linear_combination hT + h), by linear_combination -hT⟩)
  have hx0 : classSum a e x = 0 := by linarith
  exact ⟨hx0, by linarith, hEt⟩

end L3

theorem consequence_R2b_84 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 12), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 43, 40] : Fin 3 → ℕ) j) = 0) :
    classSum ![1, 43, 40] e 1 = 0 ∧ classSum ![1, 43, 40] e 43 = 0 ∧
      classSum ![1, 43, 40] e 40 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaR2b_12 (p := 7) (r := 1) (m := 12) (m' := 3) (by norm_num) le_rfl (by norm_num)
    (by norm_num) rfl _ e hP 1 43 40 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

end Erdos634.LemmaSR2b12
end PackMod_24_04

section PackMod_24_05
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Row13.boundary (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α + β) (hP1 : D.target.angleAt 1 = α + β)
    (hP2 : D.target.angleAt 2 = α) :
    ∃ K M : ℤ, (2 : ℤ) ∣ K - N ∧ (2 : ℤ) ∣ M - N ∧ |K| ≤ N ∧ |M| ≤ N ∧
      (K : ℝ) * (c + b - a) = D.target.oppLen 2 + D.target.oppLen 0 + D.target.oppLen 1 ∧
      (M : ℝ) * (a + b + c) = D.target.oppLen 0 + D.target.oppLen 1 - D.target.oppLen 2 := by
  set anc := (D.target.leftUnit 0).angle with hancdef
  have eα : ((α : ℝ) : Real.Angle)
      = ((((-1 : ℤ) : ℝ) * Real.pi + ((2 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have eAB : ((α + β : ℝ) : Real.Angle)
      = ((((1 : ℤ) : ℝ) * Real.pi + ((-1 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have htarget : ∀ b' : ZMod 2, ∀ k,
      ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα b' anc).L := by
    intro b' k
    fin_cases k
    · show ((D.target.angleAt 0 : ℝ) : Real.Angle) ∈ _
      rw [hP0, eAB]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 1 : ℝ) : Real.Angle) ∈ _
      rw [hP1, eAB]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 2 : ℝ) : Real.Angle) ∈ _
      rw [hP2, eα]; exact chiAt_mem _ _ _ _ _ _
  have hmodel : ∀ b' : ZMod 2, ∀ k,
      ((D.model.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα b' anc).L :=
    fun b' => D.model.threeAlpha_angles_mem hα hrel h b'
  
  have hcα : ∀ b' : ZMod 2, (chiAt α hα b' anc).chi ((α : ℝ) : Real.Angle) = -1 := by
    intro b'
    rw [eα, chiAt_chi, if_neg]
    have h1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h1, h2, mul_zero, add_zero]
    decide
  have hcAB0 : (chiAt α hα 0 anc).chi ((α + β : ℝ) : Real.Angle) = -1 := by
    rw [eAB, chiAt_chi, if_neg (by decide)]
  have hcAB1 : (chiAt α hα 1 anc).chi ((α + β : ℝ) : Real.Angle) = 1 := by
    rw [eAB, chiAt_chi, if_pos (by decide)]
  have hchi2 : ∀ b' : ZMod 2,
      (chiAt α hα b' anc).chi ((D.target.angleAt (0 + 2) : ℝ) : Real.Angle) = -1 := by
    intro b'
    rw [show (0 : Fin 3) + 2 = 2 from rfl, hP2, hcα]
  have hPK0 : (chiAt α hα 0 anc).paperK D.target
      = D.target.oppLen 2 + D.target.oppLen 0 + D.target.oppLen 1 := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, hcAB0, hcα]
    ring
  have hPK1 : (chiAt α hα 1 anc).paperK D.target
      = D.target.oppLen 2 - D.target.oppLen 0 - D.target.oppLen 1 := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, hcAB1, hcα]
    ring
  have hMp : (chiAt α hα 0 anc).paperK D.model = -(c + b - a) := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ (hmodel 0), chiAt_tileValue]
    exact threeAlpha_tileValue_plus D.model hα hrel h
  have hMm : (chiAt α hα 1 anc).paperK D.model = a + b + c := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ (hmodel 1), chiAt_tileValue]
    exact threeAlpha_tileValue_minus D.model hα hrel h
  obtain ⟨S, hS2, hSN, hSe⟩ := D.triangle_boundary_anchor (chiAt α hα 0 anc) (chiAt_sq _ _ _ _)
    (hmodel 0) (htarget 0) 0 rfl
  obtain ⟨S', hS2', hSN', hSe'⟩ := D.triangle_boundary_anchor (chiAt α hα 1 anc)
    (chiAt_sq _ _ _ _) (hmodel 1) (htarget 1) 0 rfl
  rw [hMp, hchi2, hPK0] at hSe
  rw [hMm, hchi2, hPK1] at hSe'
  have hneg : ∀ T : ℤ, (2 : ℤ) ∣ T - N → (2 : ℤ) ∣ -T - N := fun T hT => by
    rw [show -T - (N : ℤ) = -(T - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hT) (dvd_mul_right 2 _)
  refine ⟨-S, -S', hneg S hS2, hneg S' hS2', by rw [abs_neg]; exact hSN,
    by rw [abs_neg]; exact hSN', ?_, ?_⟩
  · push_cast; linear_combination hSe
  · push_cast; linear_combination -hSe'

theorem Row13.rational (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α + β) (hP1 : D.target.angleAt 1 = α + β) :
    ∃ K M : ℤ, 0 < K ∧ 0 < M ∧ a / c = ((K : ℝ) - M) / ((K : ℝ) + M) ∧ ∃ r : ℚ, a = (r : ℝ) * c := by
  have hP2 : D.target.angleAt 2 = α := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  obtain ⟨K, M, -, -, -, -, hK, hM⟩ := Row13.boundary D hα hrel h hP0 hP1 hP2
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, -⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hAB : Real.sin (α + β) = Real.cos (α / 2) := by
    rw [show α + β = Real.pi - (2 * α + β) by linarith, Real.sin_pi_sub, tγ]
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, hAB, tα] at lt0
  rw [hP1, hP2, hAB, tα] at lt1
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hX : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set X₁ := D.target.oppLen 1 with hX1def
  set Y := D.target.oppLen 2 with hYdef
  have ha : a = 2 * u * c := mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c := mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  
  have hY : Y = 2 * u * X := mul_left_cancel₀ hco.ne' (by linear_combination lt0)
  have hY1 : Y = 2 * u * X₁ := mul_left_cancel₀ hco.ne' (by linear_combination lt1)
  have hX1 : X₁ = X := mul_left_cancel₀ (mul_pos two_pos hs0).ne' (by linear_combination hY - hY1)
  rw [hX1, hY, ha, hb] at hK hM
  
  have hKc : (K : ℝ) * c * (1 - 2 * u) = X := by
    have e : (2 + 2 * u) * ((K : ℝ) * c * (1 - 2 * u) - X) = 0 := by linear_combination hK
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
  have hMc : (M : ℝ) * c * (1 + 2 * u) = X := by
    have e : (2 - 2 * u) * ((M : ℝ) * c * (1 + 2 * u) - X) = 0 := by linear_combination hM
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
  have hKpos : (0 : ℝ) < K := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hc.le)
      (by linarith : (0 : ℝ) ≤ 1 - 2 * u)
    linarith
  have hMpos : (0 : ℝ) < M := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hc.le)
      (by linarith : (0 : ℝ) ≤ 1 + 2 * u)
    linarith
  have hKM : (0 : ℝ) < (K : ℝ) + M := by linarith
  have hratio : a / c = ((K : ℝ) - M) / ((K : ℝ) + M) := by
    rw [div_eq_div_iff hc.ne' hKM.ne', ha]
    linear_combination (-1 : ℝ) * hKc + hMc
  refine ⟨K, M, by exact_mod_cast hKpos, by exact_mod_cast hMpos, hratio,
    ((K : ℚ) - M) / ((K : ℚ) + M), ?_⟩
  push_cast
  rw [← hratio, div_mul_cancel₀ _ hc.ne']

end Erdos634.Geometry
end PackMod_24_05

section PackMod_24_06
namespace Erdos634.SideWall

open Erdos634.Geometry

noncomputable def wallFun (T : Tri) (k : Fin 3) : Plane →ᵃ[ℝ] ℝ := -(T.basis.coord (k + 2))

theorem wallFun_le (T : Tri) (k : Fin 3) {y : Plane} (hy : y ∈ T.carrier) :
    wallFun T k y ≤ 0 := by
  have h : y ∈ T.carrier := hy
  rw [T.carrier_eq_nonneg_coord] at h
  simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_nonpos]
  exact h (k + 2)

theorem wallFun_eq_zero (T : Tri) (k : Fin 3) {y : Plane} (hy : y ∈ T.edge k) :
    wallFun T k y = 0 := by
  have hk1 : (k + 2 : Fin 3) ≠ k := by
    have : ∀ x : Fin 3, x + 2 ≠ x := by decide
    exact this k
  have hk2 : (k + 2 : Fin 3) ≠ k + 1 := by
    have : ∀ x : Fin 3, x + 2 ≠ x + 1 := by decide
    exact this k
  have e1 : T.basis.coord (k + 2) (T.pts k) = 0 := by
    have := T.basis.coord_apply (k + 2) k
    simp only [if_neg hk1] at this; exact this
  have e2 : T.basis.coord (k + 2) (T.pts (k + 1)) = 0 := by
    have := T.basis.coord_apply (k + 2) (k + 1)
    simp only [if_neg hk2] at this; exact this
  rw [Tri.edge] at hy
  obtain ⟨u, v, _, _, huv, rfl⟩ := hy
  have hx : u • T.pts k + v • T.pts (k + 1)
      = AffineMap.lineMap (T.pts k) (T.pts (k + 1)) v := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
    have : u = 1 - v := by linarith
    rw [this]; module
  simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
  rw [hx, AffineMap.apply_lineMap, e1, e2]
  simp

theorem wallFun_face (T : Tri) (k : Fin 3) {y : Plane} (hy : y ∈ T.carrier)
    (h0 : wallFun T k y = 0) : y ∈ T.edge k := by
  have hnn : ∀ j, 0 ≤ T.basis.coord j y := by
    have h : y ∈ T.carrier := hy
    rw [T.carrier_eq_nonneg_coord] at h
    exact h
  have hz : T.basis.coord (k + 2) y = 0 := by
    simpa [wallFun] using h0
  have hseg := Erdos634.BaseSelection.coord_zero_mem_segment T (k + 2) y hz hnn
  have hs1 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have hs2 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  rw [hs1 k, hs2 k] at hseg
  rw [Tri.edge]
  exact hseg

theorem edge_subset_frontier (T : Tri) (k : Fin 3) : T.edge k ⊆ frontier T.carrier := by
  intro x hx
  have hxc : x ∈ T.carrier := T.edge_subset_carrier k hx
  have hcl : IsClosed T.carrier := by
    rw [Tri.carrier]
    exact (Set.finite_range T.pts).isClosed_convexHull (𝕜 := ℝ)
  refine ⟨by rw [hcl.closure_eq]; exact hxc, ?_⟩
  intro hint
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  obtain ⟨v, hv⟩ := Erdos634.EdgeDisjoint.exists_pos_dir T (k + 2)
  have hvne : v ≠ 0 := by rintro rfl; simp at hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  set t : ℝ := min (r / (2 * ‖v‖)) 1 with ht
  have htpos : 0 < t := lt_min (by positivity) one_pos
  set y : Plane := x + t • (-v) with hy
  have hdist : dist y x < r := by
    have : dist y x = t * ‖v‖ := by
      simp [hy, dist_eq_norm, norm_smul, abs_of_pos htpos]
    rw [this]
    calc t * ‖v‖ ≤ (r / (2 * ‖v‖)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hvpos)
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hyc : y ∈ T.carrier := interior_subset (hsub (Metric.mem_ball.mpr hdist))
  have hx0 : T.basis.coord (k + 2) x = 0 := by
    have := wallFun_eq_zero T k hx
    simpa [wallFun] using this
  have hyneg : T.basis.coord (k + 2) y < 0 := by
    have := Erdos634.EdgeDisjoint.coord_add_smul (T.basis.coord (k + 2)) x (-v) t
    rw [hy, this, hx0]
    simp only [map_neg]
    nlinarith [hv, htpos]
  have : 0 ≤ T.basis.coord (k + 2) y := by
    have h : y ∈ T.carrier := hyc
    rw [T.carrier_eq_nonneg_coord] at h
    exact h (k + 2)
  linarith

open Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.Placement in

theorem side_chain_junctions {N : ℕ} (hN : 0 < N) (D : Dissection N) (k : Fin 3)
    (dir : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v : Plane, (wallFun D.target k).linear v = 0 → dir v = 0 → v = 0)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0) :
    ∃ E : ℕ → Fin N × Fin 3,
      ∀ j, j + 1 < (Erdos634.BaseChain.wallList D (wallFun D.target k) 0).length →
        edgeEast D dir (E j) = edgeWest D dir (E (j + 1)) := by
  have hab : D.target.pts k ≠ D.target.pts (k + 1) := by
    have h : ∀ x : Fin 3, x ≠ x + 1 := by decide
    exact Erdos634.TilePlacement.pts_ne D.target (h k)
  refine Erdos634.BridgeC.chain_junctions hN D (wallFun D.target k) 0 dir hker
    (fun y hy => wallFun_le D.target k hy) (D.target.pts k) (D.target.pts (k + 1)) hab ?_ ?_ ?_
    hthird
  · intro y hy
    exact edge_subset_frontier D.target k (by rw [Tri.edge]; exact hy)
  · intro y hy
    exact wallFun_eq_zero D.target k (by rw [Tri.edge]; exact hy)
  · intro y hy h0
    have := wallFun_face D.target k hy h0
    rw [Tri.edge] at this
    exact this

theorem side_vertices (T : Tri) (k j : Fin 3) :
    T.pts j = T.pts k ∨ T.pts j = T.pts (k + 1) ∨ wallFun T k (T.pts j) < 0 := by
  have hfin : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
  have hself : T.basis.coord (k + 2) (T.pts (k + 2)) = 1 := by
    have h := T.basis.coord_apply (k + 2) (k + 2)
    simp only [if_pos rfl] at h; exact h
  rcases hfin j k with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ?_)
    simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply]
    rw [hself]
    norm_num

theorem side_junction_frontier_nonvertex {N : ℕ} (D : Dissection N) (k : Fin 3)
    (dir : Plane →ₗ[ℝ] ℝ) {p : Plane} (hp : p ∈ D.target.carrier)
    (hgp : wallFun D.target k p = 0)
    (hstrict : min (dir (D.target.pts k)) (dir (D.target.pts (k + 1))) < dir p ∧
      dir p < max (dir (D.target.pts k)) (dir (D.target.pts (k + 1)))) :
    p ∈ frontier D.target.carrier ∧ p ∉ Set.range D.target.pts := by
  refine Erdos634.BridgeC.junction_frontier_nonvertex D (wallFun D.target k) 0 dir
    (D.target.pts k) (D.target.pts (k + 1)) ?_ ?_ ?_ hp hgp hstrict
  · intro y hy
    exact edge_subset_frontier D.target k (by rw [Tri.edge]; exact hy)
  · intro y hy h0
    have := wallFun_face D.target k hy h0
    rw [Tri.edge] at this
    exact this
  · intro j
    exact side_vertices D.target k j

open Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.Placement in

theorem side_walk {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (n : ℕ) (hn : 1 ≤ n) (E : ℕ → Fin N × Fin 3) (a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmeet : ∀ j, j + 1 < n → edgeEast D dir (E j) = edgeWest D dir (E (j + 1)))
    (hlen : ∀ j ∈ Finset.range n,
      edgeEnd D dir (E j) - edgePos D dir (E j) ∈ ({a, b, c} : Finset ℝ)) :
    edgeEnd D dir (E (n - 1)) - edgePos D dir (E 0)
      = ((Finset.range n).filter
          (fun j => edgeEnd D dir (E j) - edgePos D dir (E j) = a)).card * a
        + ((Finset.range n).filter
          (fun j => edgeEnd D dir (E j) - edgePos D dir (E j) = b)).card * b
        + ((Finset.range n).filter
          (fun j => edgeEnd D dir (E j) - edgePos D dir (E j) = c)).card * c := by
  refine Erdos634.ChainWalk.chain_walk n hn (fun j => edgePos D dir (E j))
    (fun j => edgeEnd D dir (E j)) a b c hab hac hbc ?_ hlen
  intro j hj
  have h := hmeet j hj
  have h1 : dir (edgeEast D dir (E j)) = edgeEnd D dir (E j) := dir_edgeEast D dir (E j)
  have h2 : dir (edgeWest D dir (E (j + 1))) = edgePos D dir (E (j + 1)) :=
    dir_edgeWest D dir (E (j + 1))
  show edgeEnd D dir (E j) = edgePos D dir (E (j + 1))
  rw [← h1, ← h2, h]

end Erdos634.SideWall
end PackMod_24_06

section PackMod_24_07
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Row11.area (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α) (hP1 : D.target.angleAt 1 = α) :
    ∃ (s : ℝ) (M : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧ 1 ≤ M ∧
      D.target.oppLen 0 * (2 + s) = M * c * (1 + s) ∧
      (N : ℝ) * (1 - s) * (2 + s) ^ 2 = (M : ℝ) ^ 2 * (1 + s) * (2 - s ^ 2) := by
  have hP2 : D.target.angleAt 2 = α + 2 * β := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  obtain ⟨s, K, M, hs0, hs1, hc, ha, hb, -, -, -, -, hM1, -, -, hleg, hY⟩ :=
    Row11.setup D hα hrel h hP0 hP1
  obtain ⟨-, -, -, -, -, -, -, -, hX1⟩ := Row11.sides D hrel h hP0 hP1 hP2
  have hX : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  have hs2lt : s ^ 2 < 1 := by
    have h' : s * s < s * 1 := mul_lt_mul_of_pos_left hs1 hs0
    have : s ^ 2 = s * s := sq s
    linarith
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
  set X := D.target.oppLen 0 with hXdef
  
  have hA := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA, mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hX1, ← hXdef, hY] at hT
  rw [ha, hb] at hMo
  have hG : 0 < s ^ 2 * (4 - s ^ 2) := mul_pos (pow_pos hs0 2) (by linarith)
  have key : (s ^ 2 * (4 - s ^ 2)) * (((2 - s ^ 2) * X ^ 2 - N * (1 - s ^ 2) * c ^ 2)
      * ((2 - s ^ 2) * X ^ 2 + N * (1 - s ^ 2) * c ^ 2)) = 0 := by
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hsum : 0 < (2 - s ^ 2) * X ^ 2 + N * (1 - s ^ 2) * c ^ 2 := add_pos_of_pos_of_nonneg (mul_pos (by linarith) (pow_pos hX 2))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith)) (sq_nonneg c))
  have hAB : (2 - s ^ 2) * X ^ 2 = N * (1 - s ^ 2) * c ^ 2 := by
    rcases mul_eq_zero.mp key with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hsum.ne'
  have hgoal : c ^ 2 * (1 + s) * ((N : ℝ) * (1 - s) * (2 + s) ^ 2 - (M : ℝ) ^ 2 * (1 + s) * (2 - s ^ 2))
      = 0 := by
    linear_combination (-(2 + s) ^ 2) * hAB + ((2 - s ^ 2) * (X * (2 + s) + M * c * (1 + s))) * hleg
  have hne : c ^ 2 * (1 + s) ≠ 0 := (mul_pos (pow_pos hc 2) (by linarith)).ne'
  refine ⟨s, M, hs0, hs1, hc, ha, hb, hM1, hleg, ?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left hne)

theorem Row11.prime_excluded (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α) (hP1 : D.target.angleAt 1 = α) (hN : N.Prime) : False := by
  obtain ⟨s, M, hs0, hs1, hc, ha, hb, hM1, hleg, harea⟩ := Row11.area D hα hrel h hP0 hP1
  obtain ⟨r, hr⟩ := Row11.rational D hα hrel h hP0 hP1
  have hsr : s = r := by
    have : c * (s - r) = 0 := by rw [ha] at hr; linear_combination hr
    linarith [(mul_eq_zero.mp this).resolve_left hc.ne']
  
  have hr0 : 0 < r := by exact_mod_cast (hsr ▸ hs0 : (0 : ℝ) < r)
  obtain ⟨e, he⟩ : ∃ e : ℕ, r.num = e := ⟨r.num.toNat, (Int.toNat_of_nonneg (Rat.num_pos.mpr hr0).le).symm⟩
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ, f = r.den := ⟨_, rfl⟩
  have hf0 : 0 < f := hfdef ▸ r.den_pos
  have hcop : Nat.Coprime e f := by
    have := r.reduced; rw [he, ← hfdef] at this; simpa using this
  have hsef : s = (e : ℝ) / f := by
    rw [hsr, ← Rat.num_div_den r, he, ← hfdef]
    push_cast <;> ring
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have he1 : 1 ≤ e := by
    have : (0 : ℝ) < e := by
      have h1 := hs0; rw [hsef] at h1
      have h2 := mul_pos h1 hfR
      rwa [div_mul_cancel₀ _ hfR.ne'] at h2
    exact_mod_cast this
  have hef : e < f := by
    have : (e : ℝ) < f := by
      have := hs1; rw [hsef, div_lt_one hfR] at this; exact this
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d, f = e + d := ⟨f - e, by omega⟩
  have hd1 : 1 ≤ d := by omega
  
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by linarith : (0 : ℤ) ≤ M)
  push_cast at hleg harea
  have hfd : (f : ℝ) = e + d := by rw [hd]; push_cast; ring
  
  have hNeq : N * d * (3 * e + 2 * d) ^ 2 = m' ^ 2 * ((2 * e + d) * (e ^ 2 + 4 * e * d + 2 * d ^ 2)) := by
    have hf' : (f : ℝ) ≠ 0 := hfR.ne'
    have key : (N : ℝ) * d * (3 * e + 2 * d) ^ 2 - (m' : ℝ) ^ 2 * ((2 * e + d) * (e ^ 2 + 4 * e * d + 2 * d ^ 2))
        = (f : ℝ) ^ 3 * ((N : ℝ) * (1 - s) * (2 + s) ^ 2 - (m' : ℝ) ^ 2 * (1 + s) * (2 - s ^ 2)) := by
      rw [hsef, hfd]
      have hed : (e : ℝ) + d ≠ 0 := by rw [← hfd]; exact hf'
      field_simp <;> ring
    rw [harea, sub_self, mul_zero, sub_eq_zero] at key
    exact_mod_cast key
  
  obtain ⟨na, nb, nc, hw⟩ := D.side_word_threeAlpha h 0
  set X' : ℕ := na * (e * (e + d)) + nb * (d * (2 * e + d)) + nc * (e + d) ^ 2 with hX'def
  have hXeq : X' * (2 * (e + d) + e) = m' * ((e + d + e) * (e + d) ^ 2) := by
    have hf' : (f : ℝ) ≠ 0 := hfR.ne'
    have hX'R : (X' : ℝ) * c = D.target.oppLen 0 * (f : ℝ) ^ 2 := by
      rw [hw, ha, hb, hsef, hfd, hX'def]
      have hed : (e : ℝ) + d ≠ 0 := by rw [← hfd]; exact hf'
      push_cast
      field_simp <;> ring
    have hlegf : D.target.oppLen 0 * (2 * f + e) = m' * c * (f + e) := by
      have := hleg
      rw [hsef] at this
      field_simp at this
      linear_combination this
    have hc' : c ≠ 0 := hc.ne'
    have : c * ((X' : ℝ) * (2 * (e + d) + e) - m' * ((e + d + e) * (e + d) ^ 2)) = 0 := by
      rw [hfd] at hlegf hX'R
      linear_combination (2 * ((e : ℝ) + d) + e) * hX'R + ((e : ℝ) + d) ^ 2 * hlegf
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc')
    exact_mod_cast h2
  
  have hcop' : Nat.Coprime e (e + d) := by rw [← hd]; exact hcop
  obtain ⟨m, hm⟩ := Erdos634.IsoAlpha.isoalpha_X_forces e (e + d) m' X' hcop' hXeq
  
  have hred : N * d = m ^ 2 * ((2 * e + d) * (e ^ 2 + 4 * e * d + 2 * d ^ 2)) := by
    rw [hm] at hNeq
    have h3 : 0 < (3 * e + 2 * d) ^ 2 := by positivity
    have e2 : 2 * (e + d) + e = 3 * e + 2 * d := by ring
    rw [e2] at hNeq
    have : (3 * e + 2 * d) ^ 2 * (N * d) = (3 * e + 2 * d) ^ 2 * (m ^ 2 * ((2 * e + d) * (e ^ 2 + 4 * e * d + 2 * d ^ 2))) := by
      calc (3 * e + 2 * d) ^ 2 * (N * d) = N * d * (3 * e + 2 * d) ^ 2 := by ring
        _ = ((3 * e + 2 * d) * m) ^ 2 * ((2 * e + d) * (e ^ 2 + 4 * e * d + 2 * d ^ 2)) := hNeq
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left h3 this
  exact Erdos634.IsoAlpha.isoalpha_not_prime N e d m hN he1 hd1 hcop' hred

end Erdos634.Geometry
end PackMod_24_07

section PackMod_24_08
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

noncomputable def CongruentDissection.sideCount (D : CongruentDissection N) (i k : Fin 3) : ℕ :=
  ((D.sideEdges (i + 1)).filter (fun e => D.eLen e = D.model.oppLen k)).card

theorem CongruentDissection.eLen_mem (D : CongruentDissection N) (e : Fin N × Fin 3) :
    ∃ k, D.eLen e = D.model.oppLen k := by
  obtain ⟨k, hk⟩ := Erdos634.EdgeWordConversion.chain_edge_length_mem_model D e
  exact ⟨k + 2, hk.trans (D.sideLen_eq_oppLen k)⟩

theorem CongruentDissection.sideCount_sum (D : CongruentDissection N)
    (hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k') (i : Fin 3) :
    ∑ k, (D.sideCount i k : ℝ) * D.model.oppLen k = D.target.oppLen i := by
  have hlen := D.toDissection.side_len_sum (i + 1)
  have hopp : D.target.oppLen i = dist (D.target.pts (i + 1)) (D.target.pts (i + 1 + 1)) := by
    unfold Tri.oppLen
    rw [show i + 1 + 1 = i + 2 by fin_cases i <;> rfl]
  rw [hopp, ← hlen]
  have hsplit : ∀ e ∈ D.sideEdges (i + 1), D.eLen e
      = ∑ k, if D.eLen e = D.model.oppLen k then D.model.oppLen k else 0 := by
    intro e _
    obtain ⟨k, hk⟩ := D.eLen_mem e
    rw [Finset.sum_eq_single k]
    · rw [if_pos hk, hk]
    · intro k' _ hk'
      rw [if_neg]
      intro h
      exact hscal k' k hk' (h.symm.trans hk)
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold CongruentDissection.sideCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem Row2.sideCount_eigen (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k)
    (hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k') (i : Fin 3) :
    ∑ j, (D.sideCount i j : ℝ) * D.model.oppLen j = μ * D.model.oppLen i := by
  rw [D.sideCount_sum hscal i, hside i]

theorem Row2.sideCount_rows (D : CongruentDissection N)
    (hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k') (i : Fin 3) :
    ∃ j, 0 < D.sideCount i j := by
  by_contra h
  push Not at h
  have h0 : ∀ j, D.sideCount i j = 0 := fun j => by have := h j; omega
  have hs := D.sideCount_sum hscal i
  simp only [h0, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at hs
  exact (D.target.oppLen_pos i).ne' hs.symm

theorem Row2.mu_irrational (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k) (hN : ¬ IsSquare N) :
    (¬ ∃ r : ℚ, μ = r) ∧ μ ^ 2 = ((N : ℤ) : ℝ) := by
  have harea := Row2.area_scale D μ hside
  refine ⟨?_, by push_cast; exact harea.symm⟩
  rintro ⟨r, hr⟩
  have hq : ((N : ℚ) : ℝ) = ((r * r : ℚ) : ℝ) := by
    push_cast; rw [harea, hr]; ring
  have hq' : (N : ℚ) = r * r := Rat.cast_injective hq
  exact hN (Rat.isSquare_natCast_iff.mp ⟨r, hq'⟩)

theorem Row2.lemmaD_tiling (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k)
    (hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k') (hN : ¬ IsSquare N)
    (hA : (0 < D.sideCount 2 1 ∧ 0 < D.sideCount 1 2) ∨ (0 < D.sideCount 2 2 ∧ 0 < D.sideCount 1 1))
    (hB : (0 < D.sideCount 2 0 ∧ 0 < D.sideCount 0 2) ∨ (0 < D.sideCount 2 2 ∧ 0 < D.sideCount 0 0)) :
    D.sideCount 0 0 = 0 ∧ D.sideCount 0 1 = 0 ∧ D.sideCount 1 0 = 0 ∧ D.sideCount 1 1 = 0 ∧
      D.sideCount 2 2 = 0 ∧ 0 < D.sideCount 0 2 ∧ 0 < D.sideCount 1 2 ∧ 0 < D.sideCount 2 0 ∧
      0 < D.sideCount 2 1 := by
  obtain ⟨hμ, hp⟩ := Row2.mu_irrational D μ hside hN
  exact Row2.lemmaD D.sideCount D.model.oppLen D.model.oppLen_pos hμ hp
    (Row2.sideCount_eigen D μ hside hscal) (Row2.sideCount_rows D hscal) hA hB

end Erdos634.Geometry
end PackMod_24_08

