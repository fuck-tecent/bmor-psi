import Mathlib
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Set.Defs
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part21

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

section PackMod_22_01
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSL

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit changeLevel_nat)
open Erdos634.LemmaSElim (classSum regroup)
open Erdos634.LemmaSFC (fullPts PhiF fc_symm dm_eq_iff)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.LemmaSGprime (Sp tau lemmaG' Sp_mul tau_mul Sp_pp tau_pp)
open Erdos634.LemmaSIso (conductor_changeLevel_of_isPrimitive two_ne_pm_one)

theorem rel_Gprime {d : ℕ} [NeZero d] (hd4 : (HMod.hMod (d) (4)) ≠ 2) (Ex Ey : ℚ) (x y : ℕ) (hx : x.Coprime d)
    (hy : y.Coprime d) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (z : ℤ) (hz : z * (σ * y) ≡ x [ZMOD d])
    (hrel : ∀ η : DirichletCharacter ℂ d, η.IsPrimitive →
      (Ex : ℂ) * η (x : ZMod d) + (σ : ℂ) * Ey * η (((σ * y : ℤ)) : ZMod d) = 0) :
    (Ex = 0 ∧ Ey = 0) ∨ (Sp d z ∧ Ey = -σ * (-1) ^ tau d z * Ex) := by
  obtain ⟨η0, hη0⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne d) hd4
  have hxu : IsUnit ((x : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime x d).2 hx
  have hyu : IsUnit ((y : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime y d).2 hy
  have hsy : IsUnit (((σ * y : ℤ)) : ZMod d) := by
    rcases hσ with rfl | rfl
    · rw [show (((1 * y : ℤ)) : ZMod d) = (y : ZMod d) by push_cast; ring]; exact hyu
    · rw [show (((-1 * y : ℤ)) : ZMod d) = -(y : ZMod d) by push_cast; ring]; exact hyu.neg
  have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨uy, huy⟩ := hsy
  obtain ⟨ux, hux⟩ := hxu
  have hne : ∀ η : DirichletCharacter ℂ d, η (((σ * y : ℤ)) : ZMod d) ≠ 0 := by
    intro η; rw [← huy]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  by_cases hEx : Ex = 0
  · left
    refine ⟨hEx, ?_⟩
    have := hrel η0 hη0
    rw [hEx, Rat.cast_zero, zero_mul, zero_add] at this
    have h2 := (mul_eq_zero.1 this).resolve_right (hne η0)
    exact_mod_cast (mul_eq_zero.1 h2).resolve_left hσ0
  · right
    set g : (ZMod d)ˣ := ux * uy⁻¹
    have hzg : ((z : ℤ) : ZMod d) = g := by
      have h1 : ((z : ℤ) : ZMod d) * (((σ * y : ℤ)) : ZMod d) = (x : ZMod d) := by
        have := (ZMod.intCast_eq_intCast_iff (z * (σ * y)) x d).2 hz
        rw [Int.cast_mul, Int.cast_natCast] at this; exact this
      have hyy : (((σ * y : ℤ)) : ZMod d) * ((uy⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
        rw [← huy, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc ((z : ℤ) : ZMod d)
          = ((z : ℤ) : ZMod d) * (((σ * y : ℤ)) : ZMod d) * ((uy⁻¹ : (ZMod d)ˣ) : ZMod d) := by
            rw [mul_assoc, hyy, mul_one]
        _ = _ := by rw [h1, ← hux, ← Units.val_mul]
    have hEx' : ((Ex : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hEx
    have hval : ∀ η : DirichletCharacter ℂ d, η.IsPrimitive → η (g : ZMod d) = -(σ : ℂ) * Ey / Ex := by
      intro η hη
      have hk := hrel η hη
      have hinv : η ((uy⁻¹ : (ZMod d)ˣ) : ZMod d) * η (((σ * y : ℤ)) : ZMod d) = 1 := by
        rw [← huy, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [eq_div_iff hEx']
      simp only [g, Units.val_mul, map_mul, hux]
      linear_combination η ((uy⁻¹ : (ZMod d)ˣ) : ZMod d) * hk - (σ : ℂ) * Ey * hinv
    obtain ⟨G1, G2⟩ := lemmaG' (NeZero.ne d) hd4 g z hzg
    have hSp : Sp d z := G1.1 ⟨_, hval⟩
    refine ⟨hSp, ?_⟩
    have h := G2 hSp η0 hη0
    rw [hval η0 hη0, div_eq_iff hEx'] at h
    have : ((Ey : ℚ) : ℂ) = ((-σ * (-1) ^ tau d z * Ex : ℚ) : ℂ) := by
      push_cast; linear_combination (-(σ : ℂ)) * h - (Ey : ℂ) * hσ2
    exact_mod_cast this

section L
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem fc_key (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hβ : (y : ZMod (p ^ r)) = (σ : ZMod (p ^ r)) * x)
    (hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x)
    (hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card) :
    ∀ η : DirichletCharacter ℂ m, η.IsPrimitive →
      ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) +
        (σ : ℂ) * (classSum a e y : ℚ) * η (((σ * y : ℤ)) : ZMod m) = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro η hη
  have hxf := mem_filter.1 hx
  have hxP : x.Coprime (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
  set ux : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime x hxP
  have hux : (ux : ZMod (p ^ r)) = x := ZMod.coe_unitOfCoprime x hxP
  have hxx : (x : ZMod (p ^ r)) ≠ -x := by
    intro h
    have h2 : ((2 * x : ℕ) : ZMod (p ^ r)) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.Prime.dvd_mul hp.out).1 (dvd_trans (dvd_pow_self p (by omega)) h2)
    rcases this with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact hxf.2.1 h
  have hs := fc_symm hr hpm a e hP hη hN ux
  have hzero : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → ∀ t : ZMod (p ^ r), (t = x ∨ t = -x) →
      (if t = (w : ZMod (p ^ r)) then ((classSum a e w : ℚ) : ℂ) * η (w : ZMod m) else 0) = 0 := by
    intro w hw hwx hwy t ht
    by_cases hE : classSum a e w = 0
    · split_ifs <;> simp [hE]
    · rw [if_neg]
      rcases ht with rfl | rfl
      · exact fun h => (hsep w hw hwx hwy hE).1 h.symm
      · exact fun h => (hsep w hw hwx hwy hE).2 h.symm
  rcases hσ with rfl | rfl
  · 
    have hβ' : (y : ZMod (p ^ r)) = x := by rw [hβ]; push_cast; ring
    have h1 : PhiF p r m η a e ux =
        ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) + ((classSum a e y : ℚ) : ℂ) * η (y : ZMod m) := by
      unfold PhiF
      rw [sum_eq_add_of_mem x y hx hy hxy]
      · rw [if_pos hux, if_pos (by rw [hux, hβ'])]
      · intro w hw ⟨hwx, hwy⟩; rw [hux]; exact hzero w hw hwx hwy _ (Or.inl rfl)
    have h2 : PhiF p r m η a e (-ux) = 0 := by
      unfold PhiF
      refine sum_eq_zero (fun w hw => ?_)
      rw [Units.val_neg, hux]
      by_cases hwx : w = x
      · subst hwx; rw [if_neg (fun h => hxx h.symm)]
      by_cases hwy : w = y
      · subst hwy; rw [if_neg (fun h => hxx (by rw [h, hβ']))]
      exact hzero w hw hwx hwy _ (Or.inr rfl)
    rw [h1, h2, mul_zero] at hs
    rw [show (((1 * y : ℤ)) : ZMod m) = (y : ZMod m) by push_cast; ring]
    push_cast; linear_combination hs
  · 
    have hβ' : (y : ZMod (p ^ r)) = -x := by rw [hβ]; push_cast; ring
    have hyx : (y : ZMod (p ^ r)) ≠ x := fun h => hxx (h.symm.trans hβ')
    have h1 : PhiF p r m η a e ux = ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) := by
      unfold PhiF
      rw [sum_eq_single x]
      · rw [if_pos hux]
      · intro w hw hwx
        rw [hux]
        by_cases hwy : w = y
        · subst hwy; rw [if_neg (fun h => hyx h.symm)]
        exact hzero w hw hwx hwy _ (Or.inl rfl)
      · intro h; exact absurd hx h
    have h2 : PhiF p r m η a e (-ux) = ((classSum a e y : ℚ) : ℂ) * η (y : ZMod m) := by
      unfold PhiF
      rw [sum_eq_single y]
      · rw [Units.val_neg, hux, if_pos hβ'.symm]
      · intro w hw hwy
        rw [Units.val_neg, hux]
        by_cases hwx : w = x
        · subst hwx; rw [if_neg (fun h => hxx h.symm)]
        exact hzero w hw hwx hwy _ (Or.inr rfl)
      · intro h; exact absurd hy h
    rw [h1, h2] at hs
    have hm1 : η (((-1 * y : ℤ)) : ZMod m) = η (-1) * η (y : ZMod m) := by
      rw [← map_mul]; congr 1; push_cast; ring
    rw [hm1]; push_cast; linear_combination hs

theorem primChar_lift {f : ℕ} [NeZero f] (h : f ∣ m) (η₀ : DirichletCharacter ℂ f) (b : ℕ)
    (hb : b.Coprime m) :
    (changeLevel h η₀).primitiveCharacter (b : ZMod (changeLevel h η₀).conductor) = η₀ (b : ZMod f) := by
  set χ := changeLevel h η₀
  have e1 : χ (b : ZMod m) = η₀ (b : ZMod f) := changeLevel_nat h η₀ b hb
  have e2 : χ (b : ZMod m) = χ.primitiveCharacter (b : ZMod χ.conductor) := by
    conv_lhs => rw [← changeLevel_primitiveCharacter χ]
    exact changeLevel_nat _ _ b hb
  rw [← e2, e1]

theorem three_ne_pm_one {P : ℕ} (hP : 7 ≤ P) :
    ((3 : ℕ) : ZMod P) ≠ 1 ∧ ((3 : ℕ) : ZMod P) ≠ -1 := by
  constructor
  · intro h
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro h
    have h4 : ((4 : ℕ) : ZMod P) = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, Nat.cast_add, h, Nat.cast_one]; ring
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact absurd (Nat.le_of_dvd (by norm_num) h4) (by omega)

theorem exists_good_psi (hp7 : 7 ≤ p) (hr : 1 ≤ r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {q : ℕ}
    (hq : q = 2 ∨ q = 3) (E : Finset ℕ) (hE : E ⊆ {q}) (c : ℕ → ℂ) :
    ∃ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive ∧ ψ (-1) = ε ∧
      ∏ ℓ ∈ E, (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * c ℓ) ≠ 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hP7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
  by_contra H
  push Not at H
  have hcq : q.Coprime (p ^ r) := Nat.Coprime.pow_right r
    ((Nat.coprime_primes (by rcases hq with rfl | rfl <;> norm_num) hp.out).2 (by omega))
  set gq : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime q hcq
  have hgq : (gq : ZMod (p ^ r)) = ((q : ℕ) : ZMod (p ^ r)) := ZMod.coe_unitOfCoprime q hcq
  have hpm1 : ((q : ℕ) : ZMod (p ^ r)) ≠ 1 ∧ ((q : ℕ) : ZMod (p ^ r)) ≠ -1 := by
    rcases hq with rfl | rfl
    · exact two_ne_pm_one hP7
    · exact three_ne_pm_one hP7
  rcases subset_singleton_iff.1 hE with h0 | h1
  · have := Erdos634.LemmaSG2.lemmaG hp7 hr hε gq 0 (fun ψ hψ hψε => by
      have := H ψ hψ hψε; rw [h0, prod_empty] at this; exact absurd this one_ne_zero)
    rw [hgq] at this
    rcases this with h | h
    · exact hpm1.1 h
    · exact hpm1.2 h
  · have := Erdos634.LemmaSG2.lemmaG hp7 hr hε gq (c q) (fun ψ hψ hψε => by
      have h := H ψ hψ hψε
      rw [h1, prod_singleton] at h
      have hψq : ψ (gq : ZMod (p ^ r)) ≠ 0 := Erdos634.DirichletCRT.unit_val_ne_zero _ _
      rw [hgq] at hψq ⊢
      rw [MulChar.inv_apply_eq_inv'] at h
      have h' : (ψ ((q : ℕ) : ZMod (p ^ r)))⁻¹ * c q = 1 := by linear_combination -h
      calc ψ ((q : ℕ) : ZMod (p ^ r))
          = ψ ((q : ℕ) : ZMod (p ^ r)) * ((ψ ((q : ℕ) : ZMod (p ^ r)))⁻¹ * c q) := by rw [h', mul_one]
        _ = c q := by rw [← mul_assoc, mul_inv_cancel₀ hψq, one_mul])
    rw [hgq] at this
    rcases this with h | h
    · exact hpm1.1 h
    · exact hpm1.2 h

theorem key_level2 (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hβ : (y : ZMod (p ^ r)) = (σ : ZMod (p ^ r)) * x)
    {f : ℕ} [NeZero f] (hfm : f ∣ m) {q : ℕ} (hq : q = 2 ∨ q = 3) (hE : eulerPrimes m f ⊆ {q})
    (hdie : ∀ w ∈ univ.image a, w ≠ x → w ≠ y → ¬ p ∣ w → classSum a e w ≠ 0 → ¬ f ∣ dm m w) :
    ∀ η₀ : DirichletCharacter ℂ f, η₀.IsPrimitive →
      ((classSum a e x : ℚ) : ℂ) * η₀ (x : ZMod f) +
        (σ : ℂ) * (classSum a e y : ℚ) * η₀ (((σ * y : ℤ)) : ZMod f) = 0 := by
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
  have hE' : eulerPrimes m η.conductor ⊆ {q} := by rw [hηc]; exact hE
  obtain ⟨ψ, hψ, hψε, hEul⟩ := exists_good_psi hp7 hr hε hq (eulerPrimes m η.conductor) hE'
    (fun ℓ => η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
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
  rw [sum_eq_add_of_mem x y hxf.1 hyf.1 hxy] at hsum
  swap
  · intro w hw ⟨hwx, hwy⟩
    by_cases hpw : p ∣ w
    · rw [bracket_p_dvd hr hpm hψ η w hpw, mul_zero]
    by_cases hEw : classSum a e w = 0
    · rw [hEw]; simp
    rw [bracket_unit hpm hψ η w hpw, if_neg (by rw [hηc]; exact hdie w hw hwx hwy hpw hEw), mul_zero]
  
  have hterm : ∀ t : ℕ, t ∈ fullPts p m a →
      bracket (chi ψ η) t = ψ (t : ZMod (p ^ r)) * η₀ (t : ZMod f) *
        ∏ ℓ ∈ eulerPrimes m η.conductor,
          (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor)) := by
    intro t ht
    have htf := mem_filter.1 ht
    have hdm : dm m t = m := (dm_eq_iff t).2 htf.2.2
    have hg : m.gcd t = 1 := Nat.coprime_comm.1 htf.2.2
    rw [bracket_unit hpm hψ η t htf.2.1, if_pos (by rw [hηc, hdm]; exact hfm), hg, Nat.div_one, hdm,
      primChar_lift hfm η₀ t htf.2.2,
      div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne'),
      one_mul]
  rw [hterm x hx, hterm y hy] at hsum
  set Eul := ∏ ℓ ∈ eulerPrimes m η.conductor,
    (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
  have hψx : ψ (x : ZMod (p ^ r)) ≠ 0 := by
    have hxP : x.Coprime (p ^ r) :=
      Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
    rw [← ZMod.coe_unitOfCoprime x hxP]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hψy : ψ (y : ZMod (p ^ r)) = ψ (σ : ZMod (p ^ r)) * ψ (x : ZMod (p ^ r)) := by
    rw [hβ, map_mul]
  rw [hψy] at hsum
  have hfac : ψ (x : ZMod (p ^ r)) * Eul *
      (((classSum a e x : ℚ) : ℂ) * η₀ (x : ZMod f) +
        ψ (σ : ZMod (p ^ r)) * ((classSum a e y : ℚ) : ℂ) * η₀ (y : ZMod f)) = 0 := by
    linear_combination hsum
  have hrel := (mul_eq_zero.1 hfac).resolve_left (mul_ne_zero hψx hEul)
  rcases hσ with rfl | rfl
  · rw [show (((1 * y : ℤ)) : ZMod f) = (y : ZMod f) by push_cast; ring]
    simp only [Int.cast_one, map_one] at hrel
    push_cast; linear_combination hrel
  · have hm1 : η₀ (((-1 * y : ℤ)) : ZMod f) = η₀ (-1) * η₀ (y : ZMod f) := by
      rw [← map_mul]; congr 1; push_cast; ring
    have hψm : ψ ((-1 : ℤ) : ZMod (p ^ r)) = -η₀ (-1) := by
      rw [Int.cast_neg, Int.cast_one, hψε]
      simp only [ε, η, Erdos634.LemmaSG2.changeLevel_neg_one]
    rw [hψm] at hrel
    rw [hm1]; push_cast; linear_combination hrel

theorem tau_drop {q v v' m' : ℕ} (hq : q.Prime) (hv : 1 ≤ v) (hm' : m' ≠ 0) (hqm' : ¬ q ∣ m')
    {z : ℤ} (hSp : Sp (q ^ v * m') z) (hne : ¬ z ≡ 1 [ZMOD (q : ℤ) ^ v])
    (hv' : v' = 0 ∨ (q = 2 ∧ v' = v - 1 ∧ 3 ≤ v)) :
    Sp (q ^ v' * m') z ∧ tau (q ^ v' * m') z + 1 = tau (q ^ v * m') z := by
  have hc : ∀ k, (q ^ k).Coprime m' := fun k =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm')
  have hq0 : ∀ k, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq.ne_zero
  obtain ⟨hSq, hSm'⟩ := (Sp_mul (hc v) (hq0 v) hm' z).1 hSp
  rw [Sp_pp hq (by omega)] at hSq
  have htv : tau (q ^ v * m') z = 1 + tau m' z := by
    rw [tau_mul (hc v) (hq0 v) hm', tau_pp hq (by omega), if_neg hne]
  rcases hv' with rfl | ⟨rfl, rfl, hv3⟩
  · rw [pow_zero, one_mul, htv]; exact ⟨hSm', by ring⟩
  · have hz1 : z ≡ 1 [ZMOD ((2 : ℕ) : ℤ) ^ (v - 1)] := by
      rcases hSq with h | ⟨h, -⟩ | ⟨-, -, h⟩
      · exact absurd h hne
      · exact absurd h (by norm_num)
      · have hp' : (2 : ℤ) ^ v = 2 ^ (v - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        have h' := h.of_dvd (show (2 : ℤ) ^ (v - 1) ∣ 2 ^ v from ⟨2, hp'⟩)
        push_cast
        refine h'.trans ?_
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
    refine ⟨(Sp_mul (hc _) (hq0 _) hm' z).2 ⟨(Sp_pp hq (by omega) z).2 (Or.inl hz1), hSm'⟩, ?_⟩
    rw [tau_mul (hc _) (hq0 _) hm', tau_pp hq (by omega), if_pos hz1, htv]; ring

theorem euler_sub {q v v' m' : ℕ} (hq : q.Prime) {ℓ : ℕ}
    (hl : ℓ ∈ eulerPrimes (q ^ v * m') (q ^ v' * m')) : ℓ = q := by
  simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors] at hl
  obtain ⟨⟨hl, hld, -⟩, hn⟩ := hl
  rcases hl.dvd_mul.1 hld with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hl hq).1 (hl.dvd_of_dvd_pow h)
  · exact absurd (dvd_mul_of_dvd_right h _) hn

theorem f2_mod4 {q v v' m' : ℕ} (hq : q = 2 ∨ q = 3) (hqm' : ¬ q ∣ m')
    (hm4 : (HMod.hMod ((q ^ v * m')) (4)) ≠ 2) (hv' : v' = 0 ∨ (q = 2 ∧ v' = v - 1 ∧ 3 ≤ v)) :
    (HMod.hMod ((q ^ v' * m')) (4)) ≠ 2 := by
  rcases hv' with rfl | ⟨rfl, rfl, hv3⟩
  · rw [pow_zero, one_mul]
    rcases hq with rfl | rfl
    · omega
    · intro h
      apply hm4
      have ho : (HMod.hMod (3 ^ v) (4)) = 1 ∨ (HMod.hMod (3 ^ v) (4)) = 3 := by
        have : (HMod.hMod (3 ^ v) (2)) = 1 := Nat.pow_mod 3 v 2 ▸ by simp
        omega
      rw [Nat.mul_mod, h]
      rcases ho with e | e <;> rw [e]
  · have : 4 ∣ 2 ^ (v - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)
    have := dvd_mul_of_dvd_left this m'
    omega

theorem lemmaL (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m)
    {q v v' m' : ℕ} (hq : q = 2 ∨ q = 3) (hv : 1 ≤ v) (hqm' : ¬ q ∣ m') (hm : m = q ^ v * m')
    (hm4 : (HMod.hMod (m) (4)) ≠ 2) (hv' : v' = 0 ∨ (q = 2 ∧ v' = v - 1 ∧ 3 ≤ v))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hβ : (y : ZMod (p ^ r)) = (σ : ZMod (p ^ r)) * x)
    (hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x)
    (hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card)
    (z : ℤ) (hz : z * (σ * y) ≡ x [ZMOD m]) (hne : ¬ z ≡ 1 [ZMOD (q : ℤ) ^ v])
    (hdie : ∀ w ∈ univ.image a, w ≠ x → w ≠ y → ¬ p ∣ w → classSum a e w ≠ 0 →
      ¬ (q ^ v' * m') ∣ dm m w) :
    classSum a e x = 0 ∧ classSum a e y = 0 := by
  have hqp : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  have hm'0 : m' ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact NeZero.ne m hm
  haveI : NeZero m' := ⟨hm'0⟩
  set f := q ^ v' * m' with hf
  haveI : NeZero f := ⟨Nat.mul_ne_zero (pow_ne_zero _ hqp.ne_zero) hm'0⟩
  have hfm : f ∣ m := by
    rw [hm]; refine Nat.mul_dvd_mul_right (Nat.pow_dvd_pow q ?_) m'
    rcases hv' with rfl | ⟨-, rfl, -⟩ <;> omega
  have hf4 : (HMod.hMod (f) (4)) ≠ 2 := f2_mod4 hq hqm' (hm ▸ hm4) hv'
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  
  have hmS := rel_Gprime hm4 _ _ x y hxf.2.2 hyf.2.2 σ hσ z hz
    (fc_key hp7 hr hpm a e hP x y hx hy hxy σ hσ hβ hsep hN)
  rcases hmS with h | ⟨hSp, hrel1⟩
  · exact h
  
  have hE : eulerPrimes m f ⊆ {q} := fun ℓ hl => mem_singleton.2 (euler_sub hqp (hm ▸ hl))
  have hzf : z * (σ * y) ≡ x [ZMOD f] := hz.of_dvd (by exact_mod_cast hfm)
  have hfS := rel_Gprime hf4 _ _ x y (hxf.2.2.coprime_dvd_right hfm) (hyf.2.2.coprime_dvd_right hfm)
    σ hσ z hzf (key_level2 hp7 hr hpm a e hP x y hx hy hxy σ hσ hβ hfm hq hE hdie)
  obtain ⟨-, htau⟩ := tau_drop hqp hv hm'0 hqm' (hm ▸ hSp) hne hv'
  rw [← hm] at htau
  rcases hfS with h | ⟨-, hrel2⟩
  · exact h
  have hσ2 : (σ : ℚ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hx0 : classSum a e x = 0 := by
    have h := hrel1.symm.trans hrel2
    rw [← htau, pow_succ] at h
    have : 2 * ((-1 : ℚ) ^ tau f z * σ) * classSum a e x = 0 := by linear_combination h
    have hne0 : (-1 : ℚ) ^ tau f z * σ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rcases hσ with rfl | rfl <;> norm_num)
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hne0)
  exact ⟨hx0, by rw [hrel1, hx0, mul_zero]⟩

end L

theorem consequence_105 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 15), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![2, 68, 35] : Fin 3 → ℕ) j) = 0) :
    classSum ![2, 68, 35] e 2 = 0 ∧ classSum ![2, 68, 35] e 68 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfp : fullPts 7 15 (![2, 68, 35] : Fin 3 → ℕ) = {2, 68} := by decide
  have hN : 2 * (fullPts 7 15 (![2, 68, 35] : Fin 3 → ℕ)).card <
      (univ.filter (fun v : (ZMod (7 ^ 1))ˣ => ZMod.unitsMap (pred_dvd 7 1) v = 1)).card := by
    rw [Erdos634.LemmaSFC.card_N le_rfl, hfp]; decide
  exact lemmaL (p := 7) (r := 1) (m := 15) (q := 3) (v := 1) (v' := 0) (m' := 5) (by norm_num)
    le_rfl (by norm_num) (Or.inr rfl) le_rfl (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    _ e hP 2 68 (by rw [hfp]; decide) (by rw [hfp]; decide) (by norm_num) (-1) (Or.inr rfl)
    (by decide) (fun w hw hw1 hw2 _ => by rw [hfp] at hw; simp at hw; omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 card_image_le) hN) 11 (by decide)
    (by decide)
    (fun w hw hw1 hw2 hpw _ => by
      simp only [mem_image, mem_univ, true_and] at hw
      obtain ⟨j, rfl⟩ := hw
      fin_cases j <;> simp_all)

end Erdos634.LemmaSL
end PackMod_22_01

section PackMod_22_02
open Erdos634.Geometry Erdos634.CertCoord Erdos634.TranslateDissection Erdos634.CertGeom
open Erdos634.DissectionMap

noncomputable def delta4 : Tri := mkTri 0 0 352 0 176 (48 * Real.sqrt 15)
  (by
    show (352 - 0) * (48 * Real.sqrt 15 - 0) - (176 - 0) * (0 - 0) ≠ 0
    have hpos : (0:ℝ) < 352 * (48 * Real.sqrt 15) := by positivity
    intro h
    rw [show (352 - 0) * (48 * Real.sqrt 15 - 0) - (176 - 0) * (0 - 0)
        = 352 * (48 * Real.sqrt 15) from by ring] at h
    linarith)

theorem mkPt_midpoint (x1 y1 x2 y2 : ℝ) :
    midpoint ℝ (mkPt x1 y1) (mkPt x2 y2) = mkPt ((x1 + x2) / 2) ((y1 + y2) / 2) := by
  unfold midpoint
  rw [AffineMap.lineMap_apply, vsub_eq_sub, invOf_eq_inv, vadd_eq_add]
  have hsub : mkPt x2 y2 - mkPt x1 y1 = mkPt (x2 - x1) (y2 - y1) := by
    ext j; fin_cases j <;> simp [PiLp.sub_apply, mkPt_zero, mkPt_one]
  rw [hsub]
  have hsmul : (2:ℝ)⁻¹ • mkPt (x2 - x1) (y2 - y1) = mkPt ((x2 - x1) / 2) ((y2 - y1) / 2) := by
    ext j; fin_cases j <;> simp [PiLp.smul_apply, mkPt_zero, mkPt_one] <;> ring
  rw [hsmul, add_comm, mkPt_add]
  congr 1 <;> ring

theorem apex_vertex0_mem_delta4 : mkPt 88 (24 * Real.sqrt 15) ∈ delta4.carrier := by
  have heq : mkPt (88:ℝ) (24 * Real.sqrt 15) = midpoint ℝ (delta4.pts 0) (delta4.pts 2) := by
    show mkPt (88:ℝ) (24 * Real.sqrt 15) = midpoint ℝ (mkPt 0 0) (mkPt 176 (48 * Real.sqrt 15))
    rw [mkPt_midpoint]; congr 1
    · norm_num
    · ring
  rw [heq]
  exact segment_subset_convexHull (Set.mem_range_self _) (Set.mem_range_self _)
    (midpoint_mem_segment _ _)

theorem apex_vertex1_mem_delta4 : mkPt 264 (24 * Real.sqrt 15) ∈ delta4.carrier := by
  have heq : mkPt (264:ℝ) (24 * Real.sqrt 15) = midpoint ℝ (delta4.pts 1) (delta4.pts 2) := by
    show mkPt (264:ℝ) (24 * Real.sqrt 15) = midpoint ℝ (mkPt 352 0) (mkPt 176 (48 * Real.sqrt 15))
    rw [mkPt_midpoint]; congr 1
    · norm_num
    · ring
  rw [heq]
  exact segment_subset_convexHull (Set.mem_range_self _) (Set.mem_range_self _)
    (midpoint_mem_segment _ _)

theorem apex_vertex2_mem_delta4 : mkPt 176 (48 * Real.sqrt 15) ∈ delta4.carrier :=
  subset_convexHull ℝ _ (Set.mem_range_self 2)

theorem apex_subset_delta4 :
    (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
      Erdos634.Tiling44Bridge.dissection).target.carrier ⊆ delta4.carrier := by
  apply carrier_subset_of_pts_mem
  intro k
  fin_cases k
  · show (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
      Erdos634.Tiling44Bridge.dissection).target.pts 0 ∈ delta4.carrier
    rw [apex_copy_pts.1]; exact apex_vertex0_mem_delta4
  · show (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
      Erdos634.Tiling44Bridge.dissection).target.pts 1 ∈ delta4.carrier
    rw [apex_copy_pts.2.1]; exact apex_vertex1_mem_delta4
  · show (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
      Erdos634.Tiling44Bridge.dissection).target.pts 2 ∈ delta4.carrier
    rw [apex_copy_pts.2.2]; exact apex_vertex2_mem_delta4

theorem corner_vertex0_mem_delta4 : mkPt 176 0 ∈ delta4.carrier := by
  have heq : mkPt (176:ℝ) 0 = midpoint ℝ (delta4.pts 0) (delta4.pts 1) := by
    show mkPt (176:ℝ) 0 = midpoint ℝ (mkPt 0 0) (mkPt 352 0)
    rw [mkPt_midpoint]; norm_num
  rw [heq]
  exact segment_subset_convexHull (Set.mem_range_self _) (Set.mem_range_self _)
    (midpoint_mem_segment _ _)

theorem corner_vertex1_mem_delta4 : mkPt 352 0 ∈ delta4.carrier :=
  subset_convexHull ℝ _ (Set.mem_range_self 1)

theorem corner_vertex2_mem_delta4 : mkPt 264 (24 * Real.sqrt 15) ∈ delta4.carrier :=
  apex_vertex1_mem_delta4

theorem corner_subset_delta4 :
    (translateCongruentDissection (mkPt 176 0)
      Erdos634.Tiling44Bridge.dissection).target.carrier ⊆ delta4.carrier := by
  apply carrier_subset_of_pts_mem
  intro k
  fin_cases k
  · show (translateCongruentDissection (mkPt 176 0)
      Erdos634.Tiling44Bridge.dissection).target.pts 0 ∈ delta4.carrier
    rw [corner_copy_pts.1]; exact corner_vertex0_mem_delta4
  · show (translateCongruentDissection (mkPt 176 0)
      Erdos634.Tiling44Bridge.dissection).target.pts 1 ∈ delta4.carrier
    rw [corner_copy_pts.2.1]; exact corner_vertex1_mem_delta4
  · show (translateCongruentDissection (mkPt 176 0)
      Erdos634.Tiling44Bridge.dissection).target.pts 2 ∈ delta4.carrier
    rw [corner_copy_pts.2.2]; exact corner_vertex2_mem_delta4

noncomputable def lFun : Plane →ₗ[ℝ] ℝ := (48 * Real.sqrt 15) • xFun - (176:ℝ) • yFun
noncomputable def rFun : Plane →ₗ[ℝ] ℝ := (48 * Real.sqrt 15) • xFun + (176:ℝ) • yFun

theorem lFun_mkPt (x y : ℝ) : lFun (mkPt x y) = 48 * Real.sqrt 15 * x - 176 * y := by
  simp only [lFun, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, xFun_mkPt, yFun_mkPt]

theorem rFun_mkPt (x y : ℝ) : rFun (mkPt x y) = 48 * Real.sqrt 15 * x + 176 * y := by
  simp only [rFun, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, xFun_mkPt, yFun_mkPt]

theorem lFun_ne_zero : lFun ≠ 0 := by
  intro h
  have h2 : lFun (mkPt 1 0) = 48 * Real.sqrt 15 := by rw [lFun_mkPt]; ring
  rw [h] at h2
  simp only [LinearMap.zero_apply] at h2
  have hpos : (0:ℝ) < 48 * Real.sqrt 15 := by positivity
  linarith

noncomputable def lAff : Plane →ᵃ[ℝ] ℝ := lFun.toAffineMap
noncomputable def rAff : Plane →ᵃ[ℝ] ℝ := rFun.toAffineMap

theorem lAff_mkPt (x y : ℝ) : lAff (mkPt x y) = 48 * Real.sqrt 15 * x - 176 * y := lFun_mkPt x y
theorem rAff_mkPt (x y : ℝ) : rAff (mkPt x y) = 48 * Real.sqrt 15 * x + 176 * y := rFun_mkPt x y

theorem v_lrcoords :
    lAff Erdos634.PgramTiling22Bridge.v1 = 0 ∧
    lAff Erdos634.PgramTiling22Bridge.v2 = 2112 * Real.sqrt 15 ∧
    lAff Erdos634.PgramTiling22Bridge.v3 = 2112 * Real.sqrt 15 ∧
    lAff Erdos634.PgramTiling22Bridge.v4 = 0 ∧
    rAff Erdos634.PgramTiling22Bridge.v1 = 0 ∧
    rAff Erdos634.PgramTiling22Bridge.v2 = 2112 * Real.sqrt 15 ∧
    rAff Erdos634.PgramTiling22Bridge.v3 = 4224 * Real.sqrt 15 ∧
    rAff Erdos634.PgramTiling22Bridge.v4 = 2112 * Real.sqrt 15 := by
  have key : ∀ (q : PgramTiling22.Pt) (a b : ℤ),
      Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt) = (a, 0) →
      Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt) = (0, b) →
      lAff (mkPt (Erdos634.Z15Real.toR (Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt)))
          (Erdos634.Z15Real.toR (Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt))))
        = 48 * (a:ℝ) * Real.sqrt 15 - 176 * (b:ℝ) * Real.sqrt 15 ∧
      rAff (mkPt (Erdos634.Z15Real.toR (Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt)))
          (Erdos634.Z15Real.toR (Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt))))
        = 48 * (a:ℝ) * Real.sqrt 15 + 176 * (b:ℝ) * Real.sqrt 15 := by
    intro q a b hx hy
    constructor
    · rw [hx, hy, lAff_mkPt]; simp only [Erdos634.Z15Real.toR]; push_cast; ring
    · rw [hx, hy, rAff_mkPt]; simp only [Erdos634.Z15Real.toR]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (have h1 := (key PgramTiling22.q1 0 0 (by decide) (by decide)).1
       unfold Erdos634.PgramTiling22Bridge.v1 Erdos634.PgramTiling22Bridge.toZPt
       rw [h1]; ring)
    | (have h1 := (key PgramTiling22.q2 44 0 (by decide) (by decide)).1
       unfold Erdos634.PgramTiling22Bridge.v2 Erdos634.PgramTiling22Bridge.toZPt
       rw [h1]; ring)
    | (have h1 := (key PgramTiling22.q3 66 6 (by decide) (by decide)).1
       unfold Erdos634.PgramTiling22Bridge.v3 Erdos634.PgramTiling22Bridge.toZPt
       rw [h1]; ring)
    | (have h1 := (key PgramTiling22.q4 22 6 (by decide) (by decide)).1
       unfold Erdos634.PgramTiling22Bridge.v4 Erdos634.PgramTiling22Bridge.toZPt
       rw [h1]; ring)
    | (have h2 := (key PgramTiling22.q1 0 0 (by decide) (by decide)).2
       unfold Erdos634.PgramTiling22Bridge.v1 Erdos634.PgramTiling22Bridge.toZPt
       rw [h2]; ring)
    | (have h2 := (key PgramTiling22.q2 44 0 (by decide) (by decide)).2
       unfold Erdos634.PgramTiling22Bridge.v2 Erdos634.PgramTiling22Bridge.toZPt
       rw [h2]; ring)
    | (have h2 := (key PgramTiling22.q3 66 6 (by decide) (by decide)).2
       unfold Erdos634.PgramTiling22Bridge.v3 Erdos634.PgramTiling22Bridge.toZPt
       rw [h2]; ring)
    | (have h2 := (key PgramTiling22.q4 22 6 (by decide) (by decide)).2
       unfold Erdos634.PgramTiling22Bridge.v4 Erdos634.PgramTiling22Bridge.toZPt
       rw [h2]; ring)

theorem carrier_lBound :
    ∀ p ∈ Erdos634.PgramTiling22Bridge.carrier, 0 ≤ lAff p ∧ lAff p ≤ 2112 * Real.sqrt 15 := by
  have hconv : Convex ℝ {p : Plane | 0 ≤ lAff p ∧ lAff p ≤ 2112 * Real.sqrt 15} := by
    have heq : {p : Plane | 0 ≤ lAff p ∧ lAff p ≤ 2112 * Real.sqrt 15} =
        {p : Plane | 0 ≤ lAff p} ∩ {p : Plane | lAff p ≤ 2112 * Real.sqrt 15} := by
      ext p; simp [Set.mem_inter_iff]
    rw [heq]
    apply Convex.inter
    · exact (convex_Ici (0:ℝ)).affine_preimage lAff
    · exact (convex_Iic (2112 * Real.sqrt 15)).affine_preimage lAff
  have hsub : ({Erdos634.PgramTiling22Bridge.v1, Erdos634.PgramTiling22Bridge.v2,
      Erdos634.PgramTiling22Bridge.v3, Erdos634.PgramTiling22Bridge.v4} : Set Plane)
      ⊆ {p : Plane | 0 ≤ lAff p ∧ lAff p ≤ 2112 * Real.sqrt 15} := by
    have h1 := v_lrcoords.1
    have h2 := v_lrcoords.2.1
    have h3 := v_lrcoords.2.2.1
    have h4 := v_lrcoords.2.2.2.1
    have hpos : (0:ℝ) ≤ 2112 * Real.sqrt 15 := by positivity
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨h1.ge, by rw [h1]; exact hpos⟩
    · exact ⟨by rw [h2]; exact hpos, h2.le⟩
    · exact ⟨by rw [h3]; exact hpos, h3.le⟩
    · exact ⟨h4.ge, by rw [h4]; exact hpos⟩
  exact convexHull_min hsub hconv

theorem carrier_rBound :
    ∀ p ∈ Erdos634.PgramTiling22Bridge.carrier, 0 ≤ rAff p ∧ rAff p ≤ 4224 * Real.sqrt 15 := by
  have hconv : Convex ℝ {p : Plane | 0 ≤ rAff p ∧ rAff p ≤ 4224 * Real.sqrt 15} := by
    have heq : {p : Plane | 0 ≤ rAff p ∧ rAff p ≤ 4224 * Real.sqrt 15} =
        {p : Plane | 0 ≤ rAff p} ∩ {p : Plane | rAff p ≤ 4224 * Real.sqrt 15} := by
      ext p; simp [Set.mem_inter_iff]
    rw [heq]
    apply Convex.inter
    · exact (convex_Ici (0:ℝ)).affine_preimage rAff
    · exact (convex_Iic (4224 * Real.sqrt 15)).affine_preimage rAff
  have hsub : ({Erdos634.PgramTiling22Bridge.v1, Erdos634.PgramTiling22Bridge.v2,
      Erdos634.PgramTiling22Bridge.v3, Erdos634.PgramTiling22Bridge.v4} : Set Plane)
      ⊆ {p : Plane | 0 ≤ rAff p ∧ rAff p ≤ 4224 * Real.sqrt 15} := by
    have h1 := v_lrcoords.2.2.2.2.1
    have h2 := v_lrcoords.2.2.2.2.2.1
    have h3 := v_lrcoords.2.2.2.2.2.2.1
    have h4 := v_lrcoords.2.2.2.2.2.2.2
    have hpos : (0:ℝ) ≤ 4224 * Real.sqrt 15 := by positivity
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨h1.ge, ?_⟩; rw [h1]; nlinarith [Real.sqrt_nonneg (15:ℝ)]
    · refine ⟨?_, ?_⟩ <;> rw [h2] <;> nlinarith [Real.sqrt_nonneg (15:ℝ)]
    · refine ⟨?_, ?_⟩ <;> rw [h3] <;> nlinarith [Real.sqrt_nonneg (15:ℝ)]
    · refine ⟨?_, ?_⟩ <;> rw [h4] <;> nlinarith [Real.sqrt_nonneg (15:ℝ)]
  exact convexHull_min hsub hconv

theorem piece_lBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ lAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ∧
    lAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ≤ 2112 * Real.sqrt 15 := by
  apply carrier_lBound
  apply Erdos634.PgramTiling22Bridge.pieceTri_subset_carrier ht
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

theorem piece_rBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ rAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ∧
    rAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ≤ 4224 * Real.sqrt 15 := by
  apply carrier_rBound
  apply Erdos634.PgramTiling22Bridge.pieceTri_subset_carrier ht
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

theorem lAff_homothety (v p : Plane) (r : ℝ) :
    lAff (AffineMap.homothety v r p) = r * lAff p + (1 - r) * lAff v := by
  rw [AffineMap.homothety_apply, AffineMap.map_vadd, vadd_eq_add]
  have h1 : lAff.linear (r • (p -ᵥ v)) = r * lAff p - r * lAff v := by
    rw [map_smul]
    show r * lFun (p -ᵥ v) = _
    have h2 : lFun (p -ᵥ v) = lAff p - lAff v := by
      show lFun (p - v) = _
      rw [map_sub]; rfl
    rw [h2]; ring
  rw [h1]; ring

theorem rAff_homothety (v p : Plane) (r : ℝ) :
    rAff (AffineMap.homothety v r p) = r * rAff p + (1 - r) * rAff v := by
  rw [AffineMap.homothety_apply, AffineMap.map_vadd, vadd_eq_add]
  have h1 : rAff.linear (r • (p -ᵥ v)) = r * rAff p - r * rAff v := by
    rw [map_smul]
    show r * rFun (p -ᵥ v) = _
    have h2 : rFun (p -ᵥ v) = rAff p - rAff v := by
      show rFun (p - v) = _
      rw [map_sub]; rfl
    rw [h2]; ring
  rw [h1]; ring

theorem lAff_vadd (p w : Plane) : lAff (w +ᵥ p) = lAff w + lAff p := by
  rw [AffineMap.map_vadd, vadd_eq_add]; rfl

theorem rAff_vadd (p w : Plane) : rAff (w +ᵥ p) = rAff w + rAff p := by
  rw [AffineMap.map_vadd, vadd_eq_add]; rfl

theorem scaledPiece_lBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ lAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ∧
    lAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ≤ 4224 * Real.sqrt 15 := by
  rw [Erdos634.Realizable.homothetyEquiv_apply, lAff_homothety, lAff_mkPt]
  have hb := piece_lBound ht i
  constructor <;> nlinarith [hb.1, hb.2]

theorem scaledPiece_rBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ rAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ∧
    rAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ≤ 8448 * Real.sqrt 15 := by
  rw [Erdos634.Realizable.homothetyEquiv_apply, rAff_homothety, rAff_mkPt]
  have hb := piece_rBound ht i
  constructor <;> nlinarith [hb.1, hb.2]

theorem mem_delta4_of_bounds (a b : ℝ)
    (hy0 : 0 ≤ b) (hy1 : b ≤ 48 * Real.sqrt 15)
    (hl : 0 ≤ 48 * Real.sqrt 15 * a - 176 * b)
    (hr : 48 * Real.sqrt 15 * a + 176 * b ≤ 16896 * Real.sqrt 15) :
    mkPt a b ∈ delta4.carrier := by
  have hD : (0:ℝ) < Erdos634.CertCoord.det3 0 0 352 0 176 (48 * Real.sqrt 15) := by
    show 0 < (352 - 0) * (48 * Real.sqrt 15 - 0) - (176 - 0) * (0 - 0)
    have : (0:ℝ) < 352 * (48 * Real.sqrt 15) := by positivity
    nlinarith
  have h0 : 0 ≤ Erdos634.CertCoord.det3 a b 352 0 176 (48 * Real.sqrt 15) := by
    show 0 ≤ (352 - a) * (48 * Real.sqrt 15 - b) - (176 - a) * (0 - b)
    nlinarith [Real.sqrt_nonneg (15:ℝ)]
  have h1 : 0 ≤ Erdos634.CertCoord.det3 0 0 a b 176 (48 * Real.sqrt 15) := by
    show 0 ≤ (a - 0) * (48 * Real.sqrt 15 - 0) - (176 - 0) * (b - 0)
    nlinarith
  have h2 : 0 ≤ Erdos634.CertCoord.det3 0 0 352 0 a b := by
    show 0 ≤ (352 - 0) * (b - 0) - (a - 0) * (0 - 0)
    nlinarith
  exact Erdos634.CertCoord.mem_carrier_of_dets hD h0 h1 h2

theorem column_piece_subset_delta4 {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles)
    (w : Plane) (hw0 : 0 ≤ yAff w) (hwy1 : yAff w ≤ 24 * Real.sqrt 15)
    (hwl : 0 ≤ lAff w) (hwr : rAff w ≤ 8448 * Real.sqrt 15) :
    (mapTri (AffineEquiv.constVAdd ℝ Plane w)
      (mapTri (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
        (Erdos634.PgramTiling22Bridge.pieceTri ht))).carrier ⊆ delta4.carrier := by
  apply carrier_subset_of_pts_mem
  intro k
  show (AffineEquiv.constVAdd ℝ Plane w)
    ((Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
      ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) ∈ delta4.carrier
  show w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k) ∈ delta4.carrier
  have hy := scaledPiece_yBound ht k
  have hl := scaledPiece_lBound ht k
  have hr := scaledPiece_rBound ht k
  have hyv : yAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) = yAff w +
      yAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) := yAff_vadd _ _
  have hlv : lAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) = lAff w +
      lAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) := lAff_vadd _ _
  have hrv : rAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) = rAff w +
      rAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) := rAff_vadd _ _
  have hpt : w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)
      = mkPt (xFun (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
          ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)))
        (yAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
          ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k))) := by
    ext j; fin_cases j
    · show _ = xFun _; rfl
    · show _ = yAff _; rfl
  rw [hpt]
  apply mem_delta4_of_bounds
  · rw [hyv]; linarith [hy.1]
  · rw [hyv]; linarith [hy.2, hwy1]
  · rw [show (48 * Real.sqrt 15 * xFun (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2
        (by norm_num) ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k))
        - 176 * yAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
          ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)))
        = lAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
          ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) from rfl]
    rw [hlv]; linarith [hl.1, hwl]
  · rw [show (48 * Real.sqrt 15 * xFun (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2
        (by norm_num) ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k))
        + 176 * yAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
          ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)))
        = rAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
          ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts k)) from rfl]
    rw [hrv]; linarith [hr.2, hwr]
end PackMod_22_02

section PackMod_22_03
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem irr_coord_eq_zero {s : ℝ} (hs : ¬ ∃ r : ℚ, s = r) {p q : ℤ}
    (h : (q : ℝ) * s + p = 0) : q = 0 ∧ p = 0 := by
  by_cases hq : q = 0
  · subst hq
    refine ⟨rfl, ?_⟩
    have : (p : ℝ) = 0 := by simpa using h
    exact_mod_cast this
  · exfalso
    apply hs
    have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    refine ⟨-(p : ℚ) / q, ?_⟩
    push_cast
    rw [eq_div_iff hq']
    linear_combination h

theorem Tri.four_detTri_sq_symm (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = (∑ k, T.oppLen k ^ 2) ^ 2 - 2 * ∑ k, T.oppLen k ^ 4 := by
  rw [T.four_detTri_sq, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

theorem Tri.sum_pow_perm' (T : Tri) (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    ∑ k, T.oppLen k ^ n = T.oppLen (σ 0) ^ n + T.oppLen (σ 1) ^ n + T.oppLen (σ 2) ^ n := by
  rw [← Equiv.sum_comp σ (fun k => T.oppLen k ^ n), Fin.sum_univ_three]

theorem Row12.sides (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β)
    (hP2 : D.target.angleAt 2 = 3 * α) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 0 < c ∧ 0 < D.target.oppLen 0 ∧
      a = s * c ∧ b = (1 - s ^ 2) * c ∧
      D.target.oppLen 2 = s * (3 - s ^ 2) * D.target.oppLen 0 ∧
      D.target.oppLen 1 = D.target.oppLen 0 := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, t3α⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, tβ, t3α] at lt0
  rw [hP1, hP2, tβ, t3α] at lt1
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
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
  have hq : 0 < 1 - 4 * u ^ 2 := by nlinarith
  have ha : a = 2 * u * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  have hcq : co * (1 - 4 * u ^ 2) ≠ 0 := (mul_pos hco hq).ne'
  have hY : Y = 2 * u * (3 - 4 * u ^ 2) * X :=
    mul_left_cancel₀ hcq (by linear_combination lt0)
  have hY1 : Y = 2 * u * (3 - 4 * u ^ 2) * X₁ :=
    mul_left_cancel₀ hcq (by linear_combination lt1)
  have hr : 2 * u * (3 - 4 * u ^ 2) ≠ 0 := by
    have : 0 < 3 - 4 * u ^ 2 := by nlinarith
    exact (mul_pos (mul_pos two_pos hs0) this).ne'
  have hX1 : X₁ = X := mul_left_cancel₀ hr (by linear_combination hY - hY1)
  refine ⟨2 * u, by linarith, by linarith, hc, hX, ?_, ?_, ?_, hX1⟩
  · rw [ha]
  · rw [hb]; ring
  · rw [hY]; ring

theorem Row12.setup (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β) :
    ∃ (s : ℝ) (M : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧
      (2 : ℤ) ∣ M - N ∧ |M| ≤ N ∧ 0 < M ∧
      (M : ℝ) * (a + b + c) = D.target.oppLen 2 + 2 * D.target.oppLen 0 ∧
      (M : ℝ) * c = D.target.oppLen 0 * (1 + s) ∧
      D.target.oppLen 2 = s * (3 - s ^ 2) * D.target.oppLen 0 ∧
      ((N : ℝ) + (M : ℝ) ^ 2) * s ^ 2 + 2 * N * s + (N - 3 * (M : ℝ) ^ 2) = 0 := by
  have hP2 : D.target.angleAt 2 = 3 * α := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  obtain ⟨-, M, -, hM2, -, hMN, -, hM⟩ := Row12.flux_identities D hα hrel h hP0 hP1 hP2
  obtain ⟨s, hs0, hs1, hc, hX, ha, hb, hY, hX1⟩ := Row12.sides D hrel h hP0 hP1 hP2
  have hs2lt : s ^ 2 < 1 := by
    have h' : s * s < s * 1 := mul_lt_mul_of_pos_left hs1 hs0
    have : s ^ 2 = s * s := sq s
    linarith
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
  rw [hX1] at hM
  have hMid : (M : ℝ) * (a + b + c) = D.target.oppLen 2 + 2 * D.target.oppLen 0 := by
    rw [hM]; ring
  set X := D.target.oppLen 0 with hXdef
  set Y := D.target.oppLen 2 with hYdef
  subst ha hb
  rw [hY] at hM
  
  have hpos : 0 < (2 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
  have hleg : (M : ℝ) * c = X * (1 + s) := by
    have e : (2 - s) * (1 + s) * ((M : ℝ) * c - X * (1 + s)) = 0 := by linear_combination hM
    rcases mul_eq_zero.mp e with e0 | e0
    · exact absurd e0 hpos.ne'
    · linarith
  have hM0 : 0 < M := by
    by_contra hm
    push Not at hm
    have hm' : (M : ℝ) ≤ 0 := by exact_mod_cast hm
    have : 0 < X * (1 + s) := mul_pos hX (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg hm' hc.le
    linarith
  
  have hA := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA, mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hX1, ← hXdef, ← hYdef, hY] at hT
  have hG : 0 < s ^ 2 * (1 - s ^ 2) ^ 2 * (4 - s ^ 2) := by
    have h1 : 0 < 1 - s ^ 2 := by linarith
    have h2 : 0 < 4 - s ^ 2 := by linarith
    exact mul_pos (mul_pos (pow_pos hs0 2) (pow_pos h1 2)) h2
  have key : (s ^ 2 * (1 - s ^ 2) ^ 2 * (4 - s ^ 2))
      * ((X ^ 2 * (3 - s ^ 2) - N * c ^ 2) * (X ^ 2 * (3 - s ^ 2) + N * c ^ 2)) = 0 := by
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hsum : 0 < X ^ 2 * (3 - s ^ 2) + N * c ^ 2 := by
    have : 0 < 3 - s ^ 2 := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hX 2) this)
      (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg c))
  have hAB : X ^ 2 * (3 - s ^ 2) = N * c ^ 2 := by
    rcases mul_eq_zero.mp key with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hsum.ne'
  have hquad : c ^ 2 * (((N : ℝ) + (M : ℝ) ^ 2) * s ^ 2 + 2 * N * s + (N - 3 * (M : ℝ) ^ 2)) = 0 := by
    linear_combination (-(1 + s) ^ 2) * hAB + (-(3 - s ^ 2) * ((M : ℝ) * c + X * (1 + s))) * hleg
  refine ⟨s, M, hs0, hs1, hc, rfl, rfl, hM2, hMN, hM0, hMid, hleg, hY, ?_⟩
  rcases mul_eq_zero.mp hquad with e | e
  · exact absurd e (pow_pos hc 2).ne'
  · exact e

theorem Row12.leg_coeff {s : ℝ} (hs : ¬ ∃ r : ℚ, s = r) (hs0 : 0 < s) {M : ℤ} {N : ℕ}
    (hq : ((N : ℝ) + (M : ℝ) ^ 2) * s ^ 2 + 2 * N * s + (N - 3 * (M : ℝ) ^ 2) = 0)
    {na nb nc : ℕ} (hw : (1 + s) * (na * s + nb * (1 - s ^ 2) + nc) = M) :
    2 * M * (N + M ^ 2) * na + 4 * M * N * nb = ((N : ℤ) + M ^ 2) ^ 2 := by
  have h1 : (1 + s) * ((((2 * M * (N + M ^ 2) * na + 4 * M * N * nb - (N + M ^ 2) ^ 2 : ℤ)) : ℝ) * s
      + (((4 * M * (N - M ^ 2) * nb + 2 * M * (N + M ^ 2) * nc - (N - M ^ 2) * (N + M ^ 2) : ℤ))
        : ℝ)) = 0 := by
    push_cast
    linear_combination (2 * (M : ℝ) * ((N : ℝ) + (M : ℝ) ^ 2)) * hw
      + (-(M : ℝ) ^ 2 + 2 * M * nb * s + 2 * M * nb - N) * hq
  have hE := (mul_eq_zero.mp h1).resolve_left (by linarith)
  obtain ⟨hB, -⟩ := irr_coord_eq_zero hs hE
  linear_combination hB

theorem Row12.base_coeff {s : ℝ} (hs : ¬ ∃ r : ℚ, s = r) (hs0 : 0 < s) {M : ℤ} {N : ℕ}
    (hq : ((N : ℝ) + (M : ℝ) ^ 2) * s ^ 2 + 2 * N * s + (N - 3 * (M : ℝ) ^ 2) = 0)
    {ma mb mc : ℕ} (hw : (1 + s) * (ma * s + mb * (1 - s ^ 2) + mc) = M * s * (3 - s ^ 2)) :
    M * (N + M ^ 2) * ma + 2 * M * N * mb = (N : ℤ) * (M ^ 2 - N) := by
  have h1 : (1 + s) * ((((M * (N + M ^ 2) * ma + 2 * M * N * mb - N * (M ^ 2 - N) : ℤ)) : ℝ) * s
      + (((2 * M * (N - M ^ 2) * mb + M * (N + M ^ 2) * mc - N * (3 * M ^ 2 - N) : ℤ)) : ℝ))
      = 0 := by
    push_cast
    linear_combination ((M : ℝ) * ((N : ℝ) + (M : ℝ) ^ 2)) * hw
      + (-(M : ℝ) ^ 2 * s + M * mb * s + M * mb + N) * hq
  have hE := (mul_eq_zero.mp h1).resolve_left (by linarith)
  obtain ⟨hB, -⟩ := irr_coord_eq_zero hs hE
  linear_combination hB

theorem Row12.words (D : CongruentDissection N) {α β a b c : ℝ}
    (h : D.model.ThreeAlphaData α β a b c) {s : ℝ} {M : ℤ} (hc : 0 < c) (ha : a = s * c)
    (hb : b = (1 - s ^ 2) * c) (hleg : (M : ℝ) * c = D.target.oppLen 0 * (1 + s))
    (hY : D.target.oppLen 2 = s * (3 - s ^ 2) * D.target.oppLen 0) :
    (∃ na nb nc : ℕ, (1 + s) * (na * s + nb * (1 - s ^ 2) + nc) = M) ∧
    (∃ ma mb mc : ℕ, (1 + s) * (ma * s + mb * (1 - s ^ 2) + mc) = M * s * (3 - s ^ 2)) := by
  obtain ⟨na, nb, nc, hwl⟩ := D.side_word_threeAlpha h 0
  obtain ⟨ma, mb, mc, hwb⟩ := D.side_word_threeAlpha h 2
  rw [ha, hb] at hwl hwb
  constructor
  · refine ⟨na, nb, nc, mul_left_cancel₀ hc.ne' ?_⟩
    linear_combination (-(1 + s)) * hwl - hleg
  · refine ⟨ma, mb, mc, mul_left_cancel₀ hc.ne' ?_⟩
    linear_combination (-(1 + s)) * hwb + (1 + s) * hY - s * (3 - s ^ 2) * hleg

theorem Row12.case_a (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β) :
    ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) = D.target.oppLen 2 + 2 * D.target.oppLen 0 ∧
      (M ^ 2 < N → ∃ r : ℚ, a = (r : ℝ) * c) := by
  obtain ⟨s, M, hs0, hs1, hc, ha, hb, -, -, hM0, hMid, hleg, hY, hq⟩ :=
    Row12.setup D hα hrel h hP0 hP1
  refine ⟨M, hM0, hMid, fun hlt => ?_⟩
  by_contra hrat
  have hirr : ¬ ∃ r : ℚ, s = r := fun ⟨r, hr⟩ => hrat ⟨r, by rw [ha, hr]⟩
  obtain ⟨-, ma, mb, mc, hw2⟩ := Row12.words D h hc ha hb hleg hY
  have hB := Row12.base_coeff hirr hs0 hq hw2
  have h1 : 0 ≤ M * (N + M ^ 2) * ma :=
    mul_nonneg (mul_nonneg hM0.le (by positivity)) (Nat.cast_nonneg ma)
  have h2 : 0 ≤ 2 * M * N * mb :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0.le) (Nat.cast_nonneg N)) (Nat.cast_nonneg mb)
  have h3 : (N : ℤ) * (M ^ 2 - N) < 0 := by
    have hN0 : (0 : ℤ) < N := lt_of_le_of_lt (sq_nonneg M) hlt
    exact mul_neg_of_pos_of_neg hN0 (by linarith)
  linarith

theorem Row12.prime_rational (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β) (hN : N.Prime) :
    ∃ r : ℚ, a = (r : ℝ) * c := by
  obtain ⟨s, M, hs0, hs1, hc, ha, hb, -, hMN, hM0, -, hleg, hY, hq⟩ :=
    Row12.setup D hα hrel h hP0 hP1
  by_contra hrat
  have hirr : ¬ ∃ r : ℚ, s = r := fun ⟨r, hr⟩ => hrat ⟨r, by rw [ha, hr]⟩
  obtain ⟨⟨na, nb, nc, hw1⟩, ⟨ma, mb, mc, hw2⟩⟩ := Row12.words D h hc ha hb hleg hY
  have hL := Row12.leg_coeff hirr hs0 hq hw1
  have hB := Row12.base_coeff hirr hs0 hq hw2
  
  have hdvd : M ∣ (N : ℤ) ^ 2 :=
    ⟨2 * (N + M ^ 2) * na + 4 * N * nb - 2 * N * M - M ^ 3, by linear_combination (-1 : ℤ) * hL⟩
  have hN2 : 2 ≤ N := hN.two_le
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM0.le
  have hmN : m ≤ N := by
    rw [abs_of_nonneg (by positivity)] at hMN; exact_mod_cast hMN
  have hmdvd : m ∣ N ^ 2 := by exact_mod_cast hdvd
  
  obtain ⟨i, hi, hmi⟩ := (Nat.dvd_prime_pow hN).mp hmdvd
  interval_cases i
  · 
    rw [pow_zero] at hmi
    rw [hmi] at hB
    push_cast at hB
    have hN2z : (2 : ℤ) ≤ N := by exact_mod_cast hN2
    have h1 : (0 : ℤ) ≤ (N + 1) * ma := by positivity
    have h2 : (0 : ℤ) ≤ 2 * N * mb := by positivity
    have h4 : (2 : ℤ) * N ≤ N * N := mul_le_mul_of_nonneg_right hN2z (by positivity)
    have h5 : (N : ℤ) * (1 - N) = N - N * N := by ring
    linarith
  · 
    rw [pow_one] at hmi
    rw [hmi] at hq
    push_cast at hq
    have hN0 : (0 : ℝ) < N := by linarith
    have e : (N : ℝ) * ((1 + (N : ℝ)) * s ^ 2 + 2 * s + (1 - 3 * N)) = 0 := by
      linear_combination hq
    have e2 := (mul_eq_zero.mp e).resolve_left hN0.ne'
    have hs2lt : s ^ 2 < 1 := by
      have h' : s * s < s * 1 := mul_lt_mul_of_pos_left hs1 hs0
      have : s ^ 2 = s * s := sq s
      linarith
    have h3 : 0 ≤ ((N : ℝ) - 2) * (3 - s ^ 2) := mul_nonneg (by linarith) (by linarith)
    have e3 : 3 * s ^ 2 + 2 * s - 5 = ((N : ℝ) - 2) * (3 - s ^ 2) := by linear_combination e2
    linarith
  · 
    rw [hmi, sq] at hmN
    have : N * 2 ≤ N * N := Nat.mul_le_mul_left N hN2
    linarith

end Erdos634.Geometry
end PackMod_22_03

section PackMod_22_04
open scoped Classical
open Finset

namespace Erdos634.Geometry

namespace Row5Hr0

variable {N : ℕ}

noncomputable abbrev G1 (D : CongruentDissection N) (α : ℝ)
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) : GridChar ℝ :=
  wAt α hα 0 (D.target.leftUnit 0).angle

theorem g1_sq (D : CongruentDissection N) {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) :
    ∀ l ∈ (G1 D α hα).L, (G1 D α hα).chi l * (G1 D α hα).chi l = 1 :=
  wAt_sq _ _ _ _

theorem tile_angles_mem (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c) (i : Fin N) :
    ∀ k, (((D.tile i).angleAt k : ℝ) : Real.Angle) ∈ (G1 D α hα).L := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).exists_perm
  intro k
  rw [(hσ k).1]
  exact D.model.sixty_angles_mem hα h 0 _ _

theorem chi_c (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (anc : Real.Angle) :
    (wAt α hα 0 anc).chi ((Real.pi - Real.pi / 3 : ℝ) : Real.Angle) = 1 := by
  rw [show Real.pi - Real.pi / 3 = ((2 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α by
    push_cast; ring, wAt_chi, if_pos (by decide)]

theorem chi_a (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (anc : Real.Angle) :
    (wAt α hα 0 anc).chi ((Real.pi - α : ℝ) : Real.Angle) = -1 := by
  rw [show Real.pi - α = ((3 : ℤ) : ℝ) * (Real.pi / 3) + ((-1 : ℤ) : ℝ) * α by
    push_cast; ring, wAt_chi, if_neg (by decide)]

theorem chi_b (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (anc : Real.Angle) :
    (wAt α hα 0 anc).chi ((Real.pi - (2 * Real.pi / 3 - α) : ℝ) : Real.Angle) = -1 := by
  rw [show Real.pi - (2 * Real.pi / 3 - α) = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((1 : ℤ) : ℝ) * α by
    push_cast; ring, wAt_chi, if_neg (by decide)]

theorem target_flux (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) :
    D.target.flux (G1 D α hα).weight = 3 * D.target.oppLen 0 := by
  set G := G1 D α hα
  have e3 : Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α := by push_cast; ring
  have htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ G.L := by
    intro k; rw [hP k, e3]; exact wAt_mem _ _ _ _ _ _
  have hchi : G.chi ((Real.pi / 3 : ℝ) : Real.Angle) = -1 := by
    rw [e3, wAt_chi, if_neg (by decide)]
  obtain ⟨e1, e2, -⟩ := Row5.equilateral_boundary D hα 0
    (fun k => D.model.sixty_angles_mem hα h 0 _ k) hP
  have hPK : G.paperK D.target = 3 * D.target.oppLen 0 := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP 0, hP 1, hP 2, hchi, e1, e2]
    ring
  rw [D.target.flux_eq_of_anchor G (g1_sq D hα) htarget 0 rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, hP 2, hchi, hPK]
  ring

theorem tile_flux_eq (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) (hNp : N.Prime) (hN3 : 3 < N) :
    ∀ i, (D.tile i).flux (G1 D α hα).weight = a + b - c := by
  set G := G1 D α hα
  set M := a + b - c with hMdef
  obtain ⟨m₁, m₂, -, -, -, -, -, -, hSeq1, -, -, -, -, hpin⟩ := Row5.theoremE_sixty D hα h hP
  obtain ⟨hm1, -⟩ := hpin hNp hN3
  subst hm1
  have hNM : (N : ℝ) * M = 3 * D.target.oppLen 0 := by exact_mod_cast hSeq1
  have hS0 : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNp.pos
  have hM0 : 0 < M := by
    by_contra hc; push Not at hc
    have : (N : ℝ) * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0.le hc
    linarith
  have hK : G.tileValue D.model = -M := sixty_tileValue_one D.model hα h
  have hpm : ∀ i, (D.tile i).flux G.weight = M ∨ (D.tile i).flux G.weight = -M := by
    intro i
    have := (D.tile i).flux_grid_pm G (g1_sq D hα) (tile_angles_mem D hα h i)
    rw [G.tileValue_congr (D.tiles_congruent i), hK, neg_neg] at this
    exact this.symm
  let ε : Fin N → ℤ := fun i => if (D.tile i).flux G.weight = M then 1 else -1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := by
    intro i; by_cases hi : (D.tile i).flux G.weight = M
    · left; exact if_pos hi
    · right; exact if_neg hi
  have hεv : ∀ i, (D.tile i).flux G.weight = (ε i : ℝ) * M := by
    intro i; by_cases hi : (D.tile i).flux G.weight = M
    · rw [show ε i = 1 from if_pos hi]; push_cast; rw [one_mul, hi]
    · rw [show ε i = -1 from if_neg hi]; push_cast
      rcases hpm i with h1 | h1
      · exact absurd h1 hi
      · rw [h1, neg_one_mul]
  have hsum : (∑ i, (ε i : ℝ)) * M = (N : ℝ) * M := by
    rw [Finset.sum_mul, ← Finset.sum_congr rfl fun i _ => hεv i,
      D.flux_cancel G.weight G.weight_odd, target_flux D hα h hP, hNM]
  have hsumR : (∑ i, (ε i : ℝ)) = (N : ℝ) := mul_right_cancel₀ hM0.ne' hsum
  have hsumZ : ∑ i, ε i = (N : ℤ) := by exact_mod_cast hsumR
  have hall := uniform_sign_pos ε hε hsumZ
  intro i
  rw [hεv i, hall i]; push_cast; ring

theorem edgeSign_eq_neg_one (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) (hNp : N.Prime) (hN3 : 3 < N)
    (i : Fin N) (k : Fin 3) : (G1 D α hα).edgeSign (D.tile i) k = -1 := by
  set G := G1 D α hα
  have hf := (D.tile i).flux_eq_edgeSign G (g1_sq D hα) (tile_angles_mem D hα h i) k
  have hK : G.tileValue D.model = -(a + b - c) := sixty_tileValue_one D.model hα h
  rw [G.tileValue_congr (D.tiles_congruent i), hK,
    tile_flux_eq D hα h hP hNp hN3 i] at hf
  obtain ⟨m₁, m₂, -, -, -, -, -, -, hSeq1, -, -, -, -, hpin⟩ := Row5.theoremE_sixty D hα h hP
  obtain ⟨hm1, -⟩ := hpin hNp hN3
  subst hm1
  have hS0 : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNp.pos
  have hNM : (N : ℝ) * (a + b - c) = 3 * D.target.oppLen 0 := by exact_mod_cast hSeq1
  have hM0 : a + b - c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hNM; linarith
  have : (G.edgeSign (D.tile i) k + 1) * (a + b - c) = 0 := by linear_combination hf
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · exact absurd h1 hM0

theorem side_edge_len (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) (hNp : N.Prime) (hN3 : 3 < N)
    (e : Fin N × Fin 3) (he : e ∈ D.toDissection.sideEdges 0) :
    D.toDissection.eLen e = a ∨ D.toDissection.eLen e = b := by
  set G := G1 D α hα
  have hsub : D.toDissection.eSet e ⊆ D.target.edge 0 := (Finset.mem_filter.mp he).2
  have hdir := D.toDissection.eDir_of_side hsub
  have hw : G.weight ((D.tile e.1).leftUnit e.2) = 1 := by
    have : (D.tile e.1).leftUnit e.2 = D.target.leftUnit 0 := hdir
    unfold GridChar.weight; rw [this]; exact G.val_anchor
  have hs := edgeSign_eq_neg_one D hα h hP hNp hN3 e.1 e.2
  unfold GridChar.edgeSign at hs
  rw [hw, mul_one] at hs
  
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent e.1).exists_perm
  obtain ⟨τ, h0, o0, h1, o1, h2, o2⟩ := h
  have hlen : D.toDissection.eLen e = (D.tile e.1).oppLen (e.2 + 2) := by
    unfold Dissection.eLen Tri.oppLen
    have k1 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    have k2 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    rw [k1, k2]
  obtain ⟨m, hm⟩ := τ.surjective (σ (e.2 + 2))
  rw [hlen, (hσ _).2, ← hm]
  rw [(hσ _).1, ← hm] at hs
  have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases hm3 with rfl | rfl | rfl
  · exact Or.inl o0
  · exact Or.inr o1
  · rw [h2, chi_c] at hs; norm_num at hs

theorem side_decomposition_r0 (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) (hNp : N.Prime) (hN3 : 3 < N) :
    ∃ p q : ℕ, dist (D.target.pts 0) (D.target.pts 1) = (p : ℝ) * a + (q : ℝ) * b := by
  set s := D.toDissection.sideEdges 0
  set len := D.toDissection.eLen
  have hsum := D.toDissection.side_len_sum 0
  rw [show (0 : Fin 3) + 1 = 1 from rfl] at hsum
  refine ⟨(s.filter fun e => len e = a).card, (s.filter fun e => ¬ len e = a).card, ?_⟩
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun e => len e = a)]
  have hA : ∑ e ∈ s.filter (fun e => len e = a), len e
      = ((s.filter fun e => len e = a).card : ℝ) * a := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
      Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ e ∈ s.filter (fun e => ¬ len e = a), len e
      = ((s.filter fun e => ¬ len e = a).card : ℝ) * b := by
    rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
    have hm := Finset.mem_filter.mp he
    exact (side_edge_len D hα h hP hNp hN3 e hm.1).resolve_left hm.2
  rw [hA, hB]

theorem Row5.theoremE_sixty_full (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) : ¬ (N.Prime ∧ 3 < N) := by
  rintro ⟨hNp, hN3⟩
  obtain ⟨hab2, -, hfin2⟩ := Row5.sixty_closedForms D hα h hP hNp hN3
  obtain ⟨p, q, hpq⟩ := side_decomposition_r0 D hα h hP hNp hN3
  obtain ⟨-, e2, -⟩ := Row5.equilateral_boundary D hα 0
    (fun k => D.model.sixty_angles_mem hα h 0 _ k) hP
  have hd : dist (D.target.pts 0) (D.target.pts 1) = D.target.oppLen 0 := by
    rw [← e2]; unfold Tri.oppLen; rfl
  rw [hd] at hpq
  exact Row5.sixty_forces_not_gt_three hNp hN3 hab2 hfin2 (D.target.oppLen_pos 0)
    (p : ℤ) (q : ℤ) 0 (by positivity) (by positivity) (by rw [hpq]; push_cast; ring) rfl

example (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (anc : Real.Angle) :
    (wAt α hα 0 anc).chi ((Real.pi - Real.pi / 3 : ℝ) : Real.Angle)
      ≠ (wAt α hα 0 anc).chi ((Real.pi - α : ℝ) : Real.Angle) := by
  rw [chi_c, chi_a]; norm_num

end Row5Hr0

end Erdos634.Geometry
end PackMod_22_04

section PackMod_22_05
namespace Erdos634.WallInjective

open Erdos634.Geometry Erdos634.OrientBridge Erdos634.ChainInstance

theorem affine_sub (g : Plane →ᵃ[ℝ] ℝ) (x y : Plane) : g y - g x = g.linear (y - x) := by
  have h : y = (y - x) +ᵥ x := by simp [vadd_eq_add]
  rw [h, g.map_vadd]; simp

theorem dir_injOn_wall (g : Plane →ᵃ[ℝ] ℝ) (dir : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0) :
    Set.InjOn dir {y : Plane | g y = c} := by
  intro x hx y hy hxy
  have h1 : g.linear (y - x) = 0 := by
    rw [← affine_sub g x y, hx, hy]; ring
  have h2 : dir (y - x) = 0 := by
    rw [map_sub, hxy]; ring
  have := hker _ h1 h2
  have : y = x := by
    have := sub_eq_zero.mp this
    exact this
  exact this.symm

theorem coord_pos_of_lineMap (T : Tri) (k : Fin 3) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < T.basis.coord (k + 1) (AffineMap.lineMap (T.pts (k + 1)) (T.pts (k + 2)) t) ∧
    0 < T.basis.coord (k + 2) (AffineMap.lineMap (T.pts (k + 1)) (T.pts (k + 2)) t) := by
  have hne : (k + 1) ≠ (k + 2) := by
    intro h
    have : (1 : Fin 3) = 2 := by
      have := congrArg (fun z => z - k) h; simpa using this
    exact absurd this (by decide)
  have hself : ∀ i : Fin 3, T.basis.coord i (T.pts i) = 1 := by
    intro i; have h := T.basis.coord_apply i i; simp only [if_pos rfl] at h; exact h
  have hother : ∀ i j : Fin 3, i ≠ j → T.basis.coord i (T.pts j) = 0 := by
    intro i j h; have := T.basis.coord_apply i j; simp only [if_neg h] at this; exact this
  constructor
  · have := AffineMap.apply_lineMap (T.basis.coord (k + 1)) (T.pts (k + 1)) (T.pts (k + 2)) t
    rw [this, hself (k + 1), hother (k + 1) (k + 2) hne]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    linarith
  · have := AffineMap.apply_lineMap (T.basis.coord (k + 2)) (T.pts (k + 1)) (T.pts (k + 2)) t
    rw [this, hself (k + 2), hother (k + 2) (k + 1) (Ne.symm hne)]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    linarith

theorem g_const_on_wall_edge (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (m : Fin 3)
    (h1 : g (T.pts m) = c) (h2 : g (T.pts (m + 1)) = c) {x : Plane} (hx : x ∈ T.edge m) :
    g x = c := by
  rw [Tri.edge] at hx
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hx' : u • T.pts m + v • T.pts (m + 1)
      = AffineMap.lineMap (T.pts m) (T.pts (m + 1)) v := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
    have : u = 1 - v := by linarith
    rw [this]; module
  rw [hx', AffineMap.apply_lineMap, h1, h2]
  simp

theorem shadow_nondegenerate {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (i : Fin N) (m : Fin 3) (h1 : g ((D.tile i).pts m) = c) (h2 : g ((D.tile i).pts (m + 1)) = c) :
    edgePos D dir (i, m) < edgeEnd D dir (i, m) := by
  have hne : (D.tile i).pts m ≠ (D.tile i).pts (m + 1) := by
    intro h
    have : m = m + 1 := (D.tile i).indep.injective h
    omega
  have hdir : dir ((D.tile i).pts m) ≠ dir ((D.tile i).pts (m + 1)) := by
    intro h
    exact hne (dir_injOn_wall g dir c hker (by exact h1) (by exact h2) h)
  unfold edgePos edgeEnd
  rcases lt_or_gt_of_ne hdir with h | h
  · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h

theorem pull_back {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ) (a : Fin N) (b : Fin 3) (t : ℝ)
    (hlt : edgePos D dir (a, b) < t) (hgt : t < edgeEnd D dir (a, b)) :
    ∃ x ∈ (D.tile a).edge b, dir x = t ∧ x ≠ (D.tile a).pts b ∧ x ≠ (D.tile a).pts (b + 1) := by
  have hmem : t ∈ Set.Icc (edgePos D dir (a, b)) (edgeEnd D dir (a, b)) :=
    ⟨le_of_lt hlt, le_of_lt hgt⟩
  rw [← edge_image_eq_Icc] at hmem
  obtain ⟨x, hx, hxt⟩ := hmem
  have hends : (dir ((D.tile a).pts b) = edgePos D dir (a, b) ∧
      dir ((D.tile a).pts (b+1)) = edgeEnd D dir (a, b)) ∨
      (dir ((D.tile a).pts b) = edgeEnd D dir (a, b) ∧
      dir ((D.tile a).pts (b+1)) = edgePos D dir (a, b)) := by
    unfold edgePos edgeEnd
    rcases le_total (dir ((D.tile a).pts b)) (dir ((D.tile a).pts (b+1))) with h | h
    · exact Or.inl ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
    · exact Or.inr ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
  refine ⟨x, hx, hxt, ?_, ?_⟩
  · intro hcon
    rw [hcon] at hxt
    rcases hends with ⟨e1, _⟩ | ⟨e1, _⟩
    · rw [e1] at hxt; linarith
    · rw [e1] at hxt; linarith
  · intro hcon
    rw [hcon] at hxt
    rcases hends with ⟨_, e2⟩ | ⟨_, e2⟩
    · rw [e2] at hxt; linarith
    · rw [e2] at hxt; linarith

theorem fin_shift : ∀ m : Fin 3, m + 2 + 1 = m ∧ m + 2 + 2 = m + 1 := by decide

theorem shadows_disjoint {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (dir : Plane →ₗ[ℝ] ℝ)
    (c : ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (i j : Fin N) (hij : i ≠ j) (m n : Fin 3)
    (hi1 : g ((D.tile i).pts m) = c) (hi2 : g ((D.tile i).pts (m + 1)) = c)
    (hi3 : g ((D.tile i).pts (m + 2)) < c)
    (hj1 : g ((D.tile j).pts n) = c) (hj2 : g ((D.tile j).pts (n + 1)) = c)
    (hj3 : g ((D.tile j).pts (n + 2)) < c) :
    edgeEnd D dir (i, m) ≤ edgePos D dir (j, n) ∨
      edgeEnd D dir (j, n) ≤ edgePos D dir (i, m) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hi := shadow_nondegenerate D g dir c hker i m hi1 hi2
  have hj := shadow_nondegenerate D g dir c hker j n hj1 hj2
  obtain ⟨t, ht1, ht2⟩ : ∃ t, max (edgePos D dir (i, m)) (edgePos D dir (j, n)) < t ∧
      t < min (edgeEnd D dir (i, m)) (edgeEnd D dir (j, n)) := by
    refine exists_between ?_
    rcases max_cases (edgePos D dir (i, m)) (edgePos D dir (j, n)) with ⟨he, _⟩ | ⟨he, _⟩ <;>
      rcases min_cases (edgeEnd D dir (i, m)) (edgeEnd D dir (j, n)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      rw [he, hm] <;> first | exact hi | exact hj | linarith
  rw [max_lt_iff] at ht1
  rw [lt_min_iff] at ht2
  obtain ⟨x, hxe, hxt, hxa, hxb⟩ := pull_back D dir i m t ht1.1 ht2.1
  obtain ⟨y, hye, hyt, hya, hyb⟩ := pull_back D dir j n t ht1.2 ht2.2
  
  have hgx : g x = c := g_const_on_wall_edge (D.tile i) g c m hi1 hi2 hxe
  have hgy : g y = c := g_const_on_wall_edge (D.tile j) g c n hj1 hj2 hye
  have hxy : x = y := dir_injOn_wall g dir c hker (by exact hgx) (by exact hgy) (by rw [hxt, hyt])
  
  have hpos : ∀ (a : Fin N) (b : Fin 3) (z : Plane), z ∈ (D.tile a).edge b →
      z ≠ (D.tile a).pts b → z ≠ (D.tile a).pts (b + 1) →
      0 < (D.tile a).basis.coord b z ∧ 0 < (D.tile a).basis.coord (b + 1) z := by
    intro a b z hz hz1 hz2
    rw [Tri.edge] at hz
    obtain ⟨u, hu0, hu1, rfl⟩ := Erdos634.WallEdges.mem_segment_interior hz hz1 hz2
    obtain ⟨hs1, hs2⟩ := fin_shift b
    have := coord_pos_of_lineMap (D.tile a) (b + 2) u hu0 hu1
    rw [hs1, hs2] at this
    exact this
  obtain ⟨hxp1, hxp2⟩ := hpos i m x hxe hxa hxb
  obtain ⟨hyp1, hyp2⟩ := hpos j n y hye hya hyb
  obtain ⟨hs1i, hs2i⟩ := fin_shift m
  obtain ⟨hs1j, hs2j⟩ := fin_shift n
  refine Erdos634.WallSide.no_wall_contact D g c i j hij (m + 2) (n + 2) x
    ((D.tile i).edge_subset_carrier m hxe) (hxy ▸ (D.tile j).edge_subset_carrier n hye)
    (by rw [hs1i]; exact hi1) (by rw [hs2i]; exact hi2) hi3
    (by rw [hs1j]; exact hj1) (by rw [hs2j]; exact hj2) hj3
    (by rw [hs1i]; exact hxp1) (by rw [hs2i]; exact hxp2)
    (by rw [hs1j, hxy]; exact hyp1) (by rw [hs2j, hxy]; exact hyp2)

end Erdos634.WallInjective
end PackMod_22_05

section PackMod_22_06
namespace Erdos634.BaseChain

open Erdos634.Geometry Erdos634.OrientBridge Erdos634.ChainInstance Set

noncomputable def wallList {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) :
    List (Fin N × Fin 3) :=
  open Classical in
  (Finset.univ : Finset (Fin N × Fin 3)).toList.filter
    (fun p => decide (Erdos634.WallEdges.WallEdge D g c p))

theorem wallList_nodup {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) :
    (wallList D g c).Nodup := by
  classical
  exact List.Nodup.filter _ (Finset.univ.nodup_toList)

theorem mem_wallList {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (p : Fin N × Fin 3) : p ∈ wallList D g c ↔ Erdos634.WallEdges.WallEdge D g c p := by
  classical
  simp [wallList, List.mem_filter]

theorem base_chain_reach {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (E : ℕ → Fin N × Fin 3)
    (hmono : ∀ i j, i ≤ j → j < (wallList D g c).length →
      edgePos D dir (E i) ≤ edgePos D dir (E j))
    (hmem : ∀ i < (wallList D g c).length, E i ∈ wallList D g c)
    (hsurj : ∀ x ∈ wallList D g c, ∃ i < (wallList D g c).length, E i = x)
    (k : ℕ) (hk1 : k + 1 < (wallList D g c).length) :
    ∃ j ≤ k, edgePos D dir (E (k + 1)) ≤ edgeEnd D dir (E j) := by
  classical
  set n := (wallList D g c).length with hn
  have hedge_sub : ∀ p : Fin N × Fin 3, p ∈ wallList D g c →
      dir '' ((D.tile p.1).edge p.2) ⊆ uIcc (dir a) (dir b) := by
    intro p hp
    have hw := (mem_wallList D g c p).mp hp
    have himg : dir '' (segment ℝ a b) = uIcc (dir a) (dir b) := by
      have h := image_segment ℝ dir.toAffineMap a b
      simp only [LinearMap.coe_toAffineMap] at h
      rw [h, segment_eq_uIcc]
    rw [← himg]
    rintro y ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hxt : x ∈ (D.tile p.1).carrier :=
      (D.tile p.1).edge_subset_carrier p.2 (by rw [Tri.edge]; exact hx)
    have hxc : g x = c := by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
      have hx' : u • (D.tile p.1).pts p.2 + v • (D.tile p.1).pts (p.2 + 1)
          = AffineMap.lineMap ((D.tile p.1).pts p.2) ((D.tile p.1).pts (p.2+1)) v := by
        rw [AffineMap.lineMap_apply]
        simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
        have : u = 1 - v := by linarith
        rw [this]; module
      rw [hx', AffineMap.apply_lineMap, hw.1, hw.2]
      simp
    exact hface x (Erdos634.BaseSelection.tile_subset_target D p.1 hxt) hxc
  refine Erdos634.ChainInstance.consecutive_edges_meet D dir n E (dir a ⊓ dir b) (dir a ⊔ dir b)
    k hk1 ?_ ?_ (fun i j hij hj => hmono i j hij hj)
  · have hcov := Erdos634.ShadowCover.shadow_cover D g c dir hwall a b hab hbase hline
    rw [uIcc] at hcov
    intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hcov hy)
    obtain ⟨i, hi, rfl⟩ := hsurj p ((mem_wallList D g c p).mpr hp)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, by
      rw [edge_image_eq_Icc]; exact hyp⟩
  · intro j hj
    have := hedge_sub (E j) (hmem j hj)
    rwa [uIcc] at this

theorem base_chain_consecutive_meet {N : ℕ} (hN : 0 < N) (D : Dissection N)
    (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (dir : Plane →ₗ[ℝ] ℝ)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b) :
    ∃ E : ℕ → Fin N × Fin 3, ∀ k, k + 1 < (wallList D g c).length →
      ∃ j ≤ k, edgePos D dir (E (k + 1)) ≤ edgeEnd D dir (E j) := by
  classical
  haveI : Inhabited (Fin N × Fin 3) := ⟨(⟨0, hN⟩, 0)⟩
  obtain ⟨E, hmono, hmem, hsurj, _hinj⟩ :=
    Erdos634.ChainEnum.exists_sorted_enum (wallList D g c) (fun p => edgePos D dir p)
      (wallList_nodup D g c)
  exact ⟨E, fun k hk1 =>
    base_chain_reach D g c dir hwall a b hab hbase hline hface E hmono hmem hsurj k hk1⟩

end Erdos634.BaseChain
end PackMod_22_06

section PackMod_22_07
open scoped Classical

namespace Erdos634.Draft.R8F3PrimeAreaFormula

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem target_F3prime_four_det_sq {α a b c ν : ℝ} (T : Tri) (h : T.F3PrimeData α a b c ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 =
      27 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (2 * a + b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  linear_combination hM -
    ν ^ 4 * (c ^ 6 - (7 * a ^ 2 + 7 * a * b + b ^ 2) * c ^ 4
      - 9 * a ^ 2 * (a + b) ^ 2 * c ^ 2
      - 27 * a ^ 2 * (a + b) ^ 2 * (3 * a ^ 2 + 3 * a * b + b ^ 2)) * hc2

theorem F3prime_area_formula {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F3PrimeData α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) :
    (N : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2 =
      (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := Erdos634.Draft.ThmIso.model_four_det_sq D.model hm
  have htgt_det := target_F3prime_four_det_sq D.target ht hc2
  have key : 27 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (2 * a + b) ^ 2 =
      3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  have hν4_eq : 9 * ν ^ 4 * (a + b) ^ 2 * (2 * a + b) ^ 2 = (N : ℝ) ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 * b ^ 2 ≠ 0) (by linear_combination key)
  have h_sq_eq : (3 * ν ^ 2 * (a + b) * (2 * a + b)) ^ 2 = (N : ℝ) ^ 2 := by
    have : (3 * ν ^ 2 * (a + b) * (2 * a + b)) ^ 2 =
        9 * ν ^ 4 * (a + b) ^ 2 * (2 * a + b) ^ 2 := by ring
    rw [this, hν4_eq]
  have hLpos : (0 : ℝ) ≤ 3 * ν ^ 2 * (a + b) * (2 * a + b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.R8F3PrimeAreaFormula
end PackMod_22_07

section PackMod_22_08
open scoped Classical

namespace Erdos634.Draft.R8F3AreaFormula

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem target_F3_four_det_sq {α a b c ν : ℝ} (T : Tri) (h : T.F3Data α a b c ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 =
      27 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (a + 2 * b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  linear_combination hM -
    ν ^ 4 * (c ^ 6 - (a ^ 2 + 7 * a * b + 7 * b ^ 2) * c ^ 4
      - 9 * b ^ 2 * (a + b) ^ 2 * c ^ 2
      - 27 * b ^ 2 * (a + b) ^ 2 * (a ^ 2 + 3 * a * b + 3 * b ^ 2)) * hc2

theorem F3_area_formula {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F3Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) :
    (N : ℝ) = 3 * ν ^ 2 * (a + b) * (a + 2 * b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2 =
      (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := Erdos634.Draft.ThmIso.model_four_det_sq D.model hm
  have htgt_det := target_F3_four_det_sq D.target ht hc2
  have key : 27 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (a + 2 * b) ^ 2 =
      3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  have hν4_eq : 9 * ν ^ 4 * (a + b) ^ 2 * (a + 2 * b) ^ 2 = (N : ℝ) ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 * b ^ 2 ≠ 0) (by linear_combination key)
  have h_sq_eq : (3 * ν ^ 2 * (a + b) * (a + 2 * b)) ^ 2 = (N : ℝ) ^ 2 := by
    have : (3 * ν ^ 2 * (a + b) * (a + 2 * b)) ^ 2 =
        9 * ν ^ 4 * (a + b) ^ 2 * (a + 2 * b) ^ 2 := by ring
    rw [this, hν4_eq]
  have hLpos : (0 : ℝ) ≤ 3 * ν ^ 2 * (a + b) * (a + 2 * b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.R8F3AreaFormula
end PackMod_22_08

section PackMod_22_09
open scoped Classical

namespace Erdos634.Draft.R8F2AreaFormula

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem target_F2_four_det_sq {α a b c ν : ℝ} (T : Tri) (h : T.F2Data α a b c ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 =
      3 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + 2 * b) ^ 2 * (2 * a + b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  linear_combination hM +
    ν ^ 4 * (a ^ 4 + 6 * a ^ 3 * b + 13 * a ^ 2 * b ^ 2 + 6 * a * b ^ 3 + b ^ 4 - c ^ 4) *
    (c ^ 2 + a ^ 2 + a * b + b ^ 2) * hc2

theorem F2_area_formula {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F2Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) :
    (N : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2 =
      (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := Erdos634.Draft.ThmIso.model_four_det_sq D.model hm
  have htgt_det := target_F2_four_det_sq D.target ht hc2
  have key : 3 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + 2 * b) ^ 2 * (2 * a + b) ^ 2 =
      3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  have hν4_eq : ν ^ 4 * (a + 2 * b) ^ 2 * (2 * a + b) ^ 2 = (N : ℝ) ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 * b ^ 2 ≠ 0) (by linear_combination key)
  have h_sq_eq : (ν ^ 2 * (a + 2 * b) * (2 * a + b)) ^ 2 = (N : ℝ) ^ 2 := by
    have : (ν ^ 2 * (a + 2 * b) * (2 * a + b)) ^ 2 =
        ν ^ 4 * (a + 2 * b) ^ 2 * (2 * a + b) ^ 2 := by ring
    rw [this, hν4_eq]
  have hLpos : (0 : ℝ) ≤ ν ^ 2 * (a + 2 * b) * (2 * a + b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.R8F2AreaFormula
end PackMod_22_09

section PackMod_22_10
open scoped Classical

namespace Erdos634.Draft.R8F4PrimeAreaFormula

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem target_F4prime_four_det_sq {α a b c ν : ℝ} (T : Tri) (h : T.F4PrimeData α a b c ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 =
      3 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (a + 2 * b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  linear_combination hM -
    ν ^ 4 * a ^ 2 * (a + 2 * b) ^ 2 * (c ^ 2 - a ^ 2 - 3 * a * b - 3 * b ^ 2) * hc2

theorem F4prime_area_formula {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F4PrimeData α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) :
    (N : ℝ) = ν ^ 2 * (a + b) * (a + 2 * b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2 =
      (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := Erdos634.Draft.ThmIso.model_four_det_sq D.model hm
  have htgt_det := target_F4prime_four_det_sq D.target ht hc2
  have key : 3 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (a + 2 * b) ^ 2 =
      3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  have hν4_eq : ν ^ 4 * (a + b) ^ 2 * (a + 2 * b) ^ 2 = (N : ℝ) ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 * b ^ 2 ≠ 0) (by linear_combination key)
  have h_sq_eq : (ν ^ 2 * (a + b) * (a + 2 * b)) ^ 2 = (N : ℝ) ^ 2 := by
    have : (ν ^ 2 * (a + b) * (a + 2 * b)) ^ 2 = ν ^ 4 * (a + b) ^ 2 * (a + 2 * b) ^ 2 := by ring
    rw [this, hν4_eq]
  have hLpos : (0 : ℝ) ≤ ν ^ 2 * (a + b) * (a + 2 * b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.R8F4PrimeAreaFormula
end PackMod_22_10

section PackMod_22_11
open scoped Classical

namespace Erdos634.Draft.R8F4AreaFormula

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem target_F4_four_det_sq {α a b c ν : ℝ} (T : Tri) (h : T.F4Data α a b c ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 =
      3 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (2 * a + b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  linear_combination hM -
    ν ^ 4 * b ^ 2 * (2 * a + b) ^ 2 * (c ^ 2 - 3 * a ^ 2 - 3 * a * b - b ^ 2) * hc2

theorem F4_area_formula {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F4Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) :
    (N : ℝ) = ν ^ 2 * (a + b) * (2 * a + b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2 =
      (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := Erdos634.Draft.ThmIso.model_four_det_sq D.model hm
  have htgt_det := target_F4_four_det_sq D.target ht hc2
  have key : 3 * ν ^ 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (2 * a + b) ^ 2 =
      3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  have hν4_eq : ν ^ 4 * (a + b) ^ 2 * (2 * a + b) ^ 2 = (N : ℝ) ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 * b ^ 2 ≠ 0) (by linear_combination key)
  have h_sq_eq : (ν ^ 2 * (a + b) * (2 * a + b)) ^ 2 = (N : ℝ) ^ 2 := by
    have : (ν ^ 2 * (a + b) * (2 * a + b)) ^ 2 = ν ^ 4 * (a + b) ^ 2 * (2 * a + b) ^ 2 := by ring
    rw [this, hν4_eq]
  have hLpos : (0 : ℝ) ≤ ν ^ 2 * (a + b) * (2 * a + b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.R8F4AreaFormula
end PackMod_22_11

section PackMod_22_12
open scoped Classical

namespace Erdos634.Draft.F1AreaIdentity

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq {α a b c : ℝ} (T : Tri) (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem target_F1_four_det_sq {α a b c μ : ℝ} (T : Tri) (h : T.F1Data α a b c μ)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 = 3 * μ ^ 4 * a ^ 2 * (a + b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  linear_combination hM - μ ^ 4 * (c ^ 2 - (3 * a ^ 2 + 3 * a * b + b ^ 2)) * hc2

theorem F1_area_identity {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F1Data α a b c μ)
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (N : ℝ) * b = μ ^ 2 * (a + b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := Erdos634.Draft.ThmIso.model_four_det_sq D.model hm
  have htgt_det := target_F1_four_det_sq D.target ht hc2
  have key : 3 * μ ^ 4 * a ^ 2 * (a + b) ^ 2 = 3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  have hμ4_eq : μ ^ 4 * (a + b) ^ 2 = (N : ℝ) ^ 2 * b ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 ≠ 0) (by linear_combination key)
  have h_sq_eq : (μ ^ 2 * (a + b)) ^ 2 = ((N : ℝ) * b) ^ 2 := by
    have : (μ ^ 2 * (a + b)) ^ 2 = μ ^ 4 * (a + b) ^ 2 := by ring
    rw [this, hμ4_eq]; ring
  have hLpos : (0 : ℝ) ≤ μ ^ 2 * (a + b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) * b := mul_nonneg (Nat.cast_nonneg N) hb.le
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.F1AreaIdentity
end PackMod_22_12

