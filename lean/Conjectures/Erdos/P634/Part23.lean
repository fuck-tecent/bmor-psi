import Mathlib
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part22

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

section PackMod_23_01
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSR3

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit sum_indicator)
open Erdos634.LemmaSElim (classSum regroup)
open Erdos634.LemmaSFC (fullPts dm_eq_iff card_val_le_one card_N)
open Erdos634.LemmaSN (pred_dvd lemmaN_a lemmaN_b)
open Erdos634.LemmaSIso (conductor_changeLevel_of_isPrimitive primChar_ne_zero)

noncomputable def Phi2 {P : ℕ} (A B c : ℂ) (X Q T : ZMod P) (u : (ZMod P)ˣ) : ℂ :=
  A * (if (u : ZMod P) = X then 1 else 0) - A * c * (if (u : ZMod P) * Q = X then 1 else 0) +
    B * (if (u : ZMod P) = T then 1 else 0)

theorem psi_Phi2 {P : ℕ} [NeZero P] (ψ : DirichletCharacter ℂ P) (A B c : ℂ) (X Q T : ZMod P)
    (hQ : IsUnit Q) :
    ∑ u : (ZMod P)ˣ, ψ (u : ZMod P) * Phi2 A B c X Q T u =
      A * ψ X - A * c * (ψ X * (ψ Q)⁻¹) + B * ψ T := by
  have h1 := sum_indicator ψ 1 X isUnit_one
  have hQ' := sum_indicator ψ Q X hQ
  have hT := sum_indicator ψ 1 T isUnit_one
  simp only [mul_one, map_one, inv_one] at h1 hT
  unfold Phi2
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [← hQ', ← h1, ← hT, mul_sum, mul_sum, mul_sum]
  congr 1; congr 1
  all_goals refine sum_congr rfl (fun u _ => by ring)

section L2
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem level2_three (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    {f : ℕ} [NeZero f] (hfm : f ∣ m) (hf4 : (HMod.hMod (f) (4)) ≠ 2) (hf34 : f ≠ 3 ∧ f ≠ 4)
    {q : ℕ} (hq : q = 2 ∨ q = 3) (hE : eulerPrimes m f ⊆ {q})
    (x y t : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (hβ : (y : ZMod (p ^ r)) = x) (hxyf : x ≡ y [MOD f])
    (ht : t ∈ univ.image a) (hpt : ¬ p ∣ t) (hdt : dm m t = f) (htx : t ≠ x) (hty : t ≠ y)
    (hdie : ∀ w ∈ univ.image a, w ≠ x → w ≠ y → w ≠ t → ¬ p ∣ w → classSum a e w ≠ 0 →
      ¬ f ∣ dm m w)
    (hsep : let X := (x : ZMod (p ^ r)); let Q := (q : ZMod (p ^ r));
      let T := ((t / m.gcd t : ℕ) : ZMod (p ^ r));
      X * Q ≠ X ∧ X ≠ T ∧ -X ≠ X ∧ -X * Q ≠ X ∧ -X ≠ T ∧ T * Q ≠ X ∧ -T ≠ T) :
    classSum a e t = 0 ∧ classSum a e x + classSum a e y = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hsep
  set X : ZMod (p ^ r) := (x : ZMod (p ^ r))
  set Q : ZMod (p ^ r) := (q : ZMod (p ^ r))
  set bt := t / m.gcd t
  set T : ZMod (p ^ r) := (bt : ZMod (p ^ r))
  obtain ⟨η₀, hη₀, hev⟩ := (Erdos634.LemmaSParity.exists_even_primitive_iff (NeZero.ne f) hf4).2 hf34
  set η : DirichletCharacter ℂ m := changeLevel hfm η₀
  have hηc : η.conductor = f := conductor_changeLevel_of_isPrimitive hfm hη₀
  have hηev : η (-1) = 1 := by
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
  have hcomp : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = -1 →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Phi2 A B c' X Q T u = 0 := by
    intro ψ hψ hψo
    have hodd : (chi ψ η).Odd := by
      show (chi ψ η) (-1) = -1
      rw [MulChar.coeToFun_mul, Pi.mul_apply,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) η, hψo, hηev, mul_one]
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
  
  have hsym : ∀ u, Phi2 A B c' X Q T u = Phi2 A B c' X Q T (-u) := by
    rcases Nat.lt_or_ge r 2 with h1 | h2
    · obtain rfl : r = 1 := by omega
      exact lemmaN_b _ hcomp
    · intro u
      have := lemmaN_a hr (Phi2 A B c' X Q T) (Or.inr rfl) hcomp (fun u => ?_) u
      · rw [this]; ring
      rw [card_N hr, if_neg (by omega)]
      obtain ⟨Qu, hQu'⟩ := id hQu
      set Y : ZMod (p ^ r) := X * ((Qu⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))
      have hY : ∀ w : ZMod (p ^ r), w * Q = X → w = Y := by
        intro w hw
        simp only [Y, ← hw, ← hQu', mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      set S6 : Finset (ZMod (p ^ r)) := {X, Y, T, -X, -Y, -T}
      have h6 : S6.card ≤ 6 := by
        refine (card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        simp
      refine lt_of_le_of_lt ?_ (show 6 < p by omega)
      refine le_trans (card_le_card_of_injOn (fun v : (ZMod (p ^ r))ˣ => (v : ZMod (p ^ r)))
        (t := S6) (fun v hv => ?_) (fun v _ w _ h => Units.ext h)) h6
      have hv' := (mem_filter.1 hv).2.2
      simp only [S6, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      unfold Phi2 at hv'
      rcases hv' with h | h
      · by_contra hc; push Not at hc; apply h
        rw [if_neg hc.1, if_neg (fun h' => hc.2.1 (hY _ h')), if_neg hc.2.2.1]; ring
      · by_contra hc; push Not at hc; apply h
        simp only [Units.val_neg]
        rw [if_neg (fun h' => hc.2.2.2.1 (by rw [← h', neg_neg])),
          if_neg (fun h' => hc.2.2.2.2.1 (by rw [← hY _ h', neg_neg])),
          if_neg (fun h' => hc.2.2.2.2.2 (by rw [← h', neg_neg]))]; ring
  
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
    have h := hsym uX
    unfold Phi2 at h
    simp only [Units.val_neg, huX] at h
    rw [if_pos trivial, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4, if_neg hs5] at h
    linear_combination h
  have hB : B = 0 := by
    have h := hsym uT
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

theorem tau_eq_zero {d : ℕ} {z : ℤ} (hz : z ≡ 1 [ZMOD d]) : Erdos634.LemmaSGprime.tau d z = 0 := by
  classical
  unfold Erdos634.LemmaSGprime.tau
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q _ h
  apply h
  exact hz.of_dvd (by exact_mod_cast Nat.ordProj_dvd d q)

theorem kX_ne {P : ℕ} [Fact (1 < P)] {X : ZMod P} (hX : IsUnit X) (k : ℕ) (hk : k.Coprime P) :
    (k : ZMod P) * X ≠ 0 :=
  (((ZMod.isUnit_iff_coprime k P).2 hk).mul hX).ne_zero

theorem top_equal (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    {q v m' : ℕ} (hq : q.Prime) (hv : 1 ≤ v) (hm : m = q ^ v * m') (hqm' : ¬ q ∣ m')
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (hβ : (y : ZMod (p ^ r)) = x)
    (hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x)
    (hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card)
    (hxym' : x ≡ y [MOD m']) (hxyq : ¬ x ≡ y [MOD q ^ v]) :
    classSum a e y = classSum a e x := by
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  have hm'0 : m' ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact NeZero.ne m hm
  haveI : NeZero m' := ⟨hm'0⟩
  set z : ℤ := (((x : ZMod m) * (y : ZMod m)⁻¹).val : ℤ)
  have hzm : ((z : ℤ) : ZMod m) * (y : ZMod m) = x := by
    simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc]
    rw [mul_comm ((y : ZMod m))⁻¹, ZMod.coe_mul_inv_eq_one y hyf.2.2, mul_one]
  have hz : z * (1 * y) ≡ x [ZMOD m] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [one_mul]; exact hzm
  have hkey := Erdos634.LemmaSL.fc_key hp7 hr hpm a e hP x y hx hy hxy 1 (Or.inl rfl) (by rw [hβ]; push_cast; ring)
    hsep hN
  rcases Erdos634.LemmaSL.rel_Gprime hm4 _ _ x y hxf.2.2 hyf.2.2 1 (Or.inl rfl) z hz hkey with
    ⟨h1, h2⟩ | ⟨-, hrel⟩
  · rw [h1, h2]
  
  have hcop : (q ^ v).Coprime m' := Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm')
  have hzq : ¬ z ≡ 1 [ZMOD (q : ℤ) ^ v] := by
    intro h
    apply hxyq
    have h1 : ((z : ℤ) : ZMod (q ^ v)) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff]; push_cast; exact h
    have h2 : ((z : ℤ) : ZMod (q ^ v)) * (y : ZMod (q ^ v)) = x := by
      have := congrArg (ZMod.castHom (show q ^ v ∣ m by rw [hm]; exact Nat.dvd_mul_right _ _)
        (ZMod (q ^ v))) hzm
      rwa [map_mul, map_intCast, map_natCast, map_natCast] at this
    rw [h1, one_mul] at h2
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).1 h2).symm
  have hzm' : z ≡ 1 [ZMOD m'] := by
    have h2 : ((z : ℤ) : ZMod m') * (y : ZMod m') = x := by
      have := congrArg (ZMod.castHom (show m' ∣ m by rw [hm]; exact Nat.dvd_mul_left _ _)
        (ZMod m')) hzm
      rwa [map_mul, map_intCast, map_natCast, map_natCast] at this
    have hxy' : (x : ZMod m') = y := (ZMod.natCast_eq_natCast_iff _ _ _).2 hxym'
    rw [hxy'] at h2
    have hyu : IsUnit (y : ZMod m') :=
      (ZMod.isUnit_iff_coprime y m').2 (hyf.2.2.coprime_dvd_right (by rw [hm]; exact Nat.dvd_mul_left _ _))
    have : ((z : ℤ) : ZMod m') = 1 := by
      obtain ⟨u, hu⟩ := hyu
      rw [← hu] at h2
      have := congrArg (· * ((u⁻¹ : (ZMod m')ˣ) : ZMod m')) h2
      simpa [mul_assoc] using this
    rw [← ZMod.intCast_eq_intCast_iff, this, Int.cast_one]
  have htau : Erdos634.LemmaSGprime.tau m z = 1 := by
    rw [hm, Erdos634.LemmaSGprime.tau_mul hcop (pow_ne_zero _ hq.ne_zero) hm'0,
      Erdos634.LemmaSGprime.tau_pp hq (by omega), if_neg hzq, tau_eq_zero hzm']
  rw [hrel, htau]; push_cast; ring

theorem setup3 (hp7 : 7 ≤ p) (hr : 1 ≤ r) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (e : ι → ℚ) (x y t : ℕ) (himg : univ.image a = {x, y, t}) (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y)
    (hxm : x.Coprime m) (hym : y.Coprime m) (htm : ¬ t.Coprime m) (hβ : (y : ZMod (p ^ r)) = x) :
    x ∈ fullPts p m a ∧ y ∈ fullPts p m a ∧
    (∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x) ∧
    (2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card) ∧
    (∀ w ∈ univ.image a, w ≠ x → w ≠ y → w ≠ t → False) := by
  have hmem : ∀ w, w ∈ univ.image a ↔ w = x ∨ w = y ∨ w = t := by
    intro w; rw [himg]; simp
  have hsub : ∀ w ∈ fullPts p m a, w = x ∨ w = y := by
    intro w hw
    have hwf := mem_filter.1 hw
    rcases (hmem w).1 hwf.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd hwf.2.2 htm
  refine ⟨mem_filter.2 ⟨(hmem x).2 (Or.inl rfl), hpx, hxm⟩,
    mem_filter.2 ⟨(hmem y).2 (Or.inr (Or.inl rfl)), hpy, hym⟩, ?_, ?_, ?_⟩
  · intro w hw hwx hwy
    rcases hsub w hw with h | h <;> contradiction
  · have hc : ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card ≤ 1 := by
      refine card_le_one.2 (fun u hu v hv => ?_)
      obtain ⟨w1, hw1, rfl⟩ := mem_image.1 hu
      obtain ⟨w2, hw2, rfl⟩ := mem_image.1 hv
      rcases hsub w1 hw1 with rfl | rfl <;> rcases hsub w2 hw2 with rfl | rfl <;>
        simp [hβ]
    rw [card_N hr]
    split_ifs <;> omega
  · intro w hw hwx hwy hwt
    rcases (hmem w).1 hw with h | h | h <;> contradiction

theorem small_cop {k : ℕ} (hk : 0 < k) (hk7 : k < 7) (hp7 : 7 ≤ p) : k.Coprime (p ^ r) :=
  Nat.Coprime.pow_right r (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (fun h => by have := Nat.le_of_dvd hk h; omega)))

theorem lemmaR3 (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {m' : ℕ} (hm : m = 3 * m')
    (h3 : ¬ 3 ∣ m') (hmodd : (HMod.hMod (m) (2)) = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y t : ℕ) (himg : univ.image a = {x, y, t}) (hsum : x + y + t = p ^ r * m)
    (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y) (hpt : ¬ p ∣ t) (hxm : x.Coprime m) (hym : y.Coprime m)
    (hgt : m.gcd t = 3) (hxy : x ≠ y) (hβ : (y : ZMod (p ^ r)) = x)
    (hxym' : x ≡ y [MOD m']) (hxy3 : ¬ x ≡ y [MOD 3]) :
    classSum a e x = 0 ∧ classSum a e y = 0 ∧ classSum a e t = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) (by omega)⟩
  have hm'0 : m' ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact NeZero.ne m hm
  haveI : NeZero m' := ⟨hm'0⟩
  have hm'odd : (HMod.hMod (m') (2)) = 1 := by omega
  have htm : ¬ t.Coprime m := fun h => by rw [Nat.coprime_comm] at h; rw [h] at hgt; omega
  obtain ⟨hx, hy, hsep, hN, hdie⟩ := setup3 hp7 hr a e x y t himg hpx hpy hxm hym htm hβ
  have hEq := top_equal hp7 hr hpm (by omega) (q := 3) (v := 1) (m' := m') Nat.prime_three le_rfl
    (by rw [hm, pow_one]) h3 a e hP x y hx hy hxy hβ hsep hN hxym' (by rwa [pow_one])
  have hdt : dm m t = m' := by
    rw [dm, hgt, hm, Nat.mul_div_cancel_left _ (by norm_num)]
  have htx : t ≠ x := fun h => by rw [h, Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hxm)] at hgt; omega
  have hty : t ≠ y := fun h => by rw [h, Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hym)] at hgt; omega
  have hE : eulerPrimes m m' ⊆ {3} := fun ℓ hl => mem_singleton.2
    (Erdos634.LemmaSL.euler_sub (v := 1) (v' := 0) Nat.prime_three
      (by rwa [pow_one, pow_zero, one_mul, ← hm]))
  have hX : IsUnit ((x : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime x _).2
    (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpx).symm)
  have hT : (3 : ZMod (p ^ r)) * ((t / m.gcd t : ℕ) : ZMod (p ^ r)) + 2 * (x : ZMod (p ^ r)) = 0 := by
    have h3t : t / m.gcd t * 3 = t := by rw [hgt]; exact Nat.div_mul_cancel (hgt ▸ Nat.gcd_dvd_right m t)
    have hs : ((x + y + t : ℕ) : ZMod (p ^ r)) = 0 := by
      rw [hsum, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [← h3t] at hs; push_cast at hs; rw [hβ] at hs
    linear_combination hs
  obtain ⟨hEt, hExy⟩ := level2_three hp7 hr hpm a e hP (f := m') (by rw [hm]; exact Nat.dvd_mul_left _ _)
    (by omega) ⟨fun h => h3 (by rw [h]), by omega⟩ (Or.inr rfl) hE x y t hx hy hxy hβ hxym'
    ((by rw [himg]; simp)) hpt hdt htx hty (fun w hw h1 h2 h4 _ _ _ => (hdie w hw h1 h2 h4).elim)
    (by
      intro X Q T
      have c1 := kX_ne hX 1 (small_cop (by norm_num) (by norm_num) hp7)
      have c2 := kX_ne hX 2 (small_cop (by norm_num) (by norm_num) hp7)
      have c3 := kX_ne hX 3 (small_cop (by norm_num) (by norm_num) hp7)
      have c4 := kX_ne hX 4 (small_cop (by norm_num) (by norm_num) hp7)
      have c5 := kX_ne hX 5 (small_cop (by norm_num) (by norm_num) hp7)
      push_cast at c1 c2 c3 c4 c5
      refine ⟨fun h => c2 (by linear_combination h), fun h => c5 (by linear_combination 3 * h + hT),
        fun h => c2 (by linear_combination -h), fun h => c4 (by linear_combination -h),
        fun h => c1 (by linear_combination -hT - 3 * h), fun h => c3 (by linear_combination hT - h),
        fun h => c4 (by linear_combination 2 * hT + 3 * h)⟩)
  have hx0 : classSum a e x = 0 := by linarith
  exact ⟨hx0, by linarith, hEt⟩

theorem lemmaR2b (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {m' : ℕ} (hm : m = 4 * m')
    (hm'odd : (HMod.hMod (m') (2)) = 1) (hm'3 : m' ≠ 3)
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
  obtain ⟨hEt, hExy⟩ := level2_three hp7 hr hpm a e hP (f := m') (by rw [hm]; exact Nat.dvd_mul_left _ _)
    (by omega) ⟨hm'3, by omega⟩ (Or.inl rfl) hE x y t hx hy hxy hβ hxym'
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
        fun h => c1 (by linear_combination hT + h)⟩)
  have hx0 : classSum a e x = 0 := by linarith
  exact ⟨hx0, by linarith, hEt⟩

end L2

theorem consequence_R3_105 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 15), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 71, 33] : Fin 3 → ℕ) j) = 0) :
    classSum ![1, 71, 33] e 1 = 0 ∧ classSum ![1, 71, 33] e 71 = 0 ∧
      classSum ![1, 71, 33] e 33 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaR3 (p := 7) (r := 1) (m := 15) (m' := 5) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ e hP 1 71 33 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

theorem consequence_R2b_140 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 20), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 71, 68] : Fin 3 → ℕ) j) = 0) :
    classSum ![1, 71, 68] e 1 = 0 ∧ classSum ![1, 71, 68] e 71 = 0 ∧
      classSum ![1, 71, 68] e 68 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaR2b (p := 7) (r := 1) (m := 20) (m' := 5) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ e hP 1 71 68 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

end Erdos634.LemmaSR3
end PackMod_23_01

section PackMod_23_02
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSEvenComp

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit sum_indicator)
open Erdos634.LemmaSN (pred_dvd lemmaN_a lemmaN_b lemmaN_c)
open Erdos634.LemmaSIso (conductor_changeLevel_of_isPrimitive)
open Erdos634.LemmaSEvenT (Phi5)

theorem primChar_lift' {f m : ℕ} [NeZero f] [NeZero m] (h : f ∣ m) (η₀ : DirichletCharacter ℂ f)
    (b : ℕ) (hb : b.Coprime f) :
    (changeLevel h η₀).primitiveCharacter (b : ZMod (changeLevel h η₀).conductor) = η₀ (b : ZMod f) := by
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective h (ZMod.unitOfCoprime b hb)
  set c := (U : ZMod m).val
  have hc : c.Coprime m := ZMod.val_coe_unit_coprime U
  have hcb : (c : ZMod f) = (b : ZMod f) := by
    have := congrArg Units.val hU
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [← this]; simp only [c]; rw [ZMod.natCast_val]
  have hcond : (changeLevel h η₀).conductor ∣ f := conductor_dvd_of_mem_conductorSet _ ⟨h, η₀, rfl⟩
  have h1 : ((c : ℕ) : ZMod (changeLevel h η₀).conductor) = (b : ZMod _) := by
    rw [ZMod.natCast_eq_natCast_iff] at hcb ⊢; exact hcb.of_dvd hcond
  rw [← h1, Erdos634.LemmaSL.primChar_lift h η₀ c hc, hcb]

theorem small_cop {p r k : ℕ} (hp : p.Prime) (hk : 0 < k) (hk7 : k < 7) (hp7 : 7 ≤ p) :
    k.Coprime (p ^ r) :=
  Nat.Coprime.pow_right r (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    (fun h => by have := Nat.le_of_dvd hk h; omega)))

theorem isUnit_small {p r k : ℕ} (hp : p.Prime) (hk : 0 < k) (hk7 : k < 7) (hp7 : 7 ≤ p) :
    IsUnit ((k : ℕ) : ZMod (p ^ r)) :=
  (ZMod.isUnit_iff_coprime k (p ^ r)).2 (small_cop hp hk hk7 hp7)

section Top
variable {p r m m' : ℕ} [hp : Fact p.Prime] [NeZero m] [NeZero m']

theorem top_term (hpm : ¬ p ∣ m) (hm : m = 2 * m') (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m)
    {ψ : DirichletCharacter ℂ (p ^ r)} (hψ : ψ.IsPrimitive) {η : DirichletCharacter ℂ m'}
    (hη : η.IsPrimitive) (a : ℕ) (hpa : ¬ p ∣ a) :
    bracket (chi ψ (changeLevel hdvd η)) a =
      if a.Coprime m' then
        (if (HMod.hMod (a) (2)) = 1 then ψ (a : ZMod (p ^ r)) * η (a : ZMod m') * (1 - ψ⁻¹ 2 * (η 2)⁻¹)
          else ψ ((a / 2 : ℕ) : ZMod (p ^ r)) * η ((a / 2 : ℕ) : ZMod m'))
      else 0 := by
  set η' := changeLevel hdvd η
  have hc : η'.conductor = m' := conductor_changeLevel_of_isPrimitive hdvd hη
  rw [bracket_unit hpm hψ η' a hpa]
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (NeZero.ne m')
  have h2m' : (2 : ℕ).Coprime m' := Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)
  by_cases hcop : a.Coprime m'
  · rw [if_pos hcop]
    by_cases ha : (HMod.hMod (a) (2)) = 1
    · rw [if_pos ha]
      have hg : m.gcd a = 1 := by
        rw [hm, Nat.gcd_comm]
        exact Nat.Coprime.mul_right (Nat.coprime_two_right.2 (Nat.odd_iff.2 ha)) hcop
      have hdm : dm m a = m := by simp [dm, hg]
      rw [if_pos (by rw [hc, hdm, hm]; exact Dvd.intro_left 2 rfl)]
      have hE : eulerPrimes (dm m a) η'.conductor = {2} := by
        rw [hdm, hc]
        ext ℓ; simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, mem_singleton]
        constructor
        · rintro ⟨⟨hl, hlm, -⟩, hlm'⟩
          rw [hm] at hlm
          rcases (Nat.Prime.dvd_mul hl).1 hlm with h2 | h2
          · exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h2
          · exact absurd h2 hlm'
        · rintro rfl
          exact ⟨⟨Nat.prime_two, by rw [hm]; exact dvd_mul_right 2 m', NeZero.ne m⟩,
            fun h => by omega⟩
      have hT : (m.totient : ℂ) / (dm m a).totient = 1 := by
        rw [hdm]; exact div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne')
      rw [hE, prod_singleton, hT, hg, Nat.div_one, primChar_lift' hdvd η a hcop,
        MulChar.inv_apply_eq_inv' η'.primitiveCharacter, primChar_lift' hdvd η 2 h2m']
      simp only [Nat.cast_ofNat, MulChar.inv_apply_eq_inv']
      ring
    · rw [if_neg ha]
      have ha2 : a = 2 * (a / 2) := by omega
      have hb : (a / 2).Coprime m' := Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 ha2.symm) hcop
      have hg : m.gcd a = 2 := by
        rw [hm, ha2, Nat.gcd_mul_left, Nat.coprime_comm.1 hb, mul_one]
      have hdm : dm m a = m' := by unfold dm; rw [hg, hm, Nat.mul_div_cancel_left m' (by norm_num)]
      rw [if_pos (by rw [hc, hdm])]
      have hE : eulerPrimes (dm m a) η'.conductor = ∅ := by
        rw [hdm, hc]
        ext ℓ; simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨-, h, -⟩, h'⟩; exact h' h
      have hT : (m.totient : ℂ) / (dm m a).totient = 1 := by
        rw [hdm, hm, Nat.totient_mul h2m', Nat.totient_two, one_mul]
        exact div_self (by exact_mod_cast (Nat.totient_pos.2 hm'0).ne')
      rw [hE, prod_empty, hT, hg, primChar_lift' hdvd η (a / 2) hb]
      ring
  · rw [if_neg hcop, if_neg]
    rw [hc]
    intro hd
    apply hcop
    have hg : m.gcd a ∣ m := Nat.gcd_dvd_left _ _
    obtain ⟨t, ht⟩ := hd
    have h1 : m = m' * t * m.gcd a := by
      unfold dm at ht; rw [← ht, Nat.div_mul_cancel hg]
    have h2 : m.gcd a * t = 2 := by
      have : m' * (m.gcd a * t) = m' * 2 := by
        rw [show m' * (m.gcd a * t) = m' * t * m.gcd a by ring, ← h1, hm]; ring
      exact Nat.eq_of_mul_eq_mul_left hm'0 this
    have hg2 : m.gcd a ∣ 2 := Dvd.intro t h2
    have hd1 : a.gcd m' ∣ m.gcd a :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right a m') hdvd) (Nat.gcd_dvd_left a m')
    have hd2 : a.gcd m' ∣ 2 := dvd_trans hd1 hg2
    rcases (Nat.dvd_prime Nat.prime_two).1 hd2 with h | h
    · exact h
    · have : 2 ∣ m' := h ▸ Nat.gcd_dvd_right a m'
      omega

theorem psi_Phi5 {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (c1 c2 c3 z : ℂ)
    (w y y' V : ZMod N) :
    ∑ u : (ZMod N)ˣ, ψ (u : ZMod N) * Phi5 c1 c2 c3 z w y y' V (u : ZMod N) =
      c1 * ψ (2 * w) - z * c1 * ψ w + c2 * ψ y - z * c2 * ψ y' + c3 * ψ V := by
  have key : ∀ (X : ZMod N) (c : ℂ),
      ∑ u : (ZMod N)ˣ, ψ (u : ZMod N) * (if (u : ZMod N) = X then c else 0) = c * ψ X := by
    intro X c
    have := sum_indicator ψ 1 X isUnit_one
    simp only [mul_one, map_one, inv_one] at this
    rw [← this, mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    split_ifs <;> ring
  unfold Phi5
  simp only [mul_add, sum_add_distrib, key]
  ring

theorem sum3 (f : Fin 3 → ℂ) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ t, f t = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | (simp [Fin.sum_univ_three]; done) | (simp [Fin.sum_univ_three]; ring)

noncomputable def cT (p m' : ℕ) (η : DirichletCharacter ℂ m') (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (t : Fin 3) : ℂ :=
  if ¬ p ∣ a t ∧ (a t).Coprime m' then
    (e t : ℂ) * (if (HMod.hMod (a t) (2)) = 1 then η (a t : ZMod m') else η ((a t / 2 : ℕ) : ZMod m'))
  else 0

theorem two_mul_half (hp7 : 7 ≤ p) : (2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹ = 1 := by
  have := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
  rw [Nat.cast_ofNat] at this
  exact ZMod.mul_inv_of_unit _ this

theorem top_formula (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) {ψ : DirichletCharacter ℂ (p ^ r)} (hψ : ψ.IsPrimitive)
    {η : DirichletCharacter ℂ m'} (hη : η.IsPrimitive) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : (HMod.hMod (a i) (2)) = 1)
    (hj : (HMod.hMod (a j) (2)) = 1) (hk : (HMod.hMod (a k) (2)) = 0) :
    ∑ t, (e t : ℂ) * bracket (chi ψ (changeLevel hdvd η)) (a t) =
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) *
        Phi5 (cT p m' η a e i) (cT p m' η a e j) (cT p m' η a e k) (η 2)⁻¹
          ((2 : ZMod (p ^ r))⁻¹ * a i) (a j) ((2 : ZMod (p ^ r))⁻¹ * a j)
          ((a k / 2 : ℕ) : ZMod (p ^ r)) (u : ZMod (p ^ r)) := by
  rw [psi_Phi5, sum3 _ i j k hij hik hjk]
  set h := (2 : ZMod (p ^ r))⁻¹
  have hh := two_mul_half (r := r) hp7
  have hψh : ψ h = ψ⁻¹ 2 := by
    rw [MulChar.inv_apply_eq_inv']
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, mul_comm, hh, map_one]
  have h2 : ∀ x : ZMod (p ^ r), 2 * (h * x) = x := fun x => by rw [← mul_assoc, hh, one_mul]
  have hodd_t : ∀ t, (HMod.hMod (a t) (2)) = 1 → (e t : ℂ) * bracket (chi ψ (changeLevel hdvd η)) (a t) =
      cT p m' η a e t * ψ (2 * (h * a t)) - (η 2)⁻¹ * cT p m' η a e t * ψ (h * a t) := by
    intro t ht
    unfold cT
    by_cases hpa : p ∣ a t
    · rw [bracket_p_dvd hr hpm hψ _ _ hpa, if_neg (fun h' => h'.1 hpa)]; ring
    rw [top_term hpm hm hodd hdvd hψ hη _ hpa, h2, map_mul, hψh]
    simp only [ht, hpa, not_false_eq_true, true_and, ↓reduceIte]
    split_ifs <;> first | ring | (exfalso; contradiction)
  have heven : (e k : ℂ) * bracket (chi ψ (changeLevel hdvd η)) (a k) =
      cT p m' η a e k * ψ ((a k / 2 : ℕ) : ZMod (p ^ r)) := by
    unfold cT
    by_cases hpa : p ∣ a k
    · rw [bracket_p_dvd hr hpm hψ _ _ hpa, if_neg (fun h' => h'.1 hpa)]; ring
    rw [top_term hpm hm hodd hdvd hψ hη _ hpa]
    simp only [hk, hpa, not_false_eq_true, true_and, zero_ne_one, ↓reduceIte]
    split_ifs <;> first | ring | (exfalso; contradiction)
  rw [hodd_t i hi, hodd_t j hj, heven, h2, h2]
  ring

theorem top_vanish (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) {η : DirichletCharacter ℂ m'} (hη : η.IsPrimitive)
    (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : (HMod.hMod (a i) (2)) = 1)
    (hj : (HMod.hMod (a j) (2)) = 1) (hk : (HMod.hMod (a k) (2)) = 0) :
    ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = -η (-1) →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) *
        Phi5 (cT p m' η a e i) (cT p m' η a e j) (cT p m' η a e k) (η 2)⁻¹
          ((2 : ZMod (p ^ r))⁻¹ * a i) (a j) ((2 : ZMod (p ^ r))⁻¹ * a j)
          ((a k / 2 : ℕ) : ZMod (p ^ r)) (u : ZMod (p ^ r)) = 0 := by
  intro ψ hψ hψε
  rw [← top_formula hp7 hr hpm hm hodd hdvd hψ hη a e i j k hij hik hjk hi hj hk]
  have hη2 : η (-1) * η (-1) = 1 := by
    rcases η.even_or_odd with h | h
    · rw [show η (-1) = 1 from h]; ring
    · rw [show η (-1) = -1 from h]; ring
  have hodd' : (chi ψ (changeLevel hdvd η)).Odd := by
    show (chi ψ (changeLevel hdvd η)) (-1) = -1
    rw [MulChar.coeToFun_mul, Pi.mul_apply,
      Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
      Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) (changeLevel hdvd η),
      Erdos634.LemmaSG2.changeLevel_neg_one hdvd η, hψε]
    linear_combination -hη2
  exact hP _ hodd' (by rw [conductor_chi hpm hψ]; exact Nat.dvd_mul_right _ _)

end Top

theorem cast_p_of_unitsMap {p r : ℕ} [hp : Fact p.Prime] (hr : 2 ≤ r) (v w : (ZMod (p ^ r))ˣ)
    (h : ZMod.unitsMap (pred_dvd p r) v = ZMod.unitsMap (pred_dvd p r) w) :
    ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (v : ZMod (p ^ r)) =
      ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (w : ZMod (p ^ r)) := by
  have h1 := congrArg Units.val h
  rw [ZMod.unitsMap_val, ZMod.unitsMap_val] at h1
  have hp1 : p ∣ p ^ (r - 1) := dvd_pow_self p (by omega)
  have hc := ZMod.castHom_comp hp1 (pred_dvd p r)
  have e1 := RingHom.congr_fun hc (v : ZMod (p ^ r))
  have e2 := RingHom.congr_fun hc (w : ZMod (p ^ r))
  simp only [RingHom.comp_apply, ZMod.castHom_apply] at e1 e2
  simp only [ZMod.castHom_apply]
  rw [← e1, ← e2, h1]

theorem lemmaN_groups {p r : ℕ} [hp : Fact p.Prime] (hr : 2 ≤ r) (Φ : (ZMod (p ^ r))ˣ → ℂ)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Φ u = 0)
    {k : ℕ} (hk : k < p) (T : Fin k → Finset (ZMod (p ^ r)))
    (hsupp : ∀ v : (ZMod (p ^ r))ˣ, Φ v ≠ 0 ∨ Φ (-v) ≠ 0 → ∃ i, (v : ZMod (p ^ r)) ∈ T i)
    (hinj : ∀ i, ∀ a ∈ T i, ∀ b ∈ T i, IsUnit a → IsUnit b →
      ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) a =
        ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) b → a = b) :
    ∀ u, Φ u = -ε * Φ (-u) := by
  classical
  refine lemmaN_a (by omega) Φ hε h (fun u => ?_)
  rw [Erdos634.LemmaSFC.card_N (by omega), if_neg (by omega)]
  refine lt_of_le_of_lt ?_ hk
  calc _ ≤ (univ.biUnion (fun i : Fin k => univ.filter (fun v : (ZMod (p ^ r))ˣ =>
          ZMod.unitsMap (pred_dvd p r) v = ZMod.unitsMap (pred_dvd p r) u ∧
            (v : ZMod (p ^ r)) ∈ T i))).card := by
        refine card_le_card (fun v hv => ?_)
        obtain ⟨-, hvu, hs⟩ := mem_filter.1 hv
        obtain ⟨i, hi⟩ := hsupp v hs
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hvu, hi⟩⟩
    _ ≤ ∑ i : Fin k, 1 := by
        refine card_biUnion_le.trans (sum_le_sum (fun i _ => card_le_one.2 (fun v hv w hw => ?_)))
        obtain ⟨-, hv1, hv2⟩ := mem_filter.1 hv
        obtain ⟨-, hw1, hw2⟩ := mem_filter.1 hw
        exact Units.ext (hinj i _ hv2 _ hw2 v.isUnit w.isUnit
          (cast_p_of_unitsMap hr v w (hv1.trans hw1.symm)))
    _ = k := by simp

theorem inj_group {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : r ≠ 0) (L : List ℤ)
    (hL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      (a - b).natAbs ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12} : Finset ℕ)) (x : ZMod (p ^ r)) :
    ∀ a ∈ (L.map (fun k : ℤ => (k : ZMod (p ^ r)) * x)).toFinset,
    ∀ b ∈ (L.map (fun k : ℤ => (k : ZMod (p ^ r)) * x)).toFinset, IsUnit a → IsUnit b →
      ZMod.castHom (dvd_pow_self p hr) (ZMod p) a = ZMod.castHom (dvd_pow_self p hr) (ZMod p) b →
        a = b := by
  intro a ha b hb hua _ hab
  simp only [List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨k1, hk1, rfl⟩ := ha
  obtain ⟨k2, hk2, rfl⟩ := hb
  by_cases hk : k1 = k2
  · rw [hk]
  exfalso
  have hxu : IsUnit x := isUnit_of_mul_isUnit_right hua
  have hX : ZMod.castHom (dvd_pow_self p hr) (ZMod p) x ≠ 0 :=
    (hxu.map (ZMod.castHom (dvd_pow_self p hr) (ZMod p))).ne_zero
  rw [map_mul, map_mul, map_intCast, map_intCast] at hab
  have h0 : (((k1 - k2 : ℤ)) : ZMod p) = 0 := by
    have : ((k1 : ZMod p) - k2) * ZMod.castHom (dvd_pow_self p hr) (ZMod p) x = 0 := by
      rw [sub_mul, hab, sub_self]
    push_cast
    exact (mul_eq_zero.1 this).resolve_right hX
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hd : p ∣ (k1 - k2).natAbs := Int.natCast_dvd.1 h0
  have hmem := hL k1 hk1 k2 hk2 hk
  have hpos : 0 < (k1 - k2).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 hk)
  have hle := Nat.le_of_dvd hpos hd
  have hpr := hp.out
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hd hle <;>
    first
    | omega
    | (interval_cases p <;> revert hd hpr <;> decide)

theorem Phi5_supp {R : Type*} [CommRing R] [DecidableEq R] {c1 c2 c3 z : ℂ} {w y y' V u : R}
    (h : Phi5 c1 c2 c3 z w y y' V u ≠ 0) :
    (c1 ≠ 0 ∧ (u = 2 * w ∨ u = w)) ∨ (c2 ≠ 0 ∧ (u = y ∨ u = y')) ∨ (c3 ≠ 0 ∧ u = V) := by
  by_contra hno
  push Not at hno
  apply h
  unfold Phi5
  obtain ⟨h1, h2, h3⟩ := hno
  by_cases hc1 : c1 = 0
  · by_cases hc2 : c2 = 0
    · by_cases hc3 : c3 = 0
      · subst hc1 hc2 hc3; simp
      · rw [if_neg (h3 hc3)]; subst hc1 hc2; simp
    · rw [if_neg (h2 hc2).1, if_neg (h2 hc2).2]
      by_cases hc3 : c3 = 0
      · subst hc1 hc3; simp
      · rw [if_neg (h3 hc3)]; subst hc1; simp
  · rw [if_neg (h1 hc1).1, if_neg (h1 hc1).2]
    by_cases hc2 : c2 = 0
    · by_cases hc3 : c3 = 0
      · subst hc2 hc3; simp
      · rw [if_neg (h3 hc3)]; subst hc2; simp
    · rw [if_neg (h2 hc2).1, if_neg (h2 hc2).2]
      by_cases hc3 : c3 = 0
      · subst hc3; simp
      · rw [if_neg (h3 hc3)]; simp

end Erdos634.LemmaSEvenComp
end PackMod_23_02

section PackMod_23_03
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Row4.sides (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) :
    ∃ κ : ℝ, 1 / 2 < κ ∧ κ < 1 ∧ 0 < a ∧ 0 < D.target.oppLen 0 ∧
      c = 2 * κ * a ∧ b = (4 * κ ^ 2 - 1) * a ∧
      D.target.oppLen 2 = 2 * κ * D.target.oppLen 0 ∧
      D.target.oppLen 1 = D.target.oppLen 0 := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  have hC : D.target.angleAt 2 = Real.pi - 2 * α := by
    have hs := D.target.angleAt_sum; rw [hA, hB] at hs; linarith
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < Real.pi - 3 * α := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos (by linarith)
  have hs2 : Real.sin (Real.pi - 2 * α) = 2 * Real.sin α * Real.cos α := by
    rw [Real.sin_pi_sub, Real.sin_two_mul]
  have hs3 : Real.sin (Real.pi - 3 * α) = Real.sin α * (4 * Real.cos α ^ 2 - 1) := by
    rw [Real.sin_pi_sub, Real.sin_three_mul]
    have p := Real.sin_sq_add_cos_sq α
    linear_combination (-4 * Real.sin α) * p
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 0) (σ 1)
  rw [h0, o2, h2, o0, Real.sin_two_mul] at ls1
  rw [h0, o1, h1, o0, hs3] at ls2
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hA, hC, hs2] at lt0
  rw [hB, hC, hs2] at lt1
  have hκ1 : 1 / 2 < Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hαpos.le (by linarith) (by linarith)
  have hκ2 : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hαpos
  have ha : 0 < a := o0 ▸ D.model.oppLen_pos (σ 0)
  have hX : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  have hc : c = 2 * Real.cos α * a := mul_left_cancel₀ hsα.ne' (by linear_combination ls1)
  have hb : b = (4 * Real.cos α ^ 2 - 1) * a :=
    mul_left_cancel₀ hsα.ne' (by linear_combination ls2)
  have hY : D.target.oppLen 2 = 2 * Real.cos α * D.target.oppLen 0 :=
    mul_left_cancel₀ hsα.ne' (by linear_combination lt0)
  have hY1 : D.target.oppLen 2 = 2 * Real.cos α * D.target.oppLen 1 :=
    mul_left_cancel₀ hsα.ne' (by linear_combination lt1)
  have hX1 : D.target.oppLen 1 = D.target.oppLen 0 :=
    mul_left_cancel₀ (mul_pos two_pos (by linarith : (0 : ℝ) < Real.cos α)).ne'
      (by linear_combination hY - hY1)
  exact ⟨Real.cos α, hκ1, hκ2, ha, hX, hc, hb, hY, hX1⟩

theorem Row4.P5_alg {a X κ : ℝ} {S₁ S₂ : ℤ} {N : ℕ} (ha : 0 < a) (hX : 0 < X)
    (hκ1 : 1 / 2 < κ) (hκ2 : κ < 1)
    (h1 : 2 * κ * X - 2 * X = S₁ * (a + 2 * κ * a - (4 * κ ^ 2 - 1) * a))
    (h2 : 2 * κ * X + 2 * X = S₂ * ((4 * κ ^ 2 - 1) * a + 2 * κ * a - a))
    (harea : X ^ 2 = N * a * ((4 * κ ^ 2 - 1) * a)) :
    0 < -S₁ ∧ 0 < S₂ ∧ ((-S₁ : ℤ) : ℝ) * (a + 2 * κ * a) = X ∧ (S₂ : ℝ) * (2 * κ * a - a) = X ∧
      (N : ℤ) = -S₁ * S₂ ∧ 3 * (-S₁) < S₂ ∧
      2 * κ = ((S₂ : ℝ) + (-S₁ : ℤ)) / ((S₂ : ℝ) - (-S₁ : ℤ)) := by
  have hκsq : 1 / 4 < κ ^ 2 := by
    have h' : (1 / 2) * (1 / 2) < κ * κ := mul_lt_mul'' hκ1 hκ1 (by norm_num) (by norm_num)
    have : κ ^ 2 = κ * κ := sq κ
    linarith
  have e1 : (1 - κ) * (X + S₁ * (a * (1 + 2 * κ))) = 0 := by linear_combination (-1 / 2 : ℝ) * h1
  have e2 : (κ + 1) * (X - S₂ * (a * (2 * κ - 1))) = 0 := by linear_combination (1 / 2 : ℝ) * h2
  have hM : ((-S₁ : ℤ) : ℝ) * (a + 2 * κ * a) = X := by
    have := (mul_eq_zero.mp e1).resolve_left (by linarith)
    push_cast; linear_combination -this
  have hM' : (S₂ : ℝ) * (2 * κ * a - a) = X := by
    have := (mul_eq_zero.mp e2).resolve_left (by linarith)
    linear_combination -this
  have hpa : 0 < a + 2 * κ * a := by
    have := mul_pos ha (by linarith : (0 : ℝ) < 1 + 2 * κ); linarith
  have hpc : 0 < 2 * κ * a - a := by
    have := mul_pos ha (by linarith : (0 : ℝ) < 2 * κ - 1); linarith
  have hMpos : (0 : ℝ) < ((-S₁ : ℤ) : ℝ) := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hpa.le
    linarith
  have hM'pos : (0 : ℝ) < (S₂ : ℝ) := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hpc.le
    linarith
  set M : ℤ := -S₁ with hMdef
  have hMz : 0 < M := by exact_mod_cast hMpos
  have hM'z : 0 < S₂ := by exact_mod_cast hM'pos
  
  have hprod : ((M : ℝ) * S₂ - N) * (a ^ 2 * (4 * κ ^ 2 - 1)) = 0 := by
    linear_combination ((S₂ : ℝ) * (2 * κ * a - a)) * hM + X * hM' + harea
  have hq : 0 < a ^ 2 * (4 * κ ^ 2 - 1) := mul_pos (pow_pos ha 2) (by linarith)
  have hN : (M : ℝ) * S₂ = N := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hq.ne')
  have hNz : (N : ℤ) = M * S₂ := by exact_mod_cast hN.symm
  
  have hlt : 3 * M < S₂ := by
    have e : (S₂ : ℝ) * (2 * κ - 1) = M * (1 + 2 * κ) := by
      have : a * ((S₂ : ℝ) * (2 * κ - 1) - M * (1 + 2 * κ)) = 0 := by
        linear_combination hM' - hM
      linear_combination (mul_eq_zero.mp this).resolve_left ha.ne'
    have e4 : ((S₂ : ℝ) - 3 * M) * (2 * κ - 1) = 4 * M * (1 - κ) := by linear_combination e
    have h4 : 0 < 4 * (M : ℝ) * (1 - κ) := mul_pos (by linarith) (by linarith)
    have : (3 * M : ℝ) < S₂ := by
      by_contra hn; push Not at hn
      have := mul_nonpos_of_nonpos_of_nonneg (by linarith : (S₂ : ℝ) - 3 * M ≤ 0)
        (by linarith : (0 : ℝ) ≤ 2 * κ - 1)
      linarith
    exact_mod_cast this
  refine ⟨hMz, hM'z, hM, hM', hNz, hlt, ?_⟩
  have hd : (0 : ℝ) < (S₂ : ℝ) - M := by
    have : (M : ℝ) < S₂ := by exact_mod_cast (by linarith : M < S₂)
    linarith
  rw [eq_div_iff hd.ne']
  have : a * (2 * κ * ((S₂ : ℝ) - M) - ((S₂ : ℝ) + M)) = 0 := by linear_combination hM' - hM
  linear_combination (mul_eq_zero.mp this).resolve_left ha.ne'

theorem Row4.P5 (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) :
    ∃ M M' : ℤ, 0 < M ∧ 0 < M' ∧ (M : ℝ) * (a + c) = D.target.oppLen 0 ∧
      (M' : ℝ) * (c - a) = D.target.oppLen 0 ∧ (N : ℤ) = M * M' ∧
      (2 : ℤ) ∣ M - N ∧ (2 : ℤ) ∣ M' - N ∧ 3 * M < M' ∧
      c / a = ((M' : ℝ) + M) / ((M' : ℝ) - M) ∧
      D.target.oppLen 0 ^ 2 = N * a * b ∧ a * b = c ^ 2 - a ^ 2 := by
  obtain ⟨κ, hκ1, hκ2, ha, hX, hc, hb, hY, hX1⟩ := Row4.sides D h hA hB
  have hκsq : κ ^ 2 < 1 := by
    have h' : κ * κ < κ * 1 := mul_lt_mul_of_pos_left hκ2 (by linarith)
    have : κ ^ 2 = κ * κ := sq κ
    linarith
  have hκsq' : 1 / 4 < κ ^ 2 := by
    have h' : (1 / 2) * (1 / 2) < κ * κ := mul_lt_mul'' hκ1 hκ1 (by norm_num) (by norm_num)
    have : κ ^ 2 = κ * κ := sq κ
    linarith
  have hG : 0 < 16 * κ ^ 2 * (1 - κ ^ 2) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hb0 : 0 < (4 * κ ^ 2 - 1) * a := mul_pos (by linarith) ha
  obtain ⟨S₁, S₂, hS1, hS2, -, -, e1, e2⟩ :=
    Row4.invariants D hα h hA hB ⟨rfl, hX1⟩ (rfl : D.target.oppLen 2 = D.target.oppLen 2)
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
  set X := D.target.oppLen 0 with hXdef
  
  have hA' := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA', mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hX1, ← hXdef, hY] at hT
  subst hb hc
  have key : (16 * κ ^ 2 * (1 - κ ^ 2)) * ((X ^ 2 - N * a * ((4 * κ ^ 2 - 1) * a))
      * (X ^ 2 + N * a * ((4 * κ ^ 2 - 1) * a))) = 0 := by
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hsum : 0 < X ^ 2 + N * a * ((4 * κ ^ 2 - 1) * a) := add_pos_of_pos_of_nonneg (pow_pos hX 2)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) ha.le) hb0.le)
  have harea : X ^ 2 = N * a * ((4 * κ ^ 2 - 1) * a) := by
    rcases mul_eq_zero.mp key with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hsum.ne'
  have h1 : 2 * κ * X - 2 * X = S₁ * (a + 2 * κ * a - (4 * κ ^ 2 - 1) * a) := by
    linear_combination e1 - hY
  have h2 : 2 * κ * X + 2 * X = S₂ * ((4 * κ ^ 2 - 1) * a + 2 * κ * a - a) := by
    linear_combination e2 - hY
  obtain ⟨hMz, hM'z, hM, hM', hNz, hlt, hratio⟩ := Row4.P5_alg ha hX hκ1 hκ2 h1 h2 harea
  refine ⟨-S₁, S₂, hMz, hM'z, hM, hM', hNz, ?_, hS2, hlt, ?_, harea, by ring⟩
  · rw [show -S₁ - (N : ℤ) = -(S₁ - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS1) (dvd_mul_right 2 _)
  · rw [← hratio, mul_div_assoc, div_self ha.ne', mul_one]

theorem Row4.not_two_mod_four (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) : (HMod.hMod (N) (4)) ≠ 2 := by
  obtain ⟨M, M', -, -, -, -, hN, hM2, hM'2, -⟩ := Row4.P5 D hα h hA hB
  intro h4
  have hN2 : (2 : ℤ) ∣ (N : ℤ) := by omega
  obtain ⟨u, hu⟩ : (2 : ℤ) ∣ M := by
    have := dvd_add hM2 hN2; rwa [sub_add_cancel] at this
  obtain ⟨v, hv⟩ : (2 : ℤ) ∣ M' := by
    have := dvd_add hM'2 hN2; rwa [sub_add_cancel] at this
  obtain ⟨w, hw⟩ : ∃ w, u * v = w := ⟨_, rfl⟩
  have : (N : ℤ) = 4 * w := by rw [hN, hu, hv, ← hw]; ring
  omega

theorem Row4.L7 {k p q r : ℕ} (hk : 2 ≤ k)
    (h : k * (2 * k + 1) = p * k ^ 2 + q * (2 * k + 1) + r * (k * (k + 1))) :
    (p = 0 ∧ q = k ∧ r = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 1) := by
  have hk0 : 0 < k := by omega
  
  have hdiv : k ∣ q * (2 * k + 1) := by
    have h1 : k ∣ p * k ^ 2 + r * (k * (k + 1)) :=
      dvd_add (Dvd.intro (p * k) (by ring)) (Dvd.intro (r * (k + 1)) (by ring))
    have h2 : k ∣ (p * k ^ 2 + r * (k * (k + 1))) + q * (2 * k + 1) := by
      rw [show (p * k ^ 2 + r * (k * (k + 1))) + q * (2 * k + 1)
        = p * k ^ 2 + q * (2 * k + 1) + r * (k * (k + 1)) by ring, ← h]
      exact Dvd.intro _ rfl
    exact (Nat.dvd_add_right h1).mp h2
  have hcop : Nat.Coprime k (2 * k + 1) := by
    rw [Nat.coprime_mul_right_add_right]; exact Nat.coprime_one_right k
  have hkq : k ∣ q := hcop.dvd_of_dvd_mul_right hdiv
  have hqk : q ≤ k := by
    by_contra hn; push Not at hn
    have : k * (2 * k + 1) < q * (2 * k + 1) := Nat.mul_lt_mul_of_pos_right hn (by omega)
    nlinarith
  obtain ⟨t, rfl⟩ := hkq
  have ht : t ≤ 1 := by
    by_contra hn; push Not at hn
    have : k * 2 ≤ k * t := Nat.mul_le_mul_left k hn
    nlinarith
  interval_cases t
  · 
    right
    have e : k * (p * k + r * (k + 1)) = k * (2 * k + 1) := by rw [h]; ring
    have e' := Nat.eq_of_mul_eq_mul_left hk0 e
    have hr : r ≤ 1 := by
      by_contra hn; push Not at hn
      have : 2 * (k + 1) ≤ r * (k + 1) := Nat.mul_le_mul_right _ hn
      nlinarith
    interval_cases r
    · exfalso
      have hp : p ≤ 2 ∨ 3 ≤ p := by omega
      rcases hp with hp | hp
      · have : p * k ≤ 2 * k := Nat.mul_le_mul_right _ hp
        linarith
      · have : 3 * k ≤ p * k := Nat.mul_le_mul_right _ hp
        linarith
    · refine ⟨?_, by ring, rfl⟩
      have e2 : p * k = 1 * k := by linarith
      exact Nat.eq_of_mul_eq_mul_right hk0 e2
  · 
    left
    have e : p * k ^ 2 + r * (k * (k + 1)) = 0 := by
      have : k * 1 * (2 * k + 1) = k * (2 * k + 1) := by ring
      linarith
    have hp : p * k ^ 2 = 0 := (Nat.add_eq_zero_iff.mp e).1
    have hr : r * (k * (k + 1)) = 0 := (Nat.add_eq_zero_iff.mp e).2
    refine ⟨?_, by ring, ?_⟩
    · rcases Nat.mul_eq_zero.mp hp with h' | h'
      · exact h'
      · exact absurd h' (pow_pos hk0 2).ne'
    · rcases Nat.mul_eq_zero.mp hr with h' | h'
      · exact h'
      · exact absurd h' (Nat.mul_pos hk0 (Nat.succ_pos k)).ne'

theorem Row4.prime_leg_words (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) (hN : N.Prime) :
    ∃ k : ℕ, 2 ≤ k ∧ N = 2 * k + 1 ∧ D.target.oppLen 0 = a + c ∧
      (k : ℝ) * c = (k + 1) * a ∧ (k : ℝ) ^ 2 * b = N * a ∧
      ∀ p q r : ℕ, D.target.oppLen 0 = p * a + q * b + r * c →
        (p = 0 ∧ q = k ∧ r = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 1) := by
  obtain ⟨M, M', hM0, hM'0, hM, hM', hNM, hM2, -, hlt, -, -, hab⟩ := Row4.P5 D hα h hA hB
  obtain ⟨κ, -, -, ha, -, -, -, -, -⟩ := Row4.sides D h hA hB
  have hN2 := hN.two_le
  
  have hM1 : M = 1 := by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM0.le
    have hmN : (m : ℤ) < N := by
      have := mul_pos hM0 (show (0 : ℤ) < M' - 1 by linarith)
      linarith
    have hdvd : m ∣ N := by
      have : (m : ℤ) ∣ (N : ℤ) := ⟨M', hNM⟩
      exact_mod_cast this
    rcases (Nat.dvd_prime hN).mp hdvd with h1 | h1
    · rw [h1]; norm_num
    · exfalso; rw [h1] at hmN; exact lt_irrefl _ hmN
  subst hM1
  have hM'N : M' = N := by linarith
  have hN4 : 4 ≤ N := by omega
  obtain ⟨k, hk⟩ : ∃ k, N = 2 * k + 1 := ⟨(N - 1) / 2, by omega⟩
  have hk2 : 2 ≤ k := by omega
  
  rw [hM'N] at hM'
  push_cast at hM hM'
  have hkN : (N : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
  have hkc : (k : ℝ) * c = (k + 1) * a := by
    linear_combination (1 / 2 : ℝ) * hM' - (1 / 2 : ℝ) * hM - (1 / 2 : ℝ) * (c - a) * hkN
  have hkb : (k : ℝ) ^ 2 * b = N * a := by
    have e : a * ((k : ℝ) ^ 2 * b - N * a) = 0 := by
      linear_combination (k : ℝ) ^ 2 * hab + ((k : ℝ) * c + (k + 1) * a) * hkc - a ^ 2 * hkN
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha.ne')
  refine ⟨k, hk2, hk, by linear_combination -hM, hkc, hkb, fun p q r hw => ?_⟩
  apply Row4.L7 hk2
  have e : a * ((k : ℝ) * (2 * k + 1) - (p * k ^ 2 + q * (2 * k + 1) + r * (k * (k + 1)))) = 0 := by
    linear_combination (k : ℝ) ^ 2 * hM + (k : ℝ) ^ 2 * hw + ((r : ℝ) * k - k) * hkc
      + (q : ℝ) * hkb + (q : ℝ) * a * hkN
  have e2 := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha.ne')
  exact_mod_cast e2

end Erdos634.Geometry
end PackMod_23_03

section PackMod_23_04
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Row11.boundary_baseAlpha (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α) (hP1 : D.target.angleAt 1 = α)
    (hP2 : D.target.angleAt 2 = α + 2 * β) :
    ∃ K M : ℤ, (2 : ℤ) ∣ K - N ∧ (2 : ℤ) ∣ M - N ∧ |K| ≤ N ∧ |M| ≤ N ∧
      (K : ℝ) * (c + b - a) = D.target.oppLen 2 + D.target.oppLen 0 + D.target.oppLen 1 ∧
      (M : ℝ) * (a + b + c) = D.target.oppLen 2 + D.target.oppLen 0 + D.target.oppLen 1 := by
  set anc := (D.target.leftUnit 0).angle with hancdef
  have eα : ((α : ℝ) : Real.Angle)
      = ((((-1 : ℤ) : ℝ) * Real.pi + ((2 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have eA : ((α + 2 * β : ℝ) : Real.Angle)
      = ((((3 : ℤ) : ℝ) * Real.pi + ((-4 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have htarget : ∀ b' : ZMod 2, ∀ k,
      ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα b' anc).L := by
    intro b' k
    fin_cases k
    · show ((D.target.angleAt 0 : ℝ) : Real.Angle) ∈ _
      rw [hP0, eα]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 1 : ℝ) : Real.Angle) ∈ _
      rw [hP1, eα]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 2 : ℝ) : Real.Angle) ∈ _
      rw [hP2, eA]; exact chiAt_mem _ _ _ _ _ _
  have hmodel : ∀ b' : ZMod 2, ∀ k,
      ((D.model.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα b' anc).L :=
    fun b' => D.model.threeAlpha_angles_mem hα hrel h b'
  
  have hc1 : ∀ b' : ZMod 2, (chiAt α hα b' anc).chi ((α : ℝ) : Real.Angle) = -1 := by
    intro b'
    rw [eα, chiAt_chi, if_neg]
    have h1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h1, h2, mul_zero, add_zero]
    decide
  have hc2 : ∀ b' : ZMod 2, (chiAt α hα b' anc).chi ((α + 2 * β : ℝ) : Real.Angle) = -1 := by
    intro b'
    rw [eA, chiAt_chi, if_neg]
    have h1 : ((3 : ℤ) : ZMod 2) = 1 := by decide
    have h2 : ((-4 : ℤ) : ZMod 2) = 0 := by decide
    rw [h1, h2, mul_zero, add_zero]
    decide
  have hPK : ∀ b' : ZMod 2, (chiAt α hα b' anc).paperK D.target
      = D.target.oppLen 2 + D.target.oppLen 0 + D.target.oppLen 1 := by
    intro b'
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, hc1, hc2]
    ring
  have hchi2 : ∀ b' : ZMod 2,
      (chiAt α hα b' anc).chi ((D.target.angleAt (0 + 2) : ℝ) : Real.Angle) = -1 := by
    intro b'
    rw [show (0 : Fin 3) + 2 = 2 from rfl, hP2, hc2]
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
  rw [hMp, hchi2, hPK] at hSe
  rw [hMm, hchi2, hPK] at hSe'
  refine ⟨-S, S', ?_, hS2', ?_, hSN', ?_, ?_⟩
  · rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)
  · rw [abs_neg]; exact hSN
  · push_cast; linear_combination hSe
  · linear_combination hSe'

theorem Row11.sides (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α) (hP1 : D.target.angleAt 1 = α)
    (hP2 : D.target.angleAt 2 = α + 2 * β) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 0 < c ∧ 0 < D.target.oppLen 0 ∧
      a = s * c ∧ b = (1 - s ^ 2) * c ∧
      D.target.oppLen 2 = (2 - s ^ 2) * D.target.oppLen 0 ∧
      D.target.oppLen 1 = D.target.oppLen 0 := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, -⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hA2 : Real.sin (α + 2 * β) = 2 * Real.sin α * Real.cos α := by
    rw [show α + 2 * β = Real.pi - 2 * α by linarith, Real.sin_pi_sub, Real.sin_two_mul]
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, hA2] at lt0
  rw [hP1, hP2, hA2] at lt1
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos (by linarith)
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have e := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at e
    have p := Real.sin_sq_add_cos_sq (α / 2)
    linear_combination e + 2 * p
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hX : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set X₁ := D.target.oppLen 1 with hX1def
  set Y := D.target.oppLen 2 with hYdef
  have ha : a = 2 * u * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  have hY : Y = 2 * Real.cos α * X := mul_left_cancel₀ hsα.ne' (by linear_combination lt0)
  have hY1 : Y = 2 * Real.cos α * X₁ := mul_left_cancel₀ hsα.ne' (by linear_combination lt1)
  have hX1 : X₁ = X :=
    mul_left_cancel₀ (mul_pos two_pos hcα).ne' (by linear_combination hY - hY1)
  refine ⟨2 * u, by linarith, by linarith, hc, hX, ?_, ?_, ?_, hX1⟩
  · rw [ha]
  · rw [hb]; ring
  · rw [hY, hcos]; ring

theorem Row11.L4 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K M : ℤ} (hM : 1 ≤ M) (_hK : 1 ≤ K)
    (h : (K : ℝ) * (1 - s) * (2 + s) = M * (1 + s) * (2 - s)) :
    M < K ∧ s ^ 2 + ((((K + M : ℤ) : ℚ) / ((K - M : ℤ) : ℚ) : ℚ) : ℝ) * s - 2 = 0 ∧
      (1 : ℚ) < ((K + M : ℤ) : ℚ) / ((K - M : ℤ) : ℚ) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e : ((K : ℝ) - M) * ((1 - s) * (2 + s)) = 2 * s * M := by linear_combination h
  have hKM : M < K := by
    have hpos : 0 < (1 - s) * (2 + s) := mul_pos (by linarith) (by linarith)
    have : (0 : ℝ) < (K : ℝ) - M := by
      by_contra hn; push Not at hn
      have := mul_nonpos_of_nonpos_of_nonneg hn hpos.le
      have := mul_pos hs0 (by linarith : (0 : ℝ) < M)
      linarith
    exact_mod_cast (by linarith : (M : ℝ) < K)
  have hD : (0 : ℝ) < (K : ℝ) - M := by
    have : (M : ℝ) < K := by exact_mod_cast hKM
    linarith
  have hD' : (K : ℝ) - M ≠ 0 := hD.ne'
  refine ⟨hKM, ?_, ?_⟩
  · have hlam : ((K : ℝ) + M) / ((K : ℝ) - M) * ((K : ℝ) - M) = (K : ℝ) + M :=
      div_mul_cancel₀ _ hD'
    have e2 : ((K : ℝ) - M) * (s ^ 2 + ((K : ℝ) + M) / ((K : ℝ) - M) * s - 2) = 0 := by
      linear_combination (-1 : ℝ) * h + s * hlam
    have e3 := (mul_eq_zero.mp e2).resolve_left hD'
    push_cast
    linear_combination e3
  · have hDq : (0 : ℚ) < ((K - M : ℤ) : ℚ) := by exact_mod_cast (show (0 : ℤ) < K - M by omega)
    rw [lt_div_iff₀ hDq]
    push_cast
    have : (0 : ℚ) < M := by exact_mod_cast (show (0 : ℤ) < M by omega)
    linarith

theorem Row11.L5a {s : ℝ} (hs : ¬ ∃ r : ℚ, s = r) (hs0 : 0 < s) (hs1 : s < 1) {K M : ℤ}
    (hM : 1 ≤ M) (hKM : (K : ℝ) * (1 - s) * (2 + s) = M * (1 + s) * (2 - s))
    {na nb nc : ℕ} (hw : (na * s + nb * (1 - s ^ 2) + nc) * (2 + s) = M * (1 + s)) : False := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  
  have e : ((K : ℝ) - M) * ((1 - s) * (2 + s)) = 2 * s * M := by linear_combination hKM
  have hpos : 0 < (1 - s) * (2 + s) := mul_pos (by linarith) (by linarith)
  have hD : (0 : ℝ) < (K : ℝ) - M := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hpos.le
    have := mul_pos hs0 (by linarith : (0 : ℝ) < M)
    linarith
  have hDz : (0 : ℤ) < K - M := by
    have : M < K := by exact_mod_cast (by linarith : (M : ℝ) < K)
    omega
  
  have hq : ((K : ℝ) - M) * s ^ 2 + ((K : ℝ) + M) * s - 2 * ((K : ℝ) - M) = 0 := by
    linear_combination (-1 : ℝ) * hKM
  
  have h1 : (((-K ^ 2 * M + K ^ 2 * na + K ^ 2 * nc + 2 * K * M ^ 2 - 4 * K * M * na
      - 2 * K * M * nc - M ^ 3 + 3 * M ^ 2 * na - 4 * M ^ 2 * nb + M ^ 2 * nc : ℤ)) : ℝ) * s
      + (((-(K - M) * (K * M - 2 * K * na - 2 * K * nc - M ^ 2 + 2 * M * na - 4 * M * nb
        + 2 * M * nc) : ℤ)) : ℝ) = 0 := by
    push_cast
    linear_combination (((K : ℝ) - M) ^ 2) * hw
      - ((K : ℝ) * na - K * nb * s - K * nb - M * na + M * nb * s + 3 * M * nb) * hq
  obtain ⟨hp1, hp0⟩ := irr_coord_eq_zero hs h1
  have key : M * (4 * ((K - M) * na + (K + M) * nb) + (K - M) ^ 2) = 0 := by
    linear_combination hp0 - 2 * hp1
  have hpos' : 0 < M * (4 * ((K - M) * na + (K + M) * nb) + (K - M) ^ 2) := by
    have h3 : 0 ≤ (K - M) * (na : ℤ) := mul_nonneg hDz.le (Nat.cast_nonneg _)
    have h4 : 0 ≤ (K + M) * (nb : ℤ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h5 : 0 < (K - M) ^ 2 := pow_pos hDz 2
    exact mul_pos (by linarith) (by linarith)
  linarith

theorem Row11.setup (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α) (hP1 : D.target.angleAt 1 = α) :
    ∃ (s : ℝ) (K M : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧
      (2 : ℤ) ∣ K - N ∧ (2 : ℤ) ∣ M - N ∧ |K| ≤ N ∧ |M| ≤ N ∧ 1 ≤ M ∧ 1 ≤ K ∧
      (K : ℝ) * (1 - s) * (2 + s) = M * (1 + s) * (2 - s) ∧
      D.target.oppLen 0 * (2 + s) = M * c * (1 + s) ∧
      D.target.oppLen 2 = (2 - s ^ 2) * D.target.oppLen 0 := by
  have hP2 : D.target.angleAt 2 = α + 2 * β := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  obtain ⟨K, M, hK2, hM2, hKN, hMN, hK, hM⟩ := Row11.boundary_baseAlpha D hα hrel h hP0 hP1 hP2
  obtain ⟨s, hs0, hs1, hc, hX, ha, hb, hY, hX1⟩ := Row11.sides D hrel h hP0 hP1 hP2
  rw [hX1, hY] at hK hM
  set X := D.target.oppLen 0 with hXdef
  subst ha hb
  have hleg : X * (2 + s) = M * c * (1 + s) := by
    have e : (2 - s) * (X * (2 + s) - M * c * (1 + s)) = 0 := by linear_combination -hM
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
  have hKMe : (K : ℝ) * (1 - s) * (2 + s) = M * (1 + s) * (2 - s) := by
    have e : c * ((K : ℝ) * (1 - s) * (2 + s) - M * (1 + s) * (2 - s)) = 0 := by
      linear_combination hK - hM
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc.ne')
  have hMpos : (0 : ℝ) < M := by
    have h1 : 0 < M * c * (1 + s) := by rw [← hleg]; exact mul_pos hX (by linarith)
    by_contra hn; push Not at hn
    have : (M : ℝ) * c * (1 + s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hc.le) (by linarith)
    linarith
  have hKpos : (0 : ℝ) < K := by
    have h1 : 0 < (M : ℝ) * (1 + s) * (2 - s) := mul_pos (mul_pos hMpos (by linarith)) (by linarith)
    rw [← hKMe] at h1
    by_contra hn; push Not at hn
    have : (K : ℝ) * (1 - s) * (2 + s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn (by linarith)) (by linarith)
    linarith
  refine ⟨s, K, M, hs0, hs1, hc, rfl, rfl, hK2, hM2, hKN, hMN, ?_, ?_, hKMe, hleg, hY⟩
  · have : (0 : ℤ) < M := by exact_mod_cast hMpos
    omega
  · have : (0 : ℤ) < K := by exact_mod_cast hKpos
    omega

theorem Row11.rational (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α) (hP1 : D.target.angleAt 1 = α) :
    ∃ r : ℚ, a = (r : ℝ) * c := by
  obtain ⟨s, K, M, hs0, hs1, hc, ha, hb, -, -, -, -, hM1, -, hKM, hleg, -⟩ :=
    Row11.setup D hα hrel h hP0 hP1
  by_contra hrat
  have hirr : ¬ ∃ r : ℚ, s = r := fun ⟨r, hr⟩ => hrat ⟨r, by rw [ha, hr]⟩
  obtain ⟨na, nb, nc, hw⟩ := D.side_word_threeAlpha h 0
  rw [ha, hb] at hw
  have hw' : (na * s + nb * (1 - s ^ 2) + nc) * (2 + s) = M * (1 + s) := by
    refine mul_left_cancel₀ hc.ne' ?_
    linear_combination (-(2 + s)) * hw + hleg
  exact Row11.L5a hirr hs0 hs1 hM1 hKM hw'

end Erdos634.Geometry
end PackMod_23_04

section PackMod_23_05
open scoped Classical

namespace Erdos634.Geometry

theorem Row2.det_sub_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) :
    (A - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = -x ^ 3 + (A 0 0 + A 1 1 + A 2 2) * x ^ 2
        - (A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 - A 1 2 * A 2 1 - A 0 1 * A 1 0
            - A 0 2 * A 2 0) * x
        + (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2
            + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem Row2.neg_eigen_det (D : Fin 3 → Fin 3 → ℕ) {μ : ℝ} (hμ : ¬ ∃ r : ℚ, μ = r) {p : ℤ}
    (hp : μ ^ 2 = p)
    (hdet : (Matrix.of (fun i j => (D i j : ℝ)) - μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0) :
    (Matrix.of (fun i j => (D i j : ℝ)) + μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => (D i j : ℝ)) with hAdef
  have hchar := Row2.det_sub_smul A μ
  rw [hdet] at hchar
  simp only [hAdef, Matrix.of_apply] at hchar
  
  have e : (((-p - ((D 0 0 : ℤ) * D 1 1 + (D 0 0 : ℤ) * D 2 2 + (D 1 1 : ℤ) * D 2 2
        - (D 1 2 : ℤ) * D 2 1 - (D 0 1 : ℤ) * D 1 0 - (D 0 2 : ℤ) * D 2 0)) : ℤ) : ℝ) * μ
      + ((((D 0 0 : ℤ) + D 1 1 + D 2 2) * p
        + ((D 0 0 : ℤ) * D 1 1 * D 2 2 - (D 0 0 : ℤ) * D 1 2 * D 2 1 - (D 0 1 : ℤ) * D 1 0 * D 2 2
          + (D 0 1 : ℤ) * D 1 2 * D 2 0 + (D 0 2 : ℤ) * D 1 0 * D 2 1
          - (D 0 2 : ℤ) * D 1 1 * D 2 0) : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination (-1 : ℝ) * hchar
      + (μ - ((D 0 0 : ℝ) + D 1 1 + D 2 2)) * hp
  obtain ⟨hq, hp'⟩ := irr_coord_eq_zero hμ e
  have hq' := congrArg (fun z : ℤ => (z : ℝ)) hq
  have hp'' := congrArg (fun z : ℤ => (z : ℝ)) hp'
  push_cast at hq' hp''
  have h2 := Row2.det_sub_smul A (-μ)
  rw [neg_smul, sub_neg_eq_add] at h2
  rw [h2]
  simp only [hAdef, Matrix.of_apply]
  linear_combination (-μ) * hq' + hp'' + (μ + ((D 0 0 : ℝ) + D 1 1 + D 2 2)) * hp

theorem Row2.lemmaD (D : Fin 3 → Fin 3 → ℕ) (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) {μ : ℝ}
    (hμ : ¬ ∃ r : ℚ, μ = r) {p : ℤ} (hp : μ ^ 2 = p)
    (hDv : ∀ i, ∑ j, (D i j : ℝ) * v j = μ * v i) (hrow : ∀ i, ∃ j, 0 < D i j)
    (hA : (0 < D 2 1 ∧ 0 < D 1 2) ∨ (0 < D 2 2 ∧ 0 < D 1 1))
    (hB : (0 < D 2 0 ∧ 0 < D 0 2) ∨ (0 < D 2 2 ∧ 0 < D 0 0)) :
    D 0 0 = 0 ∧ D 0 1 = 0 ∧ D 1 0 = 0 ∧ D 1 1 = 0 ∧ D 2 2 = 0 ∧
      0 < D 0 2 ∧ 0 < D 1 2 ∧ 0 < D 2 0 ∧ 0 < D 2 1 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => (D i j : ℝ)) with hAdef
  
  have hdet1 : (A - μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, fun h => (hv 0).ne' (congrFun h 0), ?_⟩
    ext i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have : (Matrix.mulVec A v) i = ∑ j, (D i j : ℝ) * v j := by
      simp [hAdef, Matrix.mulVec, dotProduct]
    rw [this, hDv i, sub_self]
  have hdet2 := Row2.neg_eigen_det D hμ hp hdet1
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet2
  have hDw : ∀ i, ∑ j, (D i j : ℝ) * w j = -μ * w i := by
    intro i
    have h := congrFun hw i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have : (Matrix.mulVec (Matrix.of fun i j => (D i j : ℝ)) w) i = ∑ j, (D i j : ℝ) * w j := by
      simp [Matrix.mulVec, dotProduct]
    rw [this] at h
    linarith
  
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j => |w j| / v j)
    Finset.univ_nonempty
  set t := |w i₀| / v i₀ with htdef
  have hle : ∀ j, |w j| ≤ t * v j := fun j => by
    have := hi₀ j (Finset.mem_univ _)
    rwa [div_le_iff₀ (hv j)] at this
  have ht : 0 < t := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hc; push Not at hc; exact hw0 (funext hc)
    have h1 : 0 < |w j| := abs_pos.mpr hj
    have h2 := hle j
    have h3 := hv j
    by_contra ht'; push Not at ht'
    have := mul_nonpos_of_nonpos_of_nonneg ht' h3.le
    linarith
  have htv : ∀ j, 0 < t * v j := fun j => mul_pos ht (hv j)
  have hi₀eq : |w i₀| = t * v i₀ := by rw [htdef, div_mul_cancel₀ _ (hv i₀).ne']
  
  have sgn : ∀ i j, (w i = t * v i → 0 < D i j → w j = -(t * v j)) ∧
      (w i = -(t * v i) → 0 < D i j → w j = t * v j) := by
    intro i j
    have e1 := hDw i
    have e2 := hDv i
    constructor
    · intro hi hij
      have hsum : ∑ k, (D i k : ℝ) * (t * v k + w k) = 0 := by
        rw [Fin.sum_univ_three] at e1 e2 ⊢
        rw [hi] at e1
        linear_combination e1 + t * e2
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ (D i k : ℝ) * (t * v k + w k) := fun k _ =>
        mul_nonneg (Nat.cast_nonneg _) (by have := hle k; have := neg_abs_le (w k); linarith)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ _)
      have hD : (0 : ℝ) < D i j := by exact_mod_cast hij
      have := (mul_eq_zero.mp h0).resolve_left hD.ne'
      linarith
    · intro hi hij
      have hsum : ∑ k, (D i k : ℝ) * (t * v k - w k) = 0 := by
        rw [Fin.sum_univ_three] at e1 e2 ⊢
        rw [hi] at e1
        linear_combination -e1 + t * e2
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ (D i k : ℝ) * (t * v k - w k) := fun k _ =>
        mul_nonneg (Nat.cast_nonneg _) (by have := hle k; have := le_abs_self (w k); linarith)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ _)
      have hD : (0 : ℝ) < D i j := by exact_mod_cast hij
      have := (mul_eq_zero.mp h0).resolve_left hD.ne'
      linarith
  
  have self0 : ∀ i, (w i = t * v i ∨ w i = -(t * v i)) → D i i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < D i i := Nat.pos_of_ne_zero hne
    have := htv i
    rcases hi with hi | hi
    · have := (sgn i i).1 hi hpos; linarith
    · have := (sgn i i).2 hi hpos; linarith
  have hi₀S : w i₀ = t * v i₀ ∨ w i₀ = -(t * v i₀) := by
    rcases abs_choice (w i₀) with h | h
    · left; rw [← h, hi₀eq]
    · right; rw [← hi₀eq, h, neg_neg]
  
  by_cases hcp : w 2 = t * v 2
  · have h22 := self0 2 (Or.inl hcp)
    have hA' : 0 < D 2 1 ∧ 0 < D 1 2 := by
      rcases hA with h | h
      · exact h
      · omega
    have hB' : 0 < D 2 0 ∧ 0 < D 0 2 := by
      rcases hB with h | h
      · exact h
      · omega
    have hw1 := (sgn 2 1).1 hcp hA'.1
    have hw0 := (sgn 2 0).1 hcp hB'.1
    have h00 := self0 0 (Or.inr hw0)
    have h11 := self0 1 (Or.inr hw1)
    have h01 : D 0 1 = 0 := by
      by_contra hne
      have := (sgn 0 1).2 hw0 (Nat.pos_of_ne_zero hne)
      have := htv 1
      linarith
    have h10 : D 1 0 = 0 := by
      by_contra hne
      have := (sgn 1 0).2 hw1 (Nat.pos_of_ne_zero hne)
      have := htv 0
      linarith
    exact ⟨h00, h01, h10, h11, h22, hB'.2, hA'.2, hB'.1, hA'.1⟩
  by_cases hcm : w 2 = -(t * v 2)
  · have h22 := self0 2 (Or.inr hcm)
    have hA' : 0 < D 2 1 ∧ 0 < D 1 2 := by
      rcases hA with h | h
      · exact h
      · omega
    have hB' : 0 < D 2 0 ∧ 0 < D 0 2 := by
      rcases hB with h | h
      · exact h
      · omega
    have hw1 := (sgn 2 1).2 hcm hA'.1
    have hw0 := (sgn 2 0).2 hcm hB'.1
    have h00 := self0 0 (Or.inl hw0)
    have h11 := self0 1 (Or.inl hw1)
    have h01 : D 0 1 = 0 := by
      by_contra hne
      have := (sgn 0 1).1 hw0 (Nat.pos_of_ne_zero hne)
      have := htv 1
      linarith
    have h10 : D 1 0 = 0 := by
      by_contra hne
      have := (sgn 1 0).1 hw1 (Nat.pos_of_ne_zero hne)
      have := htv 0
      linarith
    exact ⟨h00, h01, h10, h11, h22, hB'.2, hA'.2, hB'.1, hA'.1⟩
  
  exfalso
  have hno2 : ∀ i, (w i = t * v i ∨ w i = -(t * v i)) → D i 2 = 0 := by
    intro i hi
    by_contra hne
    have hpos := Nat.pos_of_ne_zero hne
    rcases hi with hi | hi
    · exact hcm ((sgn i 2).1 hi hpos)
    · exact hcp ((sgn i 2).2 hi hpos)
  have ha : w 0 = t * v 0 ∨ w 0 = -(t * v 0) := by
    have hcase : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
    rcases hcase with h | h | h
    · rw [h] at hi₀S; exact hi₀S
    · rw [h] at hi₀S
      obtain ⟨j, hj⟩ := hrow 1
      have hjcase : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hjcase with rfl | rfl | rfl
      · rcases hi₀S with h' | h'
        · right; exact (sgn 1 0).1 h' hj
        · left; exact (sgn 1 0).2 h' hj
      · exact absurd (self0 1 hi₀S) hj.ne'
      · exact absurd (hno2 1 hi₀S) hj.ne'
    · rw [h] at hi₀S
      rcases hi₀S with h' | h'
      · exact absurd h' hcp
      · exact absurd h' hcm
  have h02 := hno2 0 ha
  have h00 := self0 0 ha
  omega

theorem Row2.lemmaD_scale (D : Fin 3 → Fin 3 → ℕ) (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) {μ : ℝ}
    (hμ : ¬ ∃ r : ℚ, μ = r) {p : ℤ} (hp : μ ^ 2 = p)
    (hDv : ∀ i, ∑ j, (D i j : ℝ) * v j = μ * v i) (hrow : ∀ i, ∃ j, 0 < D i j)
    (hA : (0 < D 2 1 ∧ 0 < D 1 2) ∨ (0 < D 2 2 ∧ 0 < D 1 1))
    (hB : (0 < D 2 0 ∧ 0 < D 0 2) ∨ (0 < D 2 2 ∧ 0 < D 0 0)) :
    μ * v 0 = D 0 2 * v 2 ∧ μ * v 1 = D 1 2 * v 2 ∧ μ * v 2 = D 2 0 * v 0 + D 2 1 * v 1 := by
  obtain ⟨h00, h01, h10, h11, h22, -⟩ := Row2.lemmaD D v hv hμ hp hDv hrow hA hB
  have e0 := hDv 0
  have e1 := hDv 1
  have e2 := hDv 2
  rw [Fin.sum_univ_three] at e0 e1 e2
  rw [h00, h01] at e0
  rw [h10, h11] at e1
  rw [h22] at e2
  push_cast at e0 e1 e2
  refine ⟨by linarith, by linarith, by linarith⟩

end Erdos634.Geometry
end PackMod_23_05

section PackMod_23_06
namespace Erdos634.BridgeC

open Erdos634.Geometry Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BaseChain
open Erdos634.Placement Erdos634.WallInjective Set

theorem g_ends {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (dir : Plane →ₗ[ℝ] ℝ)
    (p : Fin N × Fin 3) (hp : Erdos634.WallEdges.WallEdge D g c p) :
    g (edgeWest D dir p) = c ∧ g (edgeEast D dir p) = c := by
  classical
  unfold edgeWest edgeEast
  split <;> exact ⟨by first | exact hp.1 | exact hp.2, by first | exact hp.2 | exact hp.1⟩

theorem chain_junctions {N : ℕ} (hN : 0 < N) (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ wallList D g c, g ((D.tile p.1).pts (p.2 + 2)) < c) :
    ∃ E : ℕ → Fin N × Fin 3, ∀ k, k + 1 < (wallList D g c).length →
      edgeEast D dir (E k) = edgeWest D dir (E (k + 1)) := by
  classical
  haveI : Inhabited (Fin N × Fin 3) := ⟨(⟨0, hN⟩, 0)⟩
  obtain ⟨E, hmono, hmem, hsurj, hinj⟩ :=
    Erdos634.ChainEnum.exists_sorted_enum (wallList D g c) (fun p => edgePos D dir p)
      (wallList_nodup D g c)
  set n := (wallList D g c).length with hn
  refine ⟨E, fun k hk1 => ?_⟩
  
  have hlin : ∃ y, g y ≠ c := by
    refine ⟨(D.tile (E k).1).pts ((E k).2 + 2), ?_⟩
    have := hthird (E k) (hmem k (by omega))
    linarith
  
  have hnondeg : ∀ j, j < n → edgePos D dir (E j) < edgeEnd D dir (E j) := by
    intro j hj
    have hw := (mem_wallList D g c (E j)).mp (hmem j hj)
    exact shadow_nondegenerate D g dir c hker (E j).1 (E j).2 hw.1 hw.2
  
  have hnoov : ∀ i j, i < j → j < n → edgeEnd D dir (E i) ≤ edgePos D dir (E j) := by
    intro i j hij hj
    have hi : i < n := lt_trans hij hj
    have hwi := (mem_wallList D g c (E i)).mp (hmem i hi)
    have hwj := (mem_wallList D g c (E j)).mp (hmem j hj)
    have hne : E i ≠ E j := fun h => absurd (hinj i j hi hj h) (Nat.ne_of_lt hij)
    have htile : (E i).1 ≠ (E j).1 := by
      intro h
      exact Erdos634.WallSide.wall_edges_same_tile D g c hlin (E i) (E j) hne h hwi hwj
    have hdisj := shadows_disjoint D g dir c hker (E i).1 (E j).1 htile (E i).2 (E j).2
      hwi.1 hwi.2 (hthird (E i) (hmem i hi)) hwj.1 hwj.2 (hthird (E j) (hmem j hj))
    rcases hdisj with h | h
    · exact h
    · exact absurd h (not_le.mpr (lt_of_le_of_lt (hmono i j (le_of_lt hij) hj) (hnondeg j hj)))
  
  have hreach := base_chain_reach D g c dir hwall a b hab hbase hline hface E hmono hmem hsurj k hk1
  
  have hcontig : edgeEnd D dir (E k) = edgePos D dir (E (k + 1)) :=
    contiguous_of_no_gap (fun j => edgePos D dir (E j)) (fun j => edgeEnd D dir (E j)) n k hk1
      (fun j hj => edgePos_le_edgeEnd D dir (E j)) (fun i j hij hj => hmono i j hij hj) hnoov
      hreach
  
  have hwk := (mem_wallList D g c (E k)).mp (hmem k (by omega))
  have hwk1 := (mem_wallList D g c (E (k + 1))).mp (hmem (k + 1) hk1)
  exact shared_junction D dir {y : Plane | g y = c} (dir_injOn_wall g dir c hker) (E k) (E (k + 1))
    ((g_ends D g c dir (E k) hwk).2) ((g_ends D g c dir (E (k + 1)) hwk1).1) hcontig

theorem junction_frontier_nonvertex {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (a b : Plane)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hvert : ∀ j : Fin 3, D.target.pts j = a ∨ D.target.pts j = b ∨ g (D.target.pts j) < c)
    {p : Plane} (hp : p ∈ D.target.carrier) (hgp : g p = c)
    (hstrict : min (dir a) (dir b) < dir p ∧ dir p < max (dir a) (dir b)) :
    p ∈ frontier D.target.carrier ∧ p ∉ Set.range D.target.pts := by
  refine ⟨hbase (hface p hp hgp), ?_⟩
  rintro ⟨j, hj⟩
  rcases hvert j with h | h | h
  · rw [h] at hj
    rw [← hj] at hstrict
    rcases hstrict with ⟨h1, h2⟩
    rcases le_total (dir a) (dir b) with hle | hle
    · rw [min_eq_left hle] at h1; exact absurd rfl (ne_of_lt h1)
    · rw [max_eq_left hle] at h2; exact absurd rfl (ne_of_lt h2)
  · rw [h] at hj
    rw [← hj] at hstrict
    rcases hstrict with ⟨h1, h2⟩
    rcases le_total (dir a) (dir b) with hle | hle
    · rw [max_eq_right hle] at h2; exact absurd rfl (ne_of_lt h2)
    · rw [min_eq_right hle] at h1; exact absurd rfl (ne_of_lt h1)
  · rw [hj] at h; exact absurd hgp (ne_of_lt h)

theorem avoid_alpha_of_multiset (x y α β γ : ℝ)
    (hmul : ({x, y, α} : Multiset ℝ) = {α, β, γ}) (hαβ : α ≠ β) (hαγ : α ≠ γ) :
    x ≠ α ∧ y ≠ α := by
  classical
  have hmem : ∀ z : ℝ, (z ::ₘ ({α} : Multiset ℝ)) = ({β, γ} : Multiset ℝ) → False := by
    intro z hz
    have : α ∈ ({β, γ} : Multiset ℝ) := by
      rw [← hz]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    rcases this with h | h
    · exact hαβ h
    · exact hαγ h
  constructor
  · intro h
    subst h
    have h2 : (y ::ₘ ({x} : Multiset ℝ)) = ({β, γ} : Multiset ℝ) := by
      have := hmul
      simp only [Multiset.insert_eq_cons] at this ⊢
      exact (Multiset.cons_inj_right x).mp this
    exact hmem y h2
  · intro h
    subst h
    have h2 : (x ::ₘ ({y} : Multiset ℝ)) = ({β, γ} : Multiset ℝ) := by
      have hswap : ({x, y, y} : Multiset ℝ) = (y ::ₘ (x ::ₘ ({y} : Multiset ℝ))) := by
        simp only [Multiset.insert_eq_cons]
        exact Multiset.cons_swap x y _
      rw [hswap] at hmul
      simp only [Multiset.insert_eq_cons] at hmul
      exact (Multiset.cons_inj_right y).mp hmul
    exact hmem x h2

open Erdos634.Inflation in

theorem chain_edge_readings {N : ℕ} (D : Dissection N) (i : Fin N) (west east : Plane)
    (α β γ : ℝ) (hαβ : α ≠ β) (hαγ : α ≠ γ) (hbg : β ≠ γ)
    (hmul : ({(D.tile i).localAngle west, (D.tile i).localAngle east, α} : Multiset ℝ)
      = {α, β, γ})
    (hne : (D.tile i).localAngle west ≠ (D.tile i).localAngle east) :
    (Erdos634.OrientBridge.tileOrient D β i west = Orient.BG →
        (D.tile i).localAngle east = γ) ∧
      (Erdos634.OrientBridge.tileOrient D β i west = Orient.GB →
        (D.tile i).localAngle west = γ) := by
  obtain ⟨hwa, hea⟩ := avoid_alpha_of_multiset _ _ α β γ hmul hαβ hαγ
  obtain ⟨hw, he⟩ := Erdos634.OrientBridge.endpoints_avoid_alpha _ _ α β γ hmul hwa hea
  exact ⟨fun h => Erdos634.OrientBridge.orient_BG_east_gamma D i west east β γ hbg hw he hne h,
    fun h => Erdos634.OrientBridge.orient_GB_west_gamma D i west β γ hw h⟩

open Erdos634.Inflation in

theorem base_word_isChain {N : ℕ} (D : Dissection N) (n : ℕ) (E : ℕ → Fin N × Fin 3)
    (dir : Plane →ₗ[ℝ] ℝ) (α β γ : ℝ) (hα : 0 < α) (hγ : γ = 2 * α + β)
    (hπ : 3 * α + 2 * β = Real.pi)
    (junction : ℕ → Plane)
    (hfront : ∀ j, j + 1 < n → junction j ∈ frontier D.target.carrier)
    (hvert : ∀ j, j + 1 < n → junction j ∉ Set.range D.target.pts)
    (hne : ∀ j, j + 1 < n → (E j).1 ≠ (E (j + 1)).1)
    (hread : ∀ j, j + 1 < n →
      (Erdos634.OrientBridge.tileOrient D β (E j).1 (edgeWest D dir (E j)) = Orient.BG →
        (D.tile (E j).1).localAngle (junction j) = γ) ∧
      (Erdos634.OrientBridge.tileOrient D β (E (j+1)).1 (edgeWest D dir (E (j+1))) = Orient.GB →
        (D.tile (E (j+1)).1).localAngle (junction j) = γ)) :
    (Erdos634.OrientWord.word n
        (fun j => Erdos634.OrientBridge.tileOrient D β (E j).1 (edgeWest D dir (E j)))).IsChain
      (fun l r => admissiblePair l r = true) :=
  Erdos634.OrientWord.word_isChain D n
    (fun j => Erdos634.OrientBridge.tileOrient D β (E j).1 (edgeWest D dir (E j)))
    (fun j => (E j).1) junction α β γ hα hγ hπ hfront hvert hne
    (fun j hj => (hread j hj).1) (fun j hj => (hread j hj).2)

end Erdos634.BridgeC
end PackMod_23_06

section PackMod_23_07
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem golden_sin : 4 * Real.sin (Real.pi / 10) ^ 2 + 2 * Real.sin (Real.pi / 10) - 1 = 0 := by
  have hw : Real.sin (Real.pi / 10) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [← Real.cos_pi_div_two_sub, show Real.pi / 2 - Real.pi / 10 = 2 * (Real.pi / 5) by ring,
      Real.cos_two_mul]
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [hw, Real.cos_pi_div_five]
  linear_combination ((√(5 : ℝ)) ^ 2 + 4 * √(5 : ℝ) - 1) / 16 * h5

theorem golden_alpha {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi)
    (hq : 4 * Real.sin (α / 2) ^ 2 + 2 * Real.sin (α / 2) - 1 = 0) : α = Real.pi / 5 := by
  have hπ := Real.pi_pos
  have hu : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw : 0 < Real.sin (Real.pi / 10) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hg := golden_sin
  have e : (Real.sin (α / 2) - Real.sin (Real.pi / 10))
      * (4 * (Real.sin (α / 2) + Real.sin (Real.pi / 10)) + 2) = 0 := by
    linear_combination hq - hg
  have heq : Real.sin (α / 2) = Real.sin (Real.pi / 10) :=
    sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by linarith))
  have h2 : α / 2 = Real.pi / 10 :=
    Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ heq
  linarith

theorem golden_alpha_witness :
    4 * Real.sin (Real.pi / 5 / 2) ^ 2 + 2 * Real.sin (Real.pi / 5 / 2) - 1 = 0 := by
  rw [show Real.pi / 5 / 2 = Real.pi / 10 by ring]; exact golden_sin

theorem Row12.case_a_full (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β) :
    ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) = D.target.oppLen 2 + 2 * D.target.oppLen 0 ∧
      (M ^ 2 ≤ N → ∃ r : ℚ, a = (r : ℝ) * c) := by
  obtain ⟨s, M, hs0, hs1, hc, ha, hb, -, -, hM0, hMid, hleg, hY, hq⟩ :=
    Row12.setup D hα hrel h hP0 hP1
  refine ⟨M, hM0, hMid, fun hle => ?_⟩
  by_contra hrat
  have hirr : ¬ ∃ r : ℚ, s = r := fun ⟨r, hr⟩ => hrat ⟨r, by rw [ha, hr]⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · 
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
  · 
    have hNM : (N : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast heq.symm
    have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
    have hgold : s ^ 2 + s - 1 = 0 := by
      have e : 2 * (M : ℝ) ^ 2 * (s ^ 2 + s - 1) = 0 := by
        rw [hNM] at hq; linear_combination hq
      exact (mul_eq_zero.mp e).resolve_left (mul_pos two_pos (pow_pos hM0' 2)).ne'
    
    obtain ⟨σ, h0, o0, h1', -, h2, o2⟩ := h
    obtain ⟨tγ, tα, -, -⟩ := threeAlpha_sin_table hrel
    have ls1 := D.model.lawSin (σ 0) (σ 2)
    rw [h0, o2, h2, o0, tα, tγ] at ls1
    have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
    have hβpos : 0 < β := h1' ▸ D.model.angleAt_pos' (σ 1)
    have hπ := Real.pi_pos
    have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have ha2 : a = 2 * Real.sin (α / 2) * c :=
      mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
    have hs2 : s = 2 * Real.sin (α / 2) := by
      have : c * (s - 2 * Real.sin (α / 2)) = 0 := by rw [ha] at ha2; linear_combination ha2
      linarith [(mul_eq_zero.mp this).resolve_left hc.ne']
    rw [hs2] at hgold
    have hπ5 := golden_alpha hαpos (by linarith) (by linear_combination hgold)
    exact hα ⟨1 / 5, by rw [hπ5]; push_cast; ring⟩

end Erdos634.Geometry
end PackMod_23_07

section PackMod_23_08
open scoped Classical
open Finset

namespace Erdos634.Geometry

namespace Row5TwoPiThreeFull

variable {N : ℕ}

theorem edge_len (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoPiThreeData α a b c) (e : Fin N × Fin 3) :
    D.toDissection.eLen e = a ∨ D.toDissection.eLen e = b ∨ D.toDissection.eLen e = c := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent e.1).exists_perm
  obtain ⟨τ, -, o0, -, o1, -, o2⟩ := h
  have hlen : D.toDissection.eLen e = (D.tile e.1).oppLen (e.2 + 2) := by
    unfold Dissection.eLen Tri.oppLen
    have k1 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    have k2 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    rw [k1, k2]
  obtain ⟨m, hm⟩ := τ.surjective (σ (e.2 + 2))
  rw [hlen, (hσ _).2, ← hm]
  have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases hm3 with rfl | rfl | rfl
  · exact Or.inl o0
  · exact Or.inr (Or.inl o1)
  · exact Or.inr (Or.inr o2)

theorem side_decomposition (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoPiThreeData α a b c) :
    ∃ p q r : ℕ, dist (D.target.pts 0) (D.target.pts 1)
      = (p : ℝ) * a + (q : ℝ) * b + (r : ℝ) * c := by
  set s := D.toDissection.sideEdges 0
  set len := D.toDissection.eLen
  have hsum := D.toDissection.side_len_sum 0
  rw [show (0 : Fin 3) + 1 = 1 from rfl] at hsum
  set s' := s.filter fun e => ¬ len e = a
  refine ⟨(s.filter fun e => len e = a).card, (s'.filter fun e => len e = b).card,
    (s'.filter fun e => ¬ len e = b).card, ?_⟩
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun e => len e = a),
    ← Finset.sum_filter_add_sum_filter_not s' (fun e => len e = b)]
  have hA : ∑ e ∈ s.filter (fun e => len e = a), len e
      = ((s.filter fun e => len e = a).card : ℝ) * a := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
      Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ e ∈ s'.filter (fun e => len e = b), len e
      = ((s'.filter fun e => len e = b).card : ℝ) * b := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
      Finset.sum_const, nsmul_eq_mul]
  have hC : ∑ e ∈ s'.filter (fun e => ¬ len e = b), len e
      = ((s'.filter fun e => ¬ len e = b).card : ℝ) * c := by
    rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
    have hm := Finset.mem_filter.mp he
    have hm' := Finset.mem_filter.mp hm.1
    rcases edge_len D h e with h1 | h1 | h1
    · exact absurd h1 hm'.2
    · exact absurd h1 hm.2
    · exact h1
  rw [hA, hB, hC]; ring

theorem Row5.theoremE_twoPiThree_full (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoPiThreeData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) : ¬ (N.Prime ∧ 3 < N) := by
  rintro ⟨hNp, hN3⟩
  obtain ⟨hc2, hD, hab2⟩ := Row5.twoPiThree_closedForms D hα h hP hNp
  obtain ⟨p, q, r, hpqr⟩ := side_decomposition D h
  obtain ⟨-, e2, -⟩ := Row5.equilateral_boundary D hα 0
    (fun k => D.model.data_angles_mem hα h 0 k) hP
  have hd : dist (D.target.pts 0) (D.target.pts 1) = D.target.oppLen 0 := by
    rw [← e2]; unfold Tri.oppLen; rfl
  rw [hd] at hpqr
  obtain ⟨t1, t2, t3⟩ := h.tri_ineq
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have := Row5.twoPiThree_forces_le_three hNp hc2 hD hab2 (D.target.oppLen_pos 0) ha hb
    (p : ℤ) (q : ℤ) (r : ℤ) (by positivity) (by positivity) (by rw [hpqr]; push_cast; ring)
  omega

theorem Row5.theoremE_full (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : D.model.SixtyData α a b c ∨ D.model.TwoPiThreeData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) : ¬ (N.Prime ∧ 3 < N) := by
  rcases h with h | h
  · exact Row5Hr0.Row5.theoremE_sixty_full D hα h hP
  · exact Row5.theoremE_twoPiThree_full D hα h hP

end Row5TwoPiThreeFull

end Erdos634.Geometry
end PackMod_23_08

section PackMod_23_09
open Erdos634.Geometry Erdos634.CertCoord Erdos634.DissectionMap Erdos634.AreaDet
open Erdos634.Realizable

theorem edgeMap_mapTri (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) :
    edgeMap (mapTri e T) = (e.linear : Plane →ₗ[ℝ] Plane).comp (edgeMap T) := by
  apply pb.ext
  intro i
  rw [LinearMap.comp_apply, edgeMap_basis, edgeMap_basis]
  show e (T.pts i.succ) - e (T.pts 0) = e.linear (T.pts i.succ - T.pts 0)
  rw [← vsub_eq_sub, ← vsub_eq_sub]
  exact (AffineMap.linearMap_vsub e.toAffineMap _ _).symm

theorem detTri_mapTri (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) :
    detTri (mapTri e T) = LinearMap.det (e.linear : Plane →ₗ[ℝ] Plane) * detTri T := by
  rw [detTri, edgeMap_mapTri, LinearMap.det_comp, detTri]

theorem homothetyEquiv_linear (p : Plane) (r : ℝ) (hr : r ≠ 0) :
    ((homothetyEquiv p r hr).linear : Plane →ₗ[ℝ] Plane) = r • LinearMap.id := by
  have h1 : (homothetyEquiv p r hr : Plane →ᵃ[ℝ] Plane) = AffineMap.homothety p r := by
    apply AffineMap.ext
    intro x
    exact congrFun (AffineEquiv.coe_homothetyUnitsMulHom_apply p (Units.mk0 r hr)) x
  have h2 := congrArg AffineMap.linear h1
  rw [AffineMap.homothety_linear] at h2
  exact h2

theorem homothety_linear_det (p : Plane) (r : ℝ) (hr : r ≠ 0) :
    LinearMap.det ((homothetyEquiv p r hr).linear : Plane →ₗ[ℝ] Plane) = r ^ 2 := by
  rw [homothetyEquiv_linear, LinearMap.det_smul]
  simp

theorem detTri_homothetyEquiv (p : Plane) (r : ℝ) (hr : r ≠ 0) (T : Tri) :
    detTri (mapTri (homothetyEquiv p r hr) T) = r ^ 2 * detTri T := by
  rw [detTri_mapTri, homothety_linear_det]

theorem transEquiv_linear (v : Plane) :
    ((Erdos634.TranslateDissection.transEquiv v).toAffineEquiv.linear : Plane →ₗ[ℝ] Plane) =
      LinearMap.id := by
  unfold Erdos634.TranslateDissection.transEquiv
  rfl

theorem detTri_transEquiv (v : Plane) (T : Tri) :
    detTri (mapTri (Erdos634.TranslateDissection.transEquiv v).toAffineEquiv T) = detTri T := by
  rw [detTri_mapTri, transEquiv_linear, LinearMap.det_id, one_mul]

open Erdos634.TranslateDissection Erdos634.Z15Real in

theorem apex_area_sum (v : Plane) :
    ∑ i : Fin Tiling44.tiles.length,
        |detTri (mapTri (transEquiv v).toAffineEquiv (Erdos634.Tiling44Bridge.pieceAt i))|
      = |detTri Erdos634.Tiling44Bridge.targetTri| := by
  rw [← Erdos634.Tiling44Bridge.abs_detTri_sum_eq_target]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [detTri_transEquiv]

open Erdos634.TranslateDissection Erdos634.Z15Real in

theorem column_area_sum (w : Plane) :
    ∑ i : Fin PgramTiling22.tiles.length,
        |detTri (mapTri (transEquiv w).toAffineEquiv
          (mapTri (homothetyEquiv (mkPt 0 0) 2 (by norm_num))
            (Erdos634.PgramTiling22Bridge.pieceAt i)))|
      = 4 * |toR PgramTiling22.area2target| := by
  rw [← Erdos634.PgramTiling22Bridge.abs_detTri_sum_eq_target, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [detTri_transEquiv, detTri_homothetyEquiv, abs_mul]
  norm_num
end PackMod_23_09

