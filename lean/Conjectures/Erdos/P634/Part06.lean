import Mathlib
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part01
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part04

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

section PackMod_06_01
open scoped Classical

namespace Erdos634.Geometry

theorem Row9.coprime_c_a2b (a b c : ℤ) (hcne : c ≠ 0) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hac : IsCoprime a c) : IsCoprime c (a + 2 * b) := by
  rw [Int.isCoprime_iff_gcd_eq_one] at hac ⊢
  set g : ℕ := Int.gcd c (a + 2 * b) with hg
  set d : ℤ := (g : ℤ) with hd
  have hdc : d ∣ c := Int.gcd_dvd_left c (a + 2 * b)
  have hdab : d ∣ (a + 2 * b) := Int.gcd_dvd_right c (a + 2 * b)
  have hcop_ad : IsCoprime a d := (Int.isCoprime_iff_gcd_eq_one.mpr hac).of_isCoprime_of_dvd_right hdc
  have hcop_a2d2 : IsCoprime (a ^ 2) (d ^ 2) := hcop_ad.pow
  have hd2 : d ^ 2 ∣ 3 * a ^ 2 := by
    have h1 : d ^ 2 ∣ 4 * c ^ 2 := (pow_dvd_pow_of_dvd hdc 2).mul_left 4
    have h2 : d ^ 2 ∣ (a + 2 * b) ^ 2 := pow_dvd_pow_of_dvd hdab 2
    have h3 : 3 * a ^ 2 = 4 * c ^ 2 - (a + 2 * b) ^ 2 := by nlinarith [hc]
    rw [h3]; exact dvd_sub h1 h2
  have hd2' : d ^ 2 ∣ 3 := hcop_a2d2.symm.dvd_of_dvd_mul_right hd2
  have hgnat : g ^ 2 ∣ 3 := by
    have : d ^ 2 = ((g ^ 2 : ℕ) : ℤ) := by rw [hd]; push_cast; ring
    rw [this] at hd2'
    exact_mod_cast hd2'
  have hgpos : 0 < g := by
    rw [hg]
    rw [Int.gcd_pos_iff]
    exact Or.inl hcne
  have hgle : g ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h4 : 4 ≤ g ^ 2 := by nlinarith
    have h3 : g ^ 2 ≤ 3 := Nat.le_of_dvd (by norm_num) hgnat
    omega
  have hg1 : g = 1 := by omega
  rw [hg1] at hg
  exact hg.symm

theorem Row9.coprime_c_2ab (a b c : ℤ) (hcne : c ≠ 0) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hbc : IsCoprime b c) : IsCoprime c (2 * a + b) := by
  have hc' : c ^ 2 = b ^ 2 + b * a + a ^ 2 := by linarith [hc]
  have h := Row9.coprime_c_a2b b a c hcne hc' hbc
  rwa [show b + 2 * a = 2 * a + b from by ring] at h

theorem Row9.scale_int (μ : ℝ) (c ab2 m n : ℤ) (h1 : μ * (c : ℝ) = m) (h2 : μ * (ab2 : ℝ) = n)
    (hcop : IsCoprime c ab2) : ∃ k : ℤ, μ = k := by
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u * m + v * n, ?_⟩
  have : μ * ((u * c + v * ab2 : ℤ) : ℝ) = (u : ℝ) * m + (v : ℝ) * n := by
    push_cast
    rw [mul_add]
    rw [show μ * ((u:ℝ) * c) = (u:ℝ) * (μ * c) from by ring,
      show μ * ((v:ℝ) * ab2) = (v:ℝ) * (μ * ab2) from by ring, h1, h2]
  rw [huv] at this
  push_cast at this
  rw [mul_one] at this
  exact_mod_cast this

theorem Row9.iso_closed_forms (a b c : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c - a - b) * (c + a - b) = b * (a + 2 * b - 2 * c) ∧
      (c + a + b) * (c + b - a) = b * (a + 2 * b + 2 * c) := by
  constructor <;> nlinarith [hc]

theorem Row9.k_sq_eq_b (a b k : ℤ) (N : ℕ) (hN : N.Prime) (ha2b : 3 ≤ a + 2 * b)
    (hcop : IsCoprime b (a + 2 * b)) (harea : (b : ℤ) * (N : ℤ) = k ^ 2 * (a + 2 * b)) :
    k ^ 2 = b ∧ (N : ℤ) = a + 2 * b := by
  have hdvd : (a + 2 * b) ∣ b * N := ⟨k ^ 2, by rw [harea]; ring⟩
  have hdvd2 : (a + 2 * b) ∣ (N : ℤ) := hcop.symm.dvd_of_dvd_mul_left hdvd
  
  set e : ℕ := (a + 2 * b).toNat with he
  have he' : (e : ℤ) = a + 2 * b := Int.toNat_of_nonneg (by linarith)
  have hdvdN : e ∣ N := by
    have : (e : ℤ) ∣ (N : ℤ) := by rw [he']; exact hdvd2
    exact_mod_cast this
  have he3 : 3 ≤ e := by
    have : (3 : ℤ) ≤ (e : ℤ) := by rw [he']; exact ha2b
    exact_mod_cast this
  rcases (hN.eq_one_or_self_of_dvd e hdvdN) with h | h
  · omega
  · have hNe : (N : ℤ) = a + 2 * b := by rw [← he', h]
    refine ⟨?_, hNe⟩
    have hNpos : (N : ℤ) ≠ 0 := by
      have : 0 < N := hN.pos
      omega
    have hcancel : b * (N : ℤ) = k ^ 2 * (N : ℤ) := by rw [harea, hNe]
    exact (mul_right_cancel₀ hNpos hcancel).symm

theorem Row9.iso_arith_core (a b c k M : ℤ) (N : ℕ) (ha : 0 < a) (hb : 0 < b) (hc0 : 0 < c)
    (hk : 0 < k) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hac : IsCoprime a c) (hN : N.Prime)
    (ha2b : 3 ≤ a + 2 * b) (hcopN : IsCoprime b (a + 2 * b)) (habN : b * (N : ℤ) = k ^ 2 * (a + 2 * b))
    (hM : k * M = c - a - b) : False := by
  obtain ⟨hkb, -⟩ := Row9.k_sq_eq_b a b k N hN ha2b hcopN habN
  have hcop_ak : IsCoprime a k := by
    have hcop_ab : IsCoprime a b := by
      
      
      rw [Int.isCoprime_iff_gcd_eq_one] at hac ⊢
      set d : ℤ := (Int.gcd a b : ℤ) with hd
      have hda : d ∣ a := Int.gcd_dvd_left a b
      have hdb : d ∣ b := Int.gcd_dvd_right a b
      have hdc2 : d ∣ c ^ 2 := by
        have heq : c ^ 2 = a * a + a * b + b * b := by rw [hc]; ring
        rw [heq]
        exact dvd_add (dvd_add (hda.mul_right a) (hda.mul_right b)) (hdb.mul_right b)
      have hcop_dc : IsCoprime d c :=
        (Int.isCoprime_iff_gcd_eq_one.mpr hac).of_isCoprime_of_dvd_left hda
      have hunit : IsUnit d := (hcop_dc.pow_right (n := 2)).isUnit_of_dvd hdc2
      have hdpos : 0 ≤ d := by rw [hd]; positivity
      rcases Int.isUnit_iff.mp hunit with h | h
      · rw [hd] at h; exact_mod_cast h
      · rw [hd] at h; omega
    have hcop_a_k2 : IsCoprime a (k ^ 2) := by rw [hkb]; exact hcop_ab
    exact hcop_a_k2.of_isCoprime_of_dvd_right (dvd_pow_self k two_ne_zero)
  have hkM : k ∣ (c - a - b) := ⟨M, hM.symm⟩
  exact NonIntegrality.k_not_dvd a k c ha hk hc0 hcop_ak (by
    rw [hkb]; linarith [hc]) (by
    have : a + k ^ 2 - c = -(c - a - b) - (b - k ^ 2) := by ring
    rw [this, hkb, sub_self, sub_zero]
    exact hkM.neg_right)

end Erdos634.Geometry
end PackMod_06_01

section PackMod_06_02
open scoped BigOperators
open Complex DirichletCharacter HurwitzZeta

namespace Erdos634.LemmaSB1

variable {N : ℕ} [NeZero N]

theorem gaussSum_ne_zero {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h
  have h0 : ZMod.dft (χ : ZMod N → ℂ) = 0 := funext fun k => by
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, h, mul_zero]; rfl
  have := congr_fun (ZMod.dft_dft (χ : ZMod N → ℂ)) (-1)
  rw [h0, map_zero, neg_neg, MulChar.map_one] at this
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [Pi.zero_apply, smul_eq_mul, mul_one] at this
  exact hN this.symm

theorem level_ne_one_of_odd {χ : DirichletCharacter ℂ N} (ho : χ.Odd) : N ≠ 1 := by
  rintro rfl
  have h1 : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
  have : χ (-1) = -1 := ho
  rw [h1, MulChar.map_one] at this
  norm_num at this

theorem ne_one_of_odd {χ : DirichletCharacter ℂ N} (ho : χ.Odd) : χ ≠ 1 := by
  rintro rfl
  have : (1 : DirichletCharacter ℂ N) (-1) = -1 := ho
  rw [MulChar.one_apply (isUnit_one.neg)] at this
  norm_num at this

theorem inv_odd {χ : DirichletCharacter ℂ N} (ho : χ.Odd) : χ⁻¹.Odd := by
  show χ⁻¹ (-1) = -1
  rw [MulChar.inv_apply_eq_inv', ho]; norm_num

theorem LFunction_zero_ne_zero {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) (ho : χ.Odd) :
    LFunction χ 0 ≠ 0 := by
  have hN := level_ne_one_of_odd ho
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hN), ho.gammaFactor_def, zero_add,
    Gammaℝ_one, div_one]
  have hfe := hp.completedLFunction_one_sub 1
  rw [sub_self] at hfe
  rw [hfe]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hcp : ∀ w : ℂ, (N : ℂ) ^ w ≠ 0 := fun w => by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  refine mul_ne_zero (mul_ne_zero (hcp _) ?_) ?_
  · unfold rootNumber
    exact div_ne_zero (div_ne_zero (gaussSum_ne_zero hp) (pow_ne_zero _ I_ne_zero)) (hcp _)
  · intro h0
    have hL := LFunction_eq_completed_div_gammaFactor χ⁻¹ 1 (Or.inl one_ne_zero)
    rw [(inv_odd ho).gammaFactor_def, h0, zero_div] at hL
    exact LFunction_apply_one_ne_zero (inv_ne_one.mpr (ne_one_of_odd ho)) hL

theorem LFunction_zero_eq {χ : DirichletCharacter ℂ N} (ho : χ.Odd) :
    LFunction χ 0 = ∑ j : ZMod N, χ j * hurwitzZetaOdd (ZMod.toAddCircle j) 0 := by
  have := ZMod.LFunction_def_odd ho.to_fun 0
  rw [neg_zero, cpow_zero, one_mul] at this
  exact this

def HurwitzOddZero : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → hurwitzZetaOdd (x : UnitAddCircle) 0 = 1 / 2 - (x : ℂ)

theorem saw_val {j : ZMod N} (hj : j ≠ 0) :
    ((Erdos634.LemmaS.saw ((j.val : ℚ) / N) : ℚ) : ℂ) = (j.val : ℂ) / N - 1 / 2 := by
  have hv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj
  have hlt : j.val < N := ZMod.val_lt j
  have hNq : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hf : Int.fract ((j.val : ℚ) / N) = (j.val : ℚ) / N := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one hNq).mpr (by exact_mod_cast hlt)⟩
  have hne : (j.val : ℚ) / N ≠ 0 := div_ne_zero (by exact_mod_cast hv) hNq.ne'
  unfold Erdos634.LemmaS.saw
  rw [hf, if_neg hne]
  push_cast; ring

theorem B1_of_hurwitzOddZero (H : HurwitzOddZero) {χ : DirichletCharacter ℂ N}
    (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∑ j : ZMod N, χ j * ((Erdos634.LemmaS.saw ((j.val : ℚ) / N) : ℚ) : ℂ) ≠ 0 := by
  have hN := level_ne_one_of_odd ho
  have key : ∀ j : ZMod N, χ j * hurwitzZetaOdd (ZMod.toAddCircle j) 0 =
      -(χ j * ((Erdos634.LemmaS.saw ((j.val : ℚ) / N) : ℚ) : ℂ)) := by
    intro j
    by_cases hj : j = 0
    · subst hj; rw [χ.map_zero' hN]; simp
    · have hv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj
      have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      rw [ZMod.toAddCircle_apply, H _ (by positivity)
        ((div_lt_one hNr).mpr (by exact_mod_cast ZMod.val_lt j)), saw_val hj]
      push_cast; ring
  intro hsum
  apply LFunction_zero_ne_zero hp ho
  rw [LFunction_zero_eq ho, Finset.sum_congr rfl (fun j _ => key j), Finset.sum_neg_distrib, hsum,
    neg_zero]

theorem isPrimitive_of_prime {p : ℕ} [NeZero p] (hp : p.Prime) {χ : DirichletCharacter ℂ p}
    (h : χ ≠ 1) : χ.IsPrimitive := by
  rw [isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd _ (conductor_dvd_level χ) with h1 | h1
  · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) h
  · exact h1

theorem exists_odd_primitive_mod3 : ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ.Odd := by
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne
  have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; norm_num
  have hodd : χ (-1) = -1 := by
    have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by ring_nf; rw [sq, hsq]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hχ
    · exact eq_neg_of_add_eq_zero_left h
  exact ⟨χ, isPrimitive_of_prime Nat.prime_three (ne_one_of_odd hodd), hodd⟩

theorem witness_L0_mod3 : ∃ χ : DirichletCharacter ℂ 3, LFunction χ 0 ≠ 0 := by
  obtain ⟨χ, hp, ho⟩ := exists_odd_primitive_mod3
  exact ⟨χ, LFunction_zero_ne_zero hp ho⟩

end Erdos634.LemmaSB1
end PackMod_06_02

section PackMod_06_03
namespace Erdos634.FCStep1

open Erdos634.FourCompCongruence

theorem gcd_A_B {e f : ℤ} (hc : IsCoprime e f) :
    IsCoprime (2 * f ^ 2 - e ^ 2) (3 * f ^ 2 - e ^ 2) := by
  obtain ⟨a, b, hab⟩ := hc.pow (m := 2) (n := 2)
  exact ⟨-3 * a - b, 2 * a + b, by linear_combination hab⟩

theorem gcd_A_B_int_gcd {e f : ℤ} (hc : Int.gcd e f = 1) :
    Int.gcd (2 * f ^ 2 - e ^ 2) (3 * f ^ 2 - e ^ 2) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp (gcd_A_B (Int.isCoprime_iff_gcd_eq_one.mpr hc))

theorem gcd_A_B_nat {e f : ℕ} (hc : Nat.Coprime e f) :
    Int.gcd (2 * (f : ℤ) ^ 2 - (e : ℤ) ^ 2) (3 * (f : ℤ) ^ 2 - (e : ℤ) ^ 2) = 1 :=
  gcd_A_B_int_gcd (by simpa [Int.gcd_natCast_natCast] using hc)

theorem A_pos {e f : ℤ} (he : 0 < e) (hef : e < f) : 0 < 2 * f ^ 2 - e ^ 2 := by nlinarith

theorem B_pos {e f : ℤ} (he : 0 < e) (hef : e < f) : 0 < 3 * f ^ 2 - e ^ 2 := by nlinarith

theorem coprime_sq_split {x y c : ℤ} (h : IsCoprime x y) (hx : 0 < x) (hy : 0 < y)
    (heq : x * y = c ^ 2) : ∃ u v : ℤ, x = u ^ 2 ∧ y = v ^ 2 := by
  obtain ⟨u, hu⟩ := Int.sq_of_isCoprime h heq
  obtain ⟨v, hv⟩ := Int.sq_of_isCoprime h.symm (by rw [mul_comm]; exact heq)
  refine ⟨u, v, ?_, ?_⟩
  · rcases hu with hu | hu
    · exact hu
    · exfalso; linarith [sq_nonneg u]
  · rcases hv with hv | hv
    · exact hv
    · exfalso; linarith [sq_nonneg v]

theorem split_of_prime {e f w : ℤ} {N : ℕ} (hc : IsCoprime e f) (he : 0 < e) (hef : e < f)
    (hN : Nat.Prime N)
    (heq : (2 * f ^ 2 - e ^ 2) * (3 * f ^ 2 - e ^ 2) = (N : ℤ) * w ^ 2) :
    (∃ u v : ℤ, 2 * f ^ 2 - e ^ 2 = (N : ℤ) * u ^ 2 ∧ 3 * f ^ 2 - e ^ 2 = v ^ 2) ∨
    (∃ u v : ℤ, 2 * f ^ 2 - e ^ 2 = u ^ 2 ∧ 3 * f ^ 2 - e ^ 2 = (N : ℤ) * v ^ 2) := by
  set A : ℤ := 2 * f ^ 2 - e ^ 2 with hAdef
  set B : ℤ := 3 * f ^ 2 - e ^ 2 with hBdef
  have hA : 0 < A := A_pos he hef
  have hB : 0 < B := B_pos he hef
  have hcop : IsCoprime A B := gcd_A_B hc
  have hNprime : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN.pos
  have hNne : (N : ℤ) ≠ 0 := ne_of_gt hNpos
  have hdvd : (N : ℤ) ∣ A * B := ⟨w ^ 2, heq⟩
  rcases hNprime.dvd_mul.mp hdvd with hdA | hdB
  · 
    obtain ⟨A', hA'⟩ := hdA
    have hA'pos : 0 < A' := by nlinarith
    have hprod : A' * B = w ^ 2 := by
      have : (N : ℤ) * (A' * B) = (N : ℤ) * w ^ 2 := by rw [← heq, hA']; ring
      exact mul_left_cancel₀ hNne this
    have hcop' : IsCoprime A' B :=
      IsCoprime.of_isCoprime_of_dvd_left hcop ⟨(N : ℤ), by rw [hA']; ring⟩
    obtain ⟨u, v, hu, hv⟩ := coprime_sq_split hcop' hA'pos hB hprod
    exact Or.inl ⟨u, v, by rw [hA', hu], hv⟩
  · 
    obtain ⟨B', hB'⟩ := hdB
    have hB'pos : 0 < B' := by nlinarith
    have hprod : A * B' = w ^ 2 := by
      have : (N : ℤ) * (A * B') = (N : ℤ) * w ^ 2 := by rw [← heq, hB']; ring
      exact mul_left_cancel₀ hNne this
    have hcop' : IsCoprime A B' :=
      IsCoprime.of_isCoprime_of_dvd_right hcop ⟨(N : ℤ), by rw [hB']; ring⟩
    obtain ⟨u, v, hu, hv⟩ := coprime_sq_split hcop' hA hB'pos hprod
    exact Or.inr ⟨u, v, hu, by rw [hB', hv]⟩

theorem fourcomp_AB_prime_eq_two {e f w : ℤ} {N : ℕ} (hc : IsCoprime e f) (he : 0 < e)
    (hef : e < f) (hN : Nat.Prime N)
    (heq : (2 * f ^ 2 - e ^ 2) * (3 * f ^ 2 - e ^ 2) = (N : ℤ) * w ^ 2) : N = 2 :=
  fourcomp_no_odd_prime hc hN (split_of_prime hc he hef hN heq)

theorem AB_never_square {e f c : ℤ} (hc : IsCoprime e f) (he : 0 < e) (hef : e < f) :
    (2 * f ^ 2 - e ^ 2) * (3 * f ^ 2 - e ^ 2) ≠ c ^ 2 := by
  intro heq
  obtain ⟨u, v, _, hv⟩ :=
    coprime_sq_split (gcd_A_B hc) (A_pos he hef) (B_pos he hef) heq
  exact B_never_square hc hv

example : IsCoprime (7 : ℤ) 11 := by
  have h := gcd_A_B (e := 1) (f := 2) isCoprime_one_left
  have e1 : 2 * (2 : ℤ) ^ 2 - 1 ^ 2 = 7 := by norm_num
  have e2 : 3 * (2 : ℤ) ^ 2 - 1 ^ 2 = 11 := by norm_num
  rwa [e1, e2] at h

example : Int.gcd (7 : ℤ) 11 = 1 := by
  have h := gcd_A_B_int_gcd (e := 1) (f := 2) (by norm_num)
  have e1 : 2 * (2 : ℤ) ^ 2 - 1 ^ 2 = 7 := by norm_num
  have e2 : 3 * (2 : ℤ) ^ 2 - 1 ^ 2 = 11 := by norm_num
  rwa [e1, e2] at h

example : IsCoprime (41 : ℤ) 66 := by
  have hco : IsCoprime (3 : ℤ) 5 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have h := gcd_A_B hco
  have e1 : 2 * (5 : ℤ) ^ 2 - 3 ^ 2 = 41 := by norm_num
  have e2 : 3 * (5 : ℤ) ^ 2 - 3 ^ 2 = 66 := by norm_num
  rw [e1, e2] at h
  exact h

example : (2 * (2993 : ℤ) ^ 2 - 647 ^ 2) * (3 * (2993 : ℤ) ^ 2 - 647 ^ 2)
    = (2 : ℤ) * (4183 * 3637) ^ 2 := by norm_num

example : (2 : ℕ) = 2 :=
  fourcomp_AB_prime_eq_two (e := 647) (f := 2993) (w := 4183 * 3637) (N := 2)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) (by norm_num) (by norm_num)
    Nat.prime_two (by norm_num)

end Erdos634.FCStep1
end PackMod_06_03

section PackMod_06_04
open scoped Classical

namespace Erdos634.Row15Cases

open Erdos634.Row15 (g)

theorem row15_deg4_impossible (M : ℤ) (q : ℝ) (hM : 1 ≤ M) (hq : 0 < q)
    (na : ℤ) (hna_nonneg : 0 ≤ na) (hna : (na : ℝ) = -(M : ℝ) * (q + 1) / 2) : False := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlt : (na : ℝ) < 0 := by nlinarith
  have hge : (0 : ℝ) ≤ (na : ℝ) := by exact_mod_cast hna_nonneg
  linarith

theorem row15_q1_no_root (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * s ^ 3 + 2 * s ^ 2 - 4 * s - 2 ≠ 0 := by
  intro h
  nlinarith [sq_nonneg s, sq_nonneg (s - 1), sq_nonneg (1 - s), mul_pos hs0 hs0,
    mul_pos hs0 (sub_pos.mpr hs1), mul_nonneg hs0.le (sub_pos.mpr hs1).le,
    mul_nonneg (mul_pos hs0 hs0).le (sub_pos.mpr hs1).le]

noncomputable def h (x : ℝ) : ℝ := (1 - x) * (2 + x)
noncomputable def X (x : ℝ) : ℝ := (2 - x ^ 2) / h x
noncomputable def Y (x : ℝ) : ℝ := 1 / h x
noncomputable def rho (x : ℝ) : ℝ := (3 - x ^ 2) / (2 - x ^ 2)

theorem rho_s_gt_three_half (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : rho s > 3 / 2 := by
  have h2s : (0 : ℝ) < 2 - s ^ 2 := by nlinarith
  have hs2 : (0 : ℝ) < s ^ 2 := pow_pos hs0 2
  have hden : (0 : ℝ) < 2 * (2 - s ^ 2) := by nlinarith
  have hkey : rho s - 3 / 2 = s ^ 2 / (2 * (2 - s ^ 2)) := by unfold rho; field_simp; ring
  have hpos : (0 : ℝ) < s ^ 2 / (2 * (2 - s ^ 2)) := div_pos hs2 hden
  have := hkey ▸ hpos
  linarith

theorem rho_v_lt_one (v : ℝ) (hv : v < -2) : rho v < 1 := by
  have h2v : 2 - v ^ 2 < 0 := by nlinarith
  have hne : (2 : ℝ) - v ^ 2 ≠ 0 := ne_of_lt h2v
  have hkey : rho v - 1 = 1 / (2 - v ^ 2) := by unfold rho; field_simp; ring
  have hneg : (1 : ℝ) / (2 - v ^ 2) < 0 := div_neg_of_pos_of_neg one_pos h2v
  have := hkey ▸ hneg
  linarith

theorem X_v_pos_lt_neg2 (v : ℝ) (hv : v < -2) : 0 < X v := by
  have hnum : 2 - v ^ 2 < 0 := by nlinarith
  have hden : h v < 0 := by unfold h; nlinarith
  unfold X
  exact div_pos_of_neg_of_neg hnum hden

theorem X_s_pos (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : 0 < X s := by
  have hnum : (0 : ℝ) < 2 - s ^ 2 := by nlinarith
  have hden : (0 : ℝ) < h s := by unfold h; nlinarith
  unfold X
  exact div_pos hnum hden

theorem row15_Pge0_v_lt_neg2 (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hv : v < -2)
    (hXle : X v ≤ X s) (hEq : X s ^ 2 * rho s = X v ^ 2 * rho v) : False := by
  have hXv0 : 0 < X v := X_v_pos_lt_neg2 v hv
  have hXs0 : 0 < X s := X_s_pos s hs0 hs1
  have hrs : rho s > 3 / 2 := rho_s_gt_three_half s hs0 hs1
  have hrv : rho v < 1 := rho_v_lt_one v hv
  have hsq : X v ^ 2 ≤ X s ^ 2 := by nlinarith
  have hchain1 : X v ^ 2 * rho s ≤ X s ^ 2 * rho s := by nlinarith
  have hchain2 : X v ^ 2 * rho v < X v ^ 2 * rho s := by nlinarith [sq_nonneg (X v), mul_pos hXv0 hXv0]
  nlinarith

theorem g_v_lt_two (v : ℝ) (hv1 : -2 < v) (hv2 : v < -1) : g v < 2 := by
  unfold g
  have h1 : v ^ 2 - 1 > 0 := by nlinarith
  have h2 : v ^ 2 - 4 < 0 := by nlinarith
  have hexpand : (2 - v ^ 2) * (3 - v ^ 2) - 2 = (v ^ 2 - 1) * (v ^ 2 - 4) := by ring
  nlinarith [mul_neg_of_pos_of_neg h1 h2, hexpand]

theorem g_s_gt_two (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : g s > 2 := by
  unfold g
  have h1 : s ^ 2 - 1 < 0 := by nlinarith
  have h2 : s ^ 2 - 4 < 0 := by nlinarith
  have hexpand : (2 - s ^ 2) * (3 - s ^ 2) - 2 = (s ^ 2 - 1) * (s ^ 2 - 4) := by ring
  nlinarith [mul_pos_of_neg_of_neg h1 h2, hexpand]

theorem Y_v_pos_mid (v : ℝ) (hv1 : -2 < v) (hv2 : v < -1) : 0 < Y v := by
  have hden : (0 : ℝ) < h v := by unfold h; nlinarith
  unfold Y
  exact div_pos one_pos hden

theorem Y_s_pos (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : 0 < Y s := by
  have hden : (0 : ℝ) < h s := by unfold h; nlinarith
  unfold Y
  exact div_pos one_pos hden

theorem row15_Pge0_v_in_neg2_neg1 (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hv1 : -2 < v) (hv2 : v < -1) (hYle : Y v ≤ Y s)
    (hEq : g s * Y s ^ 2 = g v * Y v ^ 2) : False := by
  have hYv0 : 0 < Y v := Y_v_pos_mid v hv1 hv2
  have hYs0 : 0 < Y s := Y_s_pos s hs0 hs1
  have hgs : g s > 2 := g_s_gt_two s hs0 hs1
  have hgv : g v < 2 := g_v_lt_two v hv1 hv2
  have hsq : Y v ^ 2 ≤ Y s ^ 2 := by nlinarith
  have hchain1 : g s * Y v ^ 2 ≤ g s * Y s ^ 2 := by nlinarith
  have hchain2 : g v * Y v ^ 2 < g s * Y v ^ 2 := by nlinarith [mul_pos hYv0 hYv0]
  nlinarith

end Erdos634.Row15Cases
end PackMod_06_04

section PackMod_06_05
namespace Erdos634.FanKill

open Real

theorem wedge_is_beta (a b g p : ℝ) (hg : g = 2*a + b) (hp : p = 3*a + 2*b) :
    p - g - a = b := by rw [hg, hp]; ring

theorem no_exact_fan (a b : ℝ) (hsum : 3*a + 2*b = π)
    (hirr : ¬ ∃ r : ℚ, a = (r : ℝ) * π) (k : ℕ) : (k : ℝ) * a ≠ b := by
  intro h
  refine hirr ⟨(1 : ℚ) / (3 + 2 * k), ?_⟩
  have hk : (3 + 2 * (k : ℝ)) * a = π := by linarith
  have hpos : (0 : ℝ) < 3 + 2 * (k : ℝ) := by positivity
  push_cast
  field_simp
  linarith [hk]

theorem fan_remainder (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsum : 3*a + 2*b = π) (hirr : ¬ ∃ r : ℚ, a = (r : ℝ) * π) :
    0 < b - (⌊b / a⌋₊ : ℝ) * a ∧ b - (⌊b / a⌋₊ : ℝ) * a < a := by
  have hdiv : (0 : ℝ) ≤ b / a := le_of_lt (div_pos hb ha)
  have hle : (⌊b / a⌋₊ : ℝ) ≤ b / a := Nat.floor_le hdiv
  have hlt : b / a < (⌊b / a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (⌊b / a⌋₊ : ℝ) * a ≤ b := by
    have := mul_le_mul_of_nonneg_right hle (le_of_lt ha)
    rwa [div_mul_cancel₀ b (ne_of_gt ha)] at this
  have h2 : b < ((⌊b / a⌋₊ : ℝ) + 1) * a := by
    have := mul_lt_mul_of_pos_right hlt ha
    rwa [div_mul_cancel₀ b (ne_of_gt ha)] at this
  have hne : (⌊b / a⌋₊ : ℝ) * a ≠ b := no_exact_fan a b hsum hirr _
  constructor
  · rcases lt_or_eq_of_le h1 with h | h
    · linarith
    · exact absurd h hne
  · nlinarith [h2]

theorem fan_kill (a r θ : ℝ) (hr : r < a) (hθ : a ≤ θ) : ¬ θ ≤ r := by
  intro h; linarith

theorem fan_dies (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsum : 3*a + 2*b = π) (hirr : ¬ ∃ r : ℚ, a = (r : ℝ) * π)
    (θ : ℝ) (hθ : a ≤ θ) :
    ¬ θ ≤ b - (⌊b / a⌋₊ : ℝ) * a :=
  fan_kill a _ θ (fan_remainder a b ha hb hsum hirr).2 hθ

theorem overrun_is_one (f : ℤ) : f ^ 2 - (f ^ 2 - 1) = 1 := by ring

theorem one_is_gap (f x y z : ℕ) (hf : 2 ≤ f)
    (h : x * f + y * (f ^ 2 - 1) + z * f ^ 2 = 1) : False := by
  have hf2 : 4 ≤ f ^ 2 := by nlinarith
  have hb : 3 ≤ f ^ 2 - 1 := by omega
  rcases Nat.eq_zero_or_pos x with hx | hx
  · rcases Nat.eq_zero_or_pos y with hy | hy
    · rcases Nat.eq_zero_or_pos z with hz | hz
      · simp [hx, hy, hz] at h
      · have : f ^ 2 ≤ z * f ^ 2 := Nat.le_mul_of_pos_left _ hz
        omega
    · have : f ^ 2 - 1 ≤ y * (f ^ 2 - 1) := Nat.le_mul_of_pos_left _ hy
      omega
  · have : f ≤ x * f := Nat.le_mul_of_pos_left _ hx
    omega

theorem two_gap_contract (f x y z : ℕ) (hf : 3 ≤ f) :
    (x * f + y * (f * f - 1) + z * (f * f) = f * f - 1 - f → False) ∧
    (x * f + y * (f ^ 2 - 1) + z * f ^ 2 = 1 → False) := by
  constructor
  · intro h
    exact Erdos634.OrderForcing.east_cover_gap hf h
  · intro h
    exact one_is_gap f x y z (by omega) h

end Erdos634.FanKill
end PackMod_06_05

section PackMod_06_06
namespace Erdos634.ChainOrder

open Set

theorem no_gap_in_sorted_cover (n : ℕ) (L R : ℕ → ℝ) (a b c : ℝ) (k : ℕ) (hk1 : k + 1 < n)
    (hnd : ∀ j < n, L j ≤ R j)
    (hcov : Icc a b ⊆ ⋃ j ∈ Finset.range n, Icc (L j) (R j))
    (hsub : ∀ j, j < n → Icc (L j) (R j) ⊆ Icc a b)
    (hsorted : ∀ i j, i ≤ j → j < n → L i ≤ L j)
    (hreach : ∀ j ≤ k, R j ≤ c) (hlt : c < L (k + 1)) : False := by
  have hk : k < n := by omega
  
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  
  have hLk1 : Icc (L (k + 1)) (R (k + 1)) ⊆ Icc a b := hsub (k + 1) hk1
  have hmem1 : L (k + 1) ∈ Icc a b := hLk1 ⟨le_refl _, hnd (k + 1) hk1⟩
  have hmemk : L k ∈ Icc a b := (hsub k hk) ⟨le_refl _, hnd k hk⟩
  have hay : a ≤ y := le_trans hmemk.1 (le_trans (le_trans (hnd k hk) (hreach k (le_refl k)))
    (le_of_lt hy1))
  have hyb : y ≤ b := le_trans (le_of_lt hy2) hmem1.2
  
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp (hcov ⟨hay, hyb⟩)
  have hsn : s < n := Finset.mem_range.mp hs
  
  rcases le_or_gt s k with hsk | hsk
  · exact absurd hys.2 (not_le.mpr (lt_of_le_of_lt (hreach s hsk) hy1))
  · have : L (k + 1) ≤ L s := hsorted (k + 1) s hsk hsn
    exact absurd hys.1 (not_le.mpr (lt_of_lt_of_le hy2 this))

theorem reach_next (n : ℕ) (L R : ℕ → ℝ) (a b : ℝ) (k : ℕ) (hk1 : k + 1 < n)
    (hnd : ∀ j < n, L j ≤ R j)
    (hcov : Icc a b ⊆ ⋃ j ∈ Finset.range n, Icc (L j) (R j))
    (hsub : ∀ j, j < n → Icc (L j) (R j) ⊆ Icc a b)
    (hsorted : ∀ i j, i ≤ j → j < n → L i ≤ L j) :
    ∃ j ≤ k, L (k + 1) ≤ R j := by
  by_contra hcon
  push_neg at hcon
  
  classical
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), R j ≤ R m :=
    Finset.exists_max_image (Finset.range (k + 1)) R ⟨0, by simp⟩
  have hmk : m ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hm
  refine no_gap_in_sorted_cover n L R a b (R m) k hk1 hnd hcov hsub hsorted
    (fun j hj => hmax j (Finset.mem_range.mpr (by omega))) (hcon m hmk)

theorem cover_witness :
    Icc (0:ℝ) 2 ⊆ ⋃ j ∈ Finset.range 2, Icc ((![0, 1] : Fin 2 → ℝ) ⟨(HMod.hMod (j) (2)), by omega⟩)
      ((![1, 2] : Fin 2 → ℝ) ⟨(HMod.hMod (j) (2)), by omega⟩) := by
  intro x hx
  rcases le_or_gt x 1 with h | h
  · exact Set.mem_iUnion₂.mpr ⟨0, by simp, by simpa using ⟨hx.1, h⟩⟩
  · exact Set.mem_iUnion₂.mpr ⟨1, by simp, by simpa using ⟨le_of_lt h, hx.2⟩⟩

end Erdos634.ChainOrder
end PackMod_06_06

section PackMod_06_07
namespace Erdos634.LemmaS

def relSpaceInt (n : ℕ) (a : Fin 3 → ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  ⨅ (k : ℤ) (_ : Int.gcd k n = 1),
    LinearMap.ker (∑ i, saw ((k * (a i : ℤ) : ℤ) / (n : ℚ)) •
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) i)

theorem saw_add_int (t : ℚ) (m : ℤ) : saw (t + m) = saw t := by
  unfold saw; rw [Int.fract_add_intCast]

theorem mem_relSpaceInt {n : ℕ} {a : Fin 3 → ℕ} {e : Fin 3 → ℚ} :
    e ∈ relSpaceInt n a ↔
      ∀ k : ℤ, Int.gcd k n = 1 → ∑ i, saw ((k * (a i : ℤ) : ℤ) / (n : ℚ)) * e i = 0 := by
  simp [relSpaceInt, Submodule.mem_iInf, LinearMap.mem_ker]

theorem relSpaceInt_eq {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ) : relSpaceInt n a = relSpace n a := by
  ext e
  rw [mem_relSpaceInt, mem_relSpace]
  constructor
  · intro h k hk
    have := h k (by simpa [Int.gcd_natCast_natCast] using hk)
    simpa using this
  · intro h k hk
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    set k' := ((HMod.hMod (k) ((n : ℤ)))).toNat with hk'
    have hk'z : (k' : ℤ) = (HMod.hMod (k) ((n : ℤ))) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    have hcop : k'.Coprime n := by
      have : Int.gcd ((HMod.hMod (k) ((n : ℤ)))) n = 1 := by rw [Int.gcd_emod]; exact hk
      rw [← hk'z] at this
      simpa [Int.gcd_natCast_natCast] using this
    have := h k' hcop
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    have hdecomp : (k : ℚ) = (k' : ℚ) + (n : ℚ) * ((k / n : ℤ) : ℚ) := by
      have := Int.emod_add_mul_ediv k n
      rw [← hk'z] at this
      exact_mod_cast this.symm
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (((k * (a i : ℤ) : ℤ) : ℚ) / n) = ((k' * a i : ℕ) : ℚ) / n + ((k / n * a i : ℤ) : ℚ) := by
      push_cast
      rw [hdecomp]
      field_simp
    rw [this, saw_add_int]

theorem lemmaS_finite_int {n : ℕ} (hn : n = 21 ∨ n = 28 ∨ n = 42 ∨ n = 66) (a : Fin 3 → ℕ)
    (hpos : ∀ i, 0 < a i) (hsum : ∑ i, a i = n)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    relSpaceInt n a = trivSpace n a := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  rw [relSpaceInt_eq hn0]
  exact lemmaS_finite hn a hpos hsum hgcd

end Erdos634.LemmaS
end PackMod_06_07

section PackMod_06_08
open MeasureTheory Set

namespace Erdos634.E2Join

theorem sector_agree (θ : ℝ) : Wedge.sector θ = SectorArea.sector θ := rfl

theorem volume_halfplane_wedge {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
          ∩ {p : ℝ × ℝ | 0 < p.2}
          ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2})
      = ENNReal.ofReal (θ / 2) := by
  rw [← Wedge.sector_eq_halfplanes h0 hπ, sector_agree]
  exact SectorArea.volume_sector (le_of_lt h0) hπ

def toPair (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  MeasurableEquiv.finTwoArrow (WithLp.ofLp p)

theorem measurePreserving_toPair : MeasurePreserving toPair :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

def wedge (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  toPair ⁻¹' ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
            ∩ {p : ℝ × ℝ | 0 < p.2}
            ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2})

theorem volume_wedge {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume (wedge θ) = ENNReal.ofReal (θ / 2) := by
  have hopen : IsOpen ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      ∩ {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2}) := by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  rw [wedge, measurePreserving_toPair.measure_preimage hopen.measurableSet.nullMeasurableSet]
  exact volume_halfplane_wedge h0 hπ

end Erdos634.E2Join
end PackMod_06_08

section PackMod_06_09
open scoped Classical

namespace Erdos634.Draft.DiscPrime

open Erdos634.InvariantProduct

theorem disc_not_square_prime (N : ℕ) (q : ℤ) (hprime : N.Prime) (h3 : 3 < N) :
    (N : ℤ) ^ 2 + 14 * (N : ℤ) + 1 ≠ q ^ 2 := by
  
  rcases Nat.lt_or_ge N 7 with h6 | h6
  · 
    have hN5 : N = 5 := by
      interval_cases N
      · exact absurd hprime (by norm_num)
      · rfl
      · exact absurd hprime (by norm_num)
    subst hN5
    
    intro h
    have hq96 : q ^ 2 = 96 := by push_cast at h; linarith
    have h1 : q ≤ 9 := by nlinarith [sq_nonneg (q - 10)]
    have h2 : -9 ≤ q := by nlinarith [sq_nonneg (q + 10)]
    interval_cases q <;> omega
  · 
    exact disc_not_square (N : ℤ) q (by exact_mod_cast h6)

theorem disc_not_square_prime_ge2 (N : ℕ) (q : ℤ) (hprime : N.Prime) :
    (N : ℤ) ^ 2 + 14 * (N : ℤ) + 1 ≠ q ^ 2 := by
  rcases Nat.lt_or_ge N 4 with h3 | h3
  · 
    have hN2 : 2 ≤ N := hprime.two_le
    interval_cases N
    · 
      intro h
      have : q ^ 2 = 33 := by push_cast at h; linarith
      have h1 : q ≤ 5 := by nlinarith [sq_nonneg (q - 6)]
      have h2 : -5 ≤ q := by nlinarith [sq_nonneg (q + 6)]
      interval_cases q <;> omega
    · 
      intro h
      have : q ^ 2 = 52 := by push_cast at h; linarith
      have h1 : q ≤ 7 := by nlinarith [sq_nonneg (q - 8)]
      have h2 : -7 ≤ q := by nlinarith [sq_nonneg (q + 8)]
      interval_cases q <;> omega
  · 
    exact disc_not_square_prime N q hprime (by omega)

end Erdos634.Draft.DiscPrime
end PackMod_06_09

section PackMod_06_10
namespace Erdos634.RunOrientation

open Erdos634.Inflation Erdos634.Inflation.Orient

theorem corner_anchored_run_all_BG (L : List Orient)
    (h : L.IsChain (fun l r => admissiblePair l r = true))
    (hhead : L.head? = some Orient.BG) :
    L = List.replicate L.length Orient.BG := by
  obtain ⟨j, k, hjk⟩ := orient_monotone L h
  cases j with
  | zero =>
      subst hjk
      simp
  | succ j' =>
      exfalso
      subst hjk
      rw [List.replicate_succ] at hhead
      simp [List.head?] at hhead

theorem corner_anchored_run_last (L : List Orient)
    (h : L.IsChain (fun l r => admissiblePair l r = true))
    (hhead : L.head? = some Orient.BG) (hne : L ≠ []) :
    L.getLast hne = Orient.BG := by
  have hall := corner_anchored_run_all_BG L h hhead
  have hforall : ∀ x ∈ L, x = Orient.BG := by
    intro x hx
    rw [hall] at hx
    exact List.eq_of_mem_replicate hx
  exact hforall _ (List.getLast_mem hne)

end Erdos634.RunOrientation
end PackMod_06_10

