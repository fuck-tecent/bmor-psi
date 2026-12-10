import Mathlib
import Mathlib.Tactic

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

section PackMod_02_01
namespace Erdos634.CChord

variable {e f a b c : ℕ}

theorem c_chord_dichotomy (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f)
    (ha : a = e * f) (hb : b + e * e = f * f) (hc : c = f * f)
    {x y z : ℕ} (h : x * a + y * b + z * c = c) :
    (x = 0 ∧ y = 0 ∧ z = 1) ∨ (e = 1 ∧ x = f ∧ y = 0 ∧ z = 0) := by
  have ha2 : 2 ≤ a := by subst ha; nlinarith
  have hb3 : 3 ≤ b := by nlinarith
  have hcpos : 0 < c := by subst hc; nlinarith
  have hz : z ≤ 1 := by nlinarith
  interval_cases z
  · 
    right
    simp only [Nat.zero_mul, Nat.add_zero] at h
    have hy0 : y = 0 := by
      by_contra hy
      have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hy
      have hye : y ≤ e := by
        by_contra hye'
        have h1 : e + 1 ≤ y := by omega
        have h2 : (e + 1) * b ≤ y * b := Nat.mul_le_mul_right b h1
        have hgt : c < (e + 1) * b := by subst hc; nlinarith
        omega
      have hkey : (y : ℤ) * ((f : ℤ) * f) + (x : ℤ) * ((e : ℤ) * f)
          = (f : ℤ) * f + (y : ℤ) * ((e : ℤ) * e) := by
        have h2 : y * b + y * (e * e) = y * (f * f) := by rw [← Nat.mul_add, hb]
        have h3 : x * (e * f) + y * b = f * f := by subst ha hc; omega
        have hnat : y * (f * f) + x * (e * f) = f * f + y * (e * e) := by omega
        exact_mod_cast hnat
      have hdvd : (e : ℤ) ∣ ((y : ℤ) - 1) * ((f : ℤ) * f) :=
        ⟨(y : ℤ) * e - (x : ℤ) * f, by linear_combination hkey⟩
      have hcopZ : IsCoprime (e : ℤ) ((f : ℤ) * f) := by
        have hn : Nat.Coprime e (f * f) := hco.mul_right hco
        have h4 := (Nat.isCoprime_iff_coprime (m := e) (n := f * f)).mpr hn
        push_cast at h4
        exact h4
      have hy_dvd : (e : ℤ) ∣ (y : ℤ) - 1 := hcopZ.dvd_of_dvd_mul_right hdvd
      obtain ⟨k, hk⟩ := hy_dvd
      have hepos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
      have hlt : (e : ℤ) * k < (e : ℤ) * 1 := by
        have hyle : (y : ℤ) ≤ (e : ℤ) := by exact_mod_cast hye
        nlinarith [hk]
      have hge : (0 : ℤ) ≤ (e : ℤ) * k := by
        have hy1' : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy1
        nlinarith [hk]
      have hk_lt : k < 1 := lt_of_mul_lt_mul_left hlt (le_of_lt hepos)
      have hk_ge : 0 ≤ k := nonneg_of_mul_nonneg_right hge hepos
      have hk0 : k = 0 := by omega
      have hy_eq : y = 1 := by
        have h5 : (y : ℤ) - 1 = 0 := by rw [hk, hk0]; ring
        have h6 : (y : ℤ) = 1 := by omega
        exact_mod_cast h6
      subst hy_eq
      have hx_ef : x * (e * f) = e * e := by subst ha hc; omega
      have hx_f : x * f = e := by
        have h5 : e * (x * f) = e * e := by rw [← hx_ef]; ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) h5
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at hx_f; omega
      · have h7 : f ≤ x * f := Nat.le_mul_of_pos_left f h0
        omega
    subst hy0
    simp only [Nat.zero_mul, Nat.add_zero] at h
    have hxe : x * e = f := by
      have h1 : x * (e * f) = f * f := by subst ha hc; omega
      have h2 : (x * e) * f = f * f := by rw [← h1]; ring
      exact Nat.eq_of_mul_eq_mul_right (by omega) h2
    have he_dvd : e ∣ f := ⟨x, by rw [← hxe]; ring⟩
    have he1 : e = 1 := Nat.Coprime.eq_one_of_dvd hco he_dvd
    subst he1
    simp only [Nat.mul_one] at hxe
    exact ⟨rfl, hxe, rfl, rfl⟩
  · 
    left
    have hsum : x * a + y * b = 0 := by omega
    have hx : x = 0 := by
      rcases Nat.mul_eq_zero.mp (by omega : x * a = 0) with h0 | h0
      · exact h0
      · omega
    have hy : y = 0 := by
      rcases Nat.mul_eq_zero.mp (by omega : y * b = 0) with h0 | h0
      · exact h0
      · omega
    exact ⟨hx, hy, rfl⟩

theorem c_chord_unique_thick {e f x y z : ℕ} (he : 2 ≤ e) (hef : e < f)
    (hco : Nat.Coprime e f)
    (h : x * (e * f) + y * (f * f - e * e) + z * (f * f) = f * f) :
    x = 0 ∧ y = 0 ∧ z = 1 := by
  have hee : e * e < f * f := by nlinarith
  have hbe : 1 ≤ f * f - e * e := by omega
  have hcoff : Nat.Coprime e (f * f) := Nat.Coprime.mul_right hco hco
  rcases Nat.lt_or_ge z 2 with hz2 | hz2
  · interval_cases z
    · 
      exfalso
      have h : x * (e * f) + y * (f * f - e * e) = f * f := by omega
      rcases Nat.eq_zero_or_pos y with hy0 | hy1
      · subst hy0
        simp only [Nat.zero_mul, Nat.add_zero] at h
        have hdvd : e ∣ f * f := by
          rw [← h]; exact ⟨x * f, by ring⟩
        have hg := Nat.dvd_gcd (dvd_refl e) hdvd
        rw [Nat.coprime_iff_gcd_eq_one.mp hcoff] at hg
        have := Nat.le_of_dvd (by norm_num) hg; omega
      · 
        obtain ⟨w, rfl⟩ : ∃ w, y = w + 1 := ⟨y - 1, by omega⟩
        have hexp : (w + 1) * (f * f - e * e) + (w + 1) * (e * e) = (w + 1) * (f * f) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hw1 : w * (f * f) + (f * f) = (w + 1) * (f * f) := by ring
        have hkey : w * (f * f) + x * (e * f) = (w + 1) * (e * e) := by omega
        have hd1 : e ∣ (w + 1) * (e * e) := ⟨(w + 1) * e, by ring⟩
        have hd2 : e ∣ x * (e * f) := ⟨x * f, by ring⟩
        have hd3 : e ∣ w * (f * f) := by
          have h6 := Nat.dvd_sub hd1 hd2
          have h7 : (w + 1) * (e * e) - x * (e * f) = w * (f * f) := by omega
          rwa [h7] at h6
        have hdw : e ∣ w := (Nat.Coprime.dvd_of_dvd_mul_right hcoff) hd3
        rcases Nat.eq_zero_or_pos w with hw0 | hwpos
        · 
          subst hw0
          simp only [Nat.zero_mul, Nat.zero_add] at hkey
          have hxf : x * f = e := by
            have h9 : x * (e * f) = e * e := by omega
            have h8 : e * (x * f) = e * e := by rw [← h9]; ring
            exact Nat.eq_of_mul_eq_mul_left (by omega) h8
          rcases Nat.eq_zero_or_pos x with hx0 | hx1
          · subst hx0; simp at hxf; omega
          · have : f ≤ x * f := Nat.le_mul_of_pos_left f hx1
            omega
        · 
          have hwe : e ≤ w := Nat.le_of_dvd hwpos hdw
          have hsz : (e + 1) * (f * f - e * e) ≤ (w + 1) * (f * f - e * e) :=
            Nat.mul_le_mul_right _ (by omega)
          have hgt : f * f < (e + 1) * (f * f - e * e) := by
            have hfe : e + 1 ≤ f := hef
            have h9 : e * e + e < f * f := by nlinarith
            have h10 : (e + 1) * (f * f - e * e) = e * (f * f - e * e) + (f * f - e * e) := by
              ring
            nlinarith [Nat.sub_add_cancel (Nat.le_of_lt hee)]
          omega
    · 
      have hx : x * (e * f) = 0 := by omega
      have hy : y * (f * f - e * e) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hx with h0 | h0
      · rcases Nat.mul_eq_zero.mp hy with h1 | h1
        · exact ⟨h0, h1, rfl⟩
        · omega
      · have : 0 < e * f := Nat.mul_pos (by omega) (by omega)
        omega
  · 
    exfalso
    have : 2 * (f * f) ≤ z * (f * f) := Nat.mul_le_mul_right _ hz2
    have hff : 0 < f * f := Nat.mul_pos (by omega) (by omega)
    omega

theorem base_trichotomy {e f x y z : ℕ} (he : 1 ≤ e) (hef : e < f)
    (hco : Nat.Coprime e f) (hsep : 2 * e * f + e * e < f * f)
    (h : x * (e * f) + y * (f * f - e * e) + z * (f * f) = e * (3 * (f * f) - e * e)) :
    (x = 0 ∧ y = e ∧ z = 2 * e) ∨ (x = f ∧ y = e ∧ z = e) ∨
    (x = 2 * f ∧ y = e ∧ z = 0) := by
  have hee : e * e < f * f := by nlinarith
  have hcof : Nat.Coprime f e := Nat.coprime_comm.mp hco
  have hcofe : Nat.Coprime f (e * e) := Nat.Coprime.mul_right hcof hcof
  
  have hstep1 : e ≤ y ∧ f ∣ y - e := by
    rcases Nat.lt_or_ge y e with hy | hy
    · 
      exfalso
      have hkey : x * (e * f) + z * (f * f) + (e - y) * (e * e) + y * (f * f)
          = e * (3 * (f * f)) := by
        have hx1 : y * (f * f - e * e) + y * (e * e) = y * (f * f) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hx2 : (e - y) * (e * e) + y * (e * e) = e * (e * e) := by
          rw [← Nat.add_mul]; congr 1; omega
        have hx3 : e * (3 * (f * f) - e * e) + e * (e * e) = e * (3 * (f * f)) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      have hd : f ∣ (e - y) * (e * e) := by
        have d1 : f ∣ x * (e * f) := ⟨x * e, by ring⟩
        have d2 : f ∣ z * (f * f) := ⟨z * f, by ring⟩
        have d3 : f ∣ y * (f * f) := ⟨y * f, by ring⟩
        have d4 : f ∣ e * (3 * (f * f)) := ⟨e * 3 * f, by ring⟩
        have h5 : e * (3 * (f * f)) - x * (e * f) - z * (f * f) - y * (f * f)
            = (e - y) * (e * e) := by omega
        have h6 := Nat.dvd_sub (Nat.dvd_sub (Nat.dvd_sub d4 d1) d2) d3
        rwa [h5] at h6
      have hdey : f ∣ e - y := (Nat.Coprime.dvd_of_dvd_mul_right hcofe) hd
      have : e - y = 0 ∨ f ≤ e - y := by
        rcases Nat.eq_zero_or_pos (e - y) with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (Nat.le_of_dvd h0 hdey)
      omega
    · constructor
      · exact hy
      · have hkey : x * (e * f) + z * (f * f) + y * (f * f)
            = e * (3 * (f * f)) + (y - e) * (e * e) := by
          have hx1 : y * (f * f - e * e) + y * (e * e) = y * (f * f) := by
            rw [← Nat.mul_add]; congr 1; omega
          have hx2 : (y - e) * (e * e) + e * (e * e) = y * (e * e) := by
            rw [← Nat.add_mul]; congr 1; omega
          have hx3 : e * (3 * (f * f) - e * e) + e * (e * e) = e * (3 * (f * f)) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hd : f ∣ (y - e) * (e * e) := by
          have d1 : f ∣ x * (e * f) := ⟨x * e, by ring⟩
          have d2 : f ∣ z * (f * f) := ⟨z * f, by ring⟩
          have d3 : f ∣ y * (f * f) := ⟨y * f, by ring⟩
          have d4 : f ∣ e * (3 * (f * f)) := ⟨e * 3 * f, by ring⟩
          have h5 : x * (e * f) + z * (f * f) + y * (f * f) - e * (3 * (f * f))
              = (y - e) * (e * e) := by omega
          have h6 := Nat.dvd_sub (Nat.dvd_add (Nat.dvd_add d1 d2) d3) d4
          rwa [h5] at h6
        exact (Nat.Coprime.dvd_of_dvd_mul_right hcofe) hd
  obtain ⟨hye, hdvd⟩ := hstep1
  
  have hy : y = e := by
    rcases Nat.eq_zero_or_pos (y - e) with h0 | h0
    · omega
    · exfalso
      have hyef : e + f ≤ y := by
        have := Nat.le_of_dvd h0 hdvd; omega
      have hsz : (e + f) * (f * f - e * e) ≤ y * (f * f - e * e) :=
        Nat.mul_le_mul_right _ hyef
      have hbig : e * (3 * (f * f) - e * e) < (e + f) * (f * f - e * e) := by
        have h7 : (e + f) * (f * f - e * e) = e * (f * f - e * e) + f * (f * f - e * e) := by
          ring
        have h8 : e * (f * f - e * e) + e * (e * e) = e * (f * f) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h9 : e * (3 * (f * f) - e * e) + e * (e * e) = e * (3 * (f * f)) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h10 : f * (2 * e * f + e * e) < f * (f * f) :=
          (Nat.mul_lt_mul_left (show 0 < f by omega)).mpr hsep
        have h11 : f * (f * f - e * e) + f * (e * e) = f * (f * f) := by
          rw [← Nat.mul_add]; congr 1; omega
        nlinarith
      omega
  rw [hy] at h
  clear hye hdvd
  
  have hxz : x * e + z * f = 2 * e * f := by
    have hx1 : e * (f * f - e * e) + e * (e * e) = e * (f * f) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hx3 : e * (3 * (f * f) - e * e) + e * (e * e) = e * (3 * (f * f)) := by
      rw [← Nat.mul_add]; congr 1; omega
    have b1 : e * (3 * (f * f)) = 3 * (e * (f * f)) := by ring
    rw [b1] at hx3
    have hkey : x * (e * f) + z * (f * f) = 2 * (e * (f * f)) := by omega
    have h12 : (x * e + z * f) * f = (2 * e * f) * f := by
      have hb : x * (e * f) + z * (f * f) = (x * e + z * f) * f := by ring
      have h13 : 2 * (e * (f * f)) = (2 * e * f) * f := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) h12
  have hdx : f ∣ x := by
    have hd : f ∣ x * e := by
      have d2 : f ∣ z * f := ⟨z, Nat.mul_comm z f⟩
      have d4 : f ∣ 2 * e * f := ⟨2 * e, by ring⟩
      have h5 : 2 * e * f - z * f = x * e := by omega
      have h6 := Nat.dvd_sub d4 d2
      rwa [h5] at h6
    exact (Nat.Coprime.dvd_of_dvd_mul_right hcof) hd
  obtain ⟨k, hk⟩ := hdx
  have hx2f : x ≤ 2 * f := by nlinarith
  have hk2 : k ≤ 2 := by nlinarith
  interval_cases k
  · left
    have hx0 : x = 0 := by omega
    subst hx0
    constructor
    · rfl
    · constructor
      · exact hy
      · have hb : (2 : ℕ) * e * f = (2 * e) * f := by ring
        have hz : z * f = (2 * e) * f := by omega
        have := Nat.eq_of_mul_eq_mul_right (show 0 < f by omega) hz
        omega
  · right; left
    constructor
    · omega
    · constructor
      · exact hy
      · have hxe : x * e = e * f := by
          rw [hk]; ring
        have hb : (2 : ℕ) * e * f = e * f + e * f := by ring
        have hz : z * f = e * f := by omega
        have := Nat.eq_of_mul_eq_mul_right (show 0 < f by omega) hz
        omega
  · right; right
    constructor
    · omega
    · constructor
      · exact hy
      · have hxe : x * e = 2 * e * f := by
          rw [hk]; ring
        have hz : z * f = 0 := by omega
        rcases Nat.mul_eq_zero.mp hz with h0 | h0
        · omega
        · omega

theorem base_dichotomy_thick {e f x y z : ℕ} (he : 1 ≤ e) (hef : e < f)
    (hco : Nat.Coprime e f) (hsep : 2 * e * f + e * e < f * f) (hz : 1 ≤ z)
    (h : x * (e * f) + y * (f * f - e * e) + z * (f * f) = e * (3 * (f * f) - e * e)) :
    (x = 0 ∧ y = e ∧ z = 2 * e) ∨ (x = f ∧ y = e ∧ z = e) := by
  rcases base_trichotomy he hef hco hsep h with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso; omega

theorem base_trichotomy_2e {e f x y z : ℤ} (he : 1 ≤ e) (hef2 : 2 * e < f)
    (hco : IsCoprime e f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x * (e * f) + y * (f * f - e * e) + z * (f * f) = e * (3 * (f * f) - e * e)) :
    (x = 0 ∧ y = e ∧ z = 2 * e) ∨ (x = f ∧ y = e ∧ z = e) ∨ (x = 2 * f ∧ y = e ∧ z = 0) := by
  have hf : 0 < f := by linarith
  have hef : e < f := by linarith
  have hdvdraw : f ∣ e ^ 2 * (y - e) := by
    refine ⟨x * e + y * f + z * f - 3 * e * f, ?_⟩
    nlinarith [h]
  have hcoe2 : IsCoprime f (e ^ 2) := (hco.symm.pow_right)
  have hdvdy : f ∣ (y - e) := hcoe2.dvd_of_dvd_mul_left hdvdraw
  obtain ⟨k, hk⟩ := hdvdy
  have hyk : y = e + f * k := by linarith [hk]
  have hkpos : 0 ≤ k := by
    by_contra hcon
    push Not at hcon
    have hcon2 : k ≤ -1 := by omega
    have hprod : f * k ≤ f * (-1) := mul_le_mul_of_nonneg_left hcon2 hf.le
    nlinarith [hy, he, hef2, hyk, hprod]
  rcases eq_or_lt_of_le hkpos with hk0 | hk1
  · have hye : y = e := by rw [hyk, ← hk0]; ring
    have hxz : x * e + z * f = 2 * e * f := by nlinarith [h, hye]
    have hdvdxraw : f ∣ e * x := by
      refine ⟨2 * e - z, ?_⟩
      nlinarith [hxz]
    have hdvdx : f ∣ x := (hco.symm).dvd_of_dvd_mul_left hdvdxraw
    obtain ⟨j, hj⟩ := hdvdx
    have hj0 : 0 ≤ j := by
      by_contra hcon
      push Not at hcon
      nlinarith [hx, hj, hf, hcon]
    have hjez : j * e + z = 2 * e := by
      have hcancel : f * (j * e + z) = f * (2 * e) := by nlinarith [hxz, hj]
      exact mul_left_cancel₀ (ne_of_gt hf) hcancel
    have hj2 : j ≤ 2 := by nlinarith [hz, hjez, he]
    interval_cases j
    · left; refine ⟨by omega, hye, by omega⟩
    · right; left; refine ⟨by omega, hye, by omega⟩
    · right; right; refine ⟨by omega, hye, by omega⟩
  · exfalso
    have hxz2 : x * e + z * f = 2 * e * f - k * (f * f - e * e) := by nlinarith [h, hyk]
    have hdvdxraw : f ∣ e * (x - k * e) := by
      refine ⟨2 * e - z - k * f, ?_⟩
      nlinarith [hxz2]
    have hdvdx : f ∣ (x - k * e) := (hco.symm).dvd_of_dvd_mul_left hdvdxraw
    obtain ⟨c, hc⟩ := hdvdx
    have hxc : x = k * e + f * c := by linarith [hc]
    have hzc : z = (2 - c) * e - k * f := by
      have heq : f * z = f * ((2 - c) * e - k * f) := by nlinarith [hxz2, hxc]
      exact mul_left_cancel₀ (ne_of_gt hf) heq
    have hcbound1 : -c * f ≤ k * e := by nlinarith [hx, hxc]
    have hcbound2 : k * f ≤ (2 - c) * e := by nlinarith [hz, hzc]
    have hmid : -2 * c < k := by
      by_cases hcneg : c ≤ 0
      · nlinarith [hk1]
      · have hcpos : 0 < c := not_le.mp hcneg
        nlinarith [hef2, hcbound1, he, hcpos]
    have hfinal : 2 * k < 2 - c := by nlinarith [hef2, hcbound2, he, hk1]
    omega

theorem base_trichotomy_2e_nat {e f x y z : ℕ} (he : 1 ≤ e) (hef2 : 2 * e < f)
    (hco : Nat.Coprime e f)
    (h : x * (e * f) + y * (f * f - e * e) + z * (f * f) = e * (3 * (f * f) - e * e)) :
    (x = 0 ∧ y = e ∧ z = 2 * e) ∨ (x = f ∧ y = e ∧ z = e) ∨ (x = 2 * f ∧ y = e ∧ z = 0) := by
  have hcoz : IsCoprime (e:ℤ) (f:ℤ) := Nat.isCoprime_iff_coprime.mpr hco
  have hcast : (x:ℤ) * ((e:ℤ) * (f:ℤ)) + (y:ℤ) * ((f:ℤ) * (f:ℤ) - (e:ℤ) * (e:ℤ)) +
      (z:ℤ) * ((f:ℤ) * (f:ℤ)) = (e:ℤ) * (3 * ((f:ℤ) * (f:ℤ)) - (e:ℤ) * (e:ℤ)) := by
    have hee : e * e ≤ f * f := by nlinarith
    have h3ee : e * e ≤ 3 * (f * f) := by nlinarith
    have hcast' := congrArg (fun n : ℕ => (n:ℤ)) h
    push_cast [Nat.cast_sub hee, Nat.cast_sub h3ee] at hcast'
    linarith [hcast']
  have := base_trichotomy_2e (e := (e:ℤ)) (f := (f:ℤ)) (x := (x:ℤ)) (y := (y:ℤ)) (z := (z:ℤ))
    (by exact_mod_cast he) (by exact_mod_cast hef2) hcoz (by positivity) (by positivity)
    (by positivity) hcast
  rcases this with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  · right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  · right; right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem base_dichotomy_2e {e f x y z : ℕ} (he : 1 ≤ e) (hef2 : 2 * e < f)
    (hco : Nat.Coprime e f) (hz : 1 ≤ z)
    (h : x * (e * f) + y * (f * f - e * e) + z * (f * f) = e * (3 * (f * f) - e * e)) :
    (x = 0 ∧ y = e ∧ z = 2 * e) ∨ (x = f ∧ y = e ∧ z = e) := by
  rcases base_trichotomy_2e_nat he hef2 hco h with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso; omega

theorem fill_beta (x y z : ℕ) (h1 : x + 2 * z = 0) (h2 : y + z = 1) :
    x = 0 ∧ y = 1 ∧ z = 0 := by omega

theorem fill_alpha (x y z : ℕ) (h1 : x + 2 * z = 1) (h2 : y + z = 0) :
    x = 1 ∧ y = 0 ∧ z = 0 := by omega

theorem fill_alpha_beta (x y z : ℕ) (h1 : x + 2 * z = 1) (h2 : y + z = 1) :
    x = 1 ∧ y = 1 ∧ z = 0 := by omega

theorem base_not_all_c {e f : ℕ} (hf : 2 ≤ f) (he : e < f) (hco : Nat.Coprime e f)
    (h : (f * f) ∣ e * (3 * (f * f) - e * e)) : False := by
  have hfe : Nat.Coprime f e := Nat.coprime_comm.mp hco
  have hle : e * e ≤ 3 * (f * f) := by nlinarith
  have hcube : (f * f) ∣ e * (e * e) := by
    have h3 : (f * f) ∣ e * (3 * (f * f)) := ⟨e * 3, by ring⟩
    have h4 : e * (3 * (f * f)) - e * (3 * (f * f) - e * e) = e * (e * e) := by
      have hx : e * (3 * (f * f) - e * e) + e * (e * e) = e * (3 * (f * f)) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have h5 := Nat.dvd_sub h3 h
    rwa [h4] at h5
  have hc1 : Nat.Coprime (f * f) e := Nat.Coprime.mul_left hfe hfe
  have hcop3 : Nat.Coprime (f * f) (e * (e * e)) :=
    Nat.Coprime.mul_right hc1 (Nat.Coprime.mul_right hc1 hc1)
  have hone : f * f = 1 := Nat.eq_one_of_dvd_coprimes hcop3 dvd_rfl hcube
  have : 4 ≤ f * f := by nlinarith
  omega

theorem cornerpara_filter {x y z : ℕ} (hlen : 4 ≤ x + y + z) (hxz : x + z ≤ 3)
    (hcorner : 4 ≤ x + z) : False := by omega

end Erdos634.CChord
end PackMod_02_01

section PackMod_02_02
namespace Erdos634.Draft.NearBase

open Real

theorem cond1_iff_sq {h ℓ cg : ℝ} (hh : 0 ≤ h) (hℓ : 0 < ℓ) (hcg : 0 < cg) :
    h < ℓ * cg ↔ h ^ 2 < ℓ ^ 2 * cg ^ 2 := by
  have hp : 0 < ℓ * cg := mul_pos hℓ hcg
  constructor
  · intro h1; nlinarith
  · intro h1; by_contra h2; push Not at h2; nlinarith

theorem cond2_of_sq {h ℓ L H : ℝ} (hh : 0 ≤ h) (hℓ : 0 < ℓ) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hlt : h < ℓ) (hsq : h ^ 2 * ((ℓ + L) ^ 2 + H ^ 2) < H ^ 2 * ℓ ^ 2) :
    h * (1 + L / ℓ) < H * √(1 - h ^ 2 / ℓ ^ 2) := by
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hr : 0 ≤ 1 - h ^ 2 / ℓ ^ 2 := by
    rw [sub_nonneg, div_le_one hℓ2]; nlinarith
  set s := √(1 - h ^ 2 / ℓ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - h ^ 2 / ℓ ^ 2 := Real.sq_sqrt hr
  have hlhs : h * (1 + L / ℓ) = h * (ℓ + L) / ℓ := by field_simp
  rw [hlhs]
  have hR : 0 ≤ H * s := mul_nonneg hH hs0
  
  have key : (h * (ℓ + L) / ℓ) ^ 2 < (H * s) ^ 2 := by
    rw [mul_pow, hs2, div_pow]
    rw [div_lt_iff₀ hℓ2]
    have : H ^ 2 * (1 - h ^ 2 / ℓ ^ 2) * ℓ ^ 2 = H ^ 2 * ℓ ^ 2 - H ^ 2 * h ^ 2 := by
      field_simp
    rw [this]; nlinarith
  by_contra hc; push Not at hc
  nlinarith

theorem sq_of_cond2 {h ℓ L H : ℝ} (hh : 0 ≤ h) (hℓ : 0 < ℓ) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hlt : h < ℓ) (h2 : h * (1 + L / ℓ) < H * √(1 - h ^ 2 / ℓ ^ 2)) :
    h ^ 2 * ((ℓ + L) ^ 2 + H ^ 2) < H ^ 2 * ℓ ^ 2 := by
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hr : 0 ≤ 1 - h ^ 2 / ℓ ^ 2 := by
    rw [sub_nonneg, div_le_one hℓ2]; nlinarith
  have hs2 : √(1 - h ^ 2 / ℓ ^ 2) ^ 2 = 1 - h ^ 2 / ℓ ^ 2 := Real.sq_sqrt hr
  have hl0 : 0 ≤ h * (1 + L / ℓ) := mul_nonneg hh (by positivity)
  have hsq : (h * (1 + L / ℓ)) ^ 2 < (H * √(1 - h ^ 2 / ℓ ^ 2)) ^ 2 := by
    have := mul_self_lt_mul_self hl0 h2; nlinarith
  rw [mul_pow, mul_pow, hs2] at hsq
  have e1 : (1 + L / ℓ) ^ 2 = (ℓ + L) ^ 2 / ℓ ^ 2 := by field_simp
  rw [e1] at hsq
  have e2 : h ^ 2 * ((ℓ + L) ^ 2 / ℓ ^ 2) = h ^ 2 * (ℓ + L) ^ 2 / ℓ ^ 2 := by ring
  have e3 : H ^ 2 * (1 - h ^ 2 / ℓ ^ 2) = (H ^ 2 * ℓ ^ 2 - H ^ 2 * h ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e2, e3, div_lt_div_iff_of_pos_right hℓ2] at hsq
  nlinarith

theorem h2_sq {ℓ L H : ℝ} (hℓ : 0 < ℓ) :
    (H / √((1 + L / ℓ) ^ 2 + H ^ 2 / ℓ ^ 2)) ^ 2 = H ^ 2 * ℓ ^ 2 / ((ℓ + L) ^ 2 + H ^ 2) := by
  have hpos : 0 ≤ (1 + L / ℓ) ^ 2 + H ^ 2 / ℓ ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hpos]
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  field_simp

theorem gamma_eq {α β γ : ℝ} (hrel : 3 * α + 2 * β = π) (hγ : γ = 2 * α + β) :
    γ = π / 2 + α / 2 := by subst hγ; linarith

theorem cos_sq_half {e f x : ℝ} (hf : f ≠ 0) (hs : sin x = e / (2 * f)) :
    cos x ^ 2 = (4 * f ^ 2 - e ^ 2) / (4 * f ^ 2) := by
  rw [cos_sq', hs]; field_simp; ring

theorem cos_sq_gamma_half {e f x : ℝ} (hf : f ≠ 0) (hs : sin x = e / (2 * f)) :
    cos ((π / 2 + x) / 2) ^ 2 = (2 * f - e) / (4 * f) := by
  have h1 : cos ((π / 2 + x) / 2) ^ 2 = 1 / 2 + cos (π / 2 + x) / 2 := by
    rw [cos_sq, show 2 * ((π / 2 + x) / 2) = π / 2 + x by ring]
  rw [h1, cos_add, cos_pi_div_two, sin_pi_div_two, hs]
  field_simp; ring

theorem cos_gamma_half_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < π / 2) :
    0 < cos ((π / 2 + x) / 2) := by
  apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]

theorem H_sq {e f b x : ℝ} (hf : f ≠ 0) (hs : sin x = e / (2 * f)) :
    (b * sin (2 * x)) ^ 2 = e ^ 2 * b ^ 2 * (4 * f ^ 2 - e ^ 2) / (4 * f ^ 4) := by
  rw [sin_two_mul, mul_pow, mul_pow, mul_pow, cos_sq_half hf hs, hs]
  field_simp

theorem H_eq_two_area_div {b c s : ℝ} (hc : c ≠ 0) : b * s = 2 * ((1 / 2) * b * c * s) / c := by
  field_simp

theorem c_longest {e f : ℝ} (he : 0 < e) (hef : e < f) : e * f < f ^ 2 ∧ f ^ 2 - e ^ 2 < f ^ 2 := by
  constructor <;> nlinarith

theorem exists_half_angle {e f : ℝ} (he : 0 < e) (hef : e < 2 * f) :
    ∃ x : ℝ, sin x = e / (2 * f) ∧ 0 < x ∧ x < π / 2 ∧ 0 < cos x := by
  have hf : 0 < f := by linarith
  have h1 : e / (2 * f) < 1 := by rw [div_lt_one (by positivity)]; exact hef
  have h0 : 0 < e / (2 * f) := by positivity
  refine ⟨arcsin (e / (2 * f)), sin_arcsin (by linarith) h1.le, arcsin_pos.mpr h0,
    arcsin_lt_pi_div_two.mpr h1, ?_⟩
  rw [cos_arcsin]; apply Real.sqrt_pos.mpr; nlinarith

theorem h_sq_47 {x : ℝ} (hs : sin x = 4 / (2 * 7)) : (2 * cos x) ^ 2 = 180 / 49 := by
  rw [mul_pow, cos_sq_half (by norm_num : (7 : ℝ) ≠ 0) hs]; norm_num

theorem H_sq_47 {x : ℝ} (hs : sin x = 4 / (2 * 7)) :
    ((33 : ℝ) * sin (2 * x)) ^ 2 = 784080 / 2401 := by
  rw [H_sq (by norm_num : (7 : ℝ) ≠ 0) hs]; norm_num

theorem margins_47 :
    (28 : ℚ) ^ 2 * ((2 * 7 - 4) / (4 * 7)) - 180 / 49 = 13540 / 49 ∧
    (784080 / 2401 : ℚ) * (1 - (180 / 49) / 28 ^ 2) - (180 / 49) * (1 + 49 / 28) ^ 2
      = 6854421915 / 23059204 := by
  norm_num

theorem nb_holds_47 {x : ℝ} (hs : sin x = 4 / (2 * 7)) (hx0 : 0 < x) (hx1 : x < π / 2) :
    2 * cos x < 28 * cos ((π / 2 + x) / 2) ∧
      2 * cos x * (1 + 49 / 28) < (33 * sin (2 * x)) * √(1 - (2 * cos x) ^ 2 / 28 ^ 2) := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hh := h_sq_47 hs
  have hH := H_sq_47 hs
  have hg := cos_sq_gamma_half (by norm_num : (7 : ℝ) ≠ 0) hs
  have hgpos := cos_gamma_half_pos hx0 hx1
  have hsin2 : 0 < sin (2 * x) := by
    rw [sin_two_mul]; have : 0 < sin x := by rw [hs]; norm_num
    positivity
  constructor
  · rw [cond1_iff_sq (by positivity) (by norm_num) hgpos, hh, hg]; norm_num
  · apply cond2_of_sq (by positivity) (by norm_num) (by norm_num) (by positivity)
    · nlinarith
    · rw [hh, hH]; norm_num

theorem tile234_threshold :
    ((2 : ℚ) ^ 2 + 3 ^ 2 - 4 ^ 2) / (2 * 2 * 3) = -1 / 4 ∧
    (2 : ℚ) ^ 2 * ((1 + (-1 / 4)) / 2) = 3 / 2 ∧
    (9 / 2 : ℚ) * (9 / 2 - 2) * (9 / 2 - 3) * (9 / 2 - 4) = 135 / 16 ∧
    (2 : ℚ) ^ 2 * (135 / 16) / 4 ^ 2 = 135 / 64 ∧
    (135 / 64 : ℚ) * 2 ^ 2 / ((2 + 4) ^ 2 + 135 / 64) = 60 / 271 ∧
    min (3 / 2 : ℚ) (60 / 271) = 60 / 271 := by
  norm_num

theorem two_mul_le_sq {e f k : ℕ} (hcop : Nat.Coprime e f) (hk : e + k = f) (hk2 : 2 ≤ k)
    (hdvd : (f + 1) ∣ e ^ 2) : 2 * (f + 1) ≤ (k + 1) ^ 2 := by
  have hdz : ((f : ℤ) + 1) ∣ ((k : ℤ) + 1) ^ 2 := by
    have h1 : ((f : ℤ) + 1) ∣ (e : ℤ) ^ 2 := by exact_mod_cast hdvd
    have h2 : ((k : ℤ) + 1) ^ 2 = (e : ℤ) ^ 2 + ((f : ℤ) + 1) * ((k : ℤ) + 1 - e) := by
      have : (f : ℤ) = e + k := by exact_mod_cast hk.symm
      rw [this]; ring
    rw [h2]; exact dvd_add h1 (dvd_mul_right _ _)
  have hdn : (f + 1) ∣ (k + 1) ^ 2 := by exact_mod_cast hdz
  obtain ⟨m, hm⟩ := hdn
  rcases Nat.lt_or_ge m 2 with h | h
  · exfalso
    interval_cases m
    · simp at hm
    · 
      have hf : f = k * (k + 2) := by nlinarith
      have he : e = k * (k + 1) := by
        have : e + k = k * (k + 2) := by rw [hk, hf]
        nlinarith
      have hke : k ∣ e := ⟨k + 1, he⟩
      have hkf : k ∣ f := ⟨k + 2, hf⟩
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hke hcop) hkf
      omega
  · rw [hm]; nlinarith

theorem thick_poly {f k e b : ℝ} (he : e = f - k) (hb : b = k * (2 * f - k)) (hk2 : 2 ≤ k)
    (hdiv : 2 * (f + 1) ≤ (k + 1) ^ 2) (h52 : 5 * k ≤ 2 * f) :
    e ^ 2 * f ^ 2 * (b + f ^ 2) ^ 2 + e ^ 4 * b ^ 2 < (f + 1) ^ 2 * b ^ 4 := by
  have hf : 5 ≤ f := by linarith
  have hf0 : 0 < f := by linarith
  have he0 : 0 < e := by rw [he]; linarith
  have hef : e < f := by rw [he]; linarith
  have hb1 : 8 / 5 * k * f ≤ b := by
    rw [hb]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (by linarith : (0 : ℝ) ≤ 2 * f - 5 * k)]
  have hk2' : 6 / 5 * f + 1 ≤ k ^ 2 := by nlinarith
  have hkf : 0 ≤ 8 / 5 * k * f := by positivity
  have hbpos : 0 < b := by nlinarith
  have hB : 3 * f ^ 3 ≤ b ^ 2 := by
    have h1 : (8 / 5 * k * f) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hkf hb1 2
    have h2 : (6 / 5 * f + 1) * f ^ 2 ≤ k ^ 2 * f ^ 2 :=
      mul_le_mul_of_nonneg_right hk2' (sq_nonneg f)
    have h3 : (8 / 5 * k * f) ^ 2 = 64 / 25 * (k ^ 2 * f ^ 2) := by ring
    have h4 : 0 ≤ f ^ 2 := sq_nonneg f
    have h5 : 0 ≤ f ^ 3 := by positivity
    nlinarith
  have hbe : b = f ^ 2 - e ^ 2 := by rw [hb, he]; ring
  have he2 : e ^ 2 < f ^ 2 := by nlinarith
  have hbc : b + f ^ 2 < 2 * f ^ 2 := by rw [hbe]; nlinarith
  have hbc0 : 0 < b + f ^ 2 := by positivity
  have t1 : e ^ 2 * f ^ 2 * (b + f ^ 2) ^ 2 < 4 * f ^ 8 := by
    have a2 : (b + f ^ 2) ^ 2 < (2 * f ^ 2) ^ 2 := pow_lt_pow_left₀ hbc hbc0.le two_ne_zero
    have a3 : e ^ 2 * (f ^ 2 * (b + f ^ 2) ^ 2) ≤ f ^ 2 * (f ^ 2 * (b + f ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_right he2.le (by positivity)
    have a4 : f ^ 2 * f ^ 2 * (b + f ^ 2) ^ 2 < f ^ 2 * f ^ 2 * (2 * f ^ 2) ^ 2 :=
      mul_lt_mul_of_pos_left a2 (by positivity)
    have : f ^ 2 * f ^ 2 * (2 * f ^ 2) ^ 2 = 4 * f ^ 8 := by ring
    nlinarith
  have t2 : e ^ 4 * b ^ 2 ≤ f ^ 4 * b ^ 2 := by
    have : e ^ 4 ≤ f ^ 4 := pow_le_pow_left₀ he0.le hef.le 4
    exact mul_le_mul_of_nonneg_right this (sq_nonneg b)
  have t3 : 4 * f ^ 8 + f ^ 4 * b ^ 2 ≤ f ^ 2 * b ^ 4 := by
    have hf3 : f ^ 2 ≤ 3 * f ^ 3 := by nlinarith
    have s1 : 3 * f ^ 3 * (3 * f ^ 3 - f ^ 2) ≤ b ^ 2 * (b ^ 2 - f ^ 2) :=
      mul_le_mul hB (by linarith) (by linarith) (by positivity)
    have s2 : 4 * f ^ 6 ≤ 3 * f ^ 3 * (3 * f ^ 3 - f ^ 2) := by
      have : 3 * f ^ 5 ≤ 5 * f ^ 6 := by
        have : f ^ 5 ≤ f ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have : 0 ≤ f ^ 6 := by positivity
        linarith
      nlinarith
    have s3 : 4 * f ^ 6 + f ^ 2 * b ^ 2 ≤ b ^ 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left s3 (sq_nonneg f)
    nlinarith
  have t4 : f ^ 2 * b ^ 4 < (f + 1) ^ 2 * b ^ 4 := by
    have : 0 < b ^ 4 := by positivity
    have : f ^ 2 < (f + 1) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right this (by positivity)
  linarith

theorem thin_poly {e f : ℝ} (he : 0 < e) (hef : e + 1 ≤ f) :
    e ^ 2 * f ^ 2 * (e * f + f ^ 2) ^ 2 + e ^ 4 * (f ^ 2 - e ^ 2) ^ 2
      < (f + 1) ^ 2 * (f ^ 2 - e ^ 2) ^ 2 * (e * f) ^ 2 := by
  have hf : 0 < f := by linarith
  have hk : 1 ≤ f - e := by linarith
  
  have hid1 : e ^ 2 * f ^ 2 * (e * f + f ^ 2) ^ 2 + e ^ 4 * (f ^ 2 - e ^ 2) ^ 2
      = e ^ 2 * (f + e) ^ 2 * (f ^ 4 + e ^ 2 * (f - e) ^ 2) := by ring
  have hid2 : (f + 1) ^ 2 * (f ^ 2 - e ^ 2) ^ 2 * (e * f) ^ 2
      = e ^ 2 * (f + e) ^ 2 * ((f + 1) ^ 2 * (f - e) ^ 2 * f ^ 2) := by ring
  rw [hid1, hid2]
  have hpos : 0 < e ^ 2 * (f + e) ^ 2 := by positivity
  apply mul_lt_mul_of_pos_left _ hpos
  have hk2 : 1 ≤ (f - e) ^ 2 := by nlinarith
  have a1 : e ^ 2 * (f - e) ^ 2 < f ^ 2 * (f - e) ^ 2 := by
    have : e ^ 2 < f ^ 2 := by nlinarith
    nlinarith
  have a2 : f ^ 4 + f ^ 2 * (f - e) ^ 2 ≤ (f + 1) ^ 2 * (f - e) ^ 2 * f ^ 2 := by
    have : f ^ 2 ≤ (f ^ 2 + 2 * f) * (f - e) ^ 2 := by nlinarith
    nlinarith
  linarith

theorem cond2_sq_of_key {e f b ℓ L C : ℝ} (he : 0 < e) (hf : 0 < f) (hC : 0 < C)
    (hkey : 0 < (f + 1) ^ 2 * b ^ 2 * ℓ ^ 2 - e ^ 2 * f ^ 2 * (ℓ + L) ^ 2 - e ^ 4 * b ^ 2 * C) :
    (e ^ 2 / (f + 1)) ^ 2 * C * ((ℓ + L) ^ 2 + b ^ 2 * e ^ 2 * C / f ^ 2)
      < b ^ 2 * e ^ 2 * C / f ^ 2 * ℓ ^ 2 := by
  rw [← sub_pos]
  have hf1 : (f + 1) ≠ 0 := by positivity
  have hid : b ^ 2 * e ^ 2 * C / f ^ 2 * ℓ ^ 2
      - (e ^ 2 / (f + 1)) ^ 2 * C * ((ℓ + L) ^ 2 + b ^ 2 * e ^ 2 * C / f ^ 2)
      = C * e ^ 2 / (f ^ 2 * (f + 1) ^ 2) *
        ((f + 1) ^ 2 * b ^ 2 * ℓ ^ 2 - e ^ 2 * f ^ 2 * (ℓ + L) ^ 2 - e ^ 4 * b ^ 2 * C) := by
    field_simp; ring
  rw [hid]; positivity

theorem nb_finish {e f b h H C cg ℓ : ℝ} (he : 0 < e) (hf : 0 < f) (hef : e ≤ f) (hh0 : 0 ≤ h)
    (hhsq : h ^ 2 = (e ^ 2 / (f + 1)) ^ 2 * C) (hC : 0 < C) (hg : cg ^ 2 = (2 * f - e) / (4 * f))
    (hgpos : 0 < cg) (hHsq : H ^ 2 = b ^ 2 * e ^ 2 * C / f ^ 2) (hH : 0 ≤ H) (hℓ : 0 < ℓ)
    (h2ℓ : 2 * h < ℓ)
    (hkey : 0 < (f + 1) ^ 2 * b ^ 2 * ℓ ^ 2 - e ^ 2 * f ^ 2 * (ℓ + f ^ 2) ^ 2 - e ^ 4 * b ^ 2 * C) :
    h < ℓ * cg ∧ h * (1 + f ^ 2 / ℓ) < H * √(1 - h ^ 2 / ℓ ^ 2) := by
  constructor
  · rw [cond1_iff_sq hh0 hℓ hgpos, hg]
    have q : 1 / 4 ≤ (2 * f - e) / (4 * f) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have q2 : ℓ ^ 2 * (1 / 4) ≤ ℓ ^ 2 * ((2 * f - e) / (4 * f)) :=
      mul_le_mul_of_nonneg_left q (sq_nonneg _)
    have q3 : (2 * h) ^ 2 < ℓ ^ 2 := pow_lt_pow_left₀ h2ℓ (by linarith) two_ne_zero
    nlinarith
  · apply cond2_of_sq hh0 hℓ (by positivity) hH (by linarith)
    rw [hhsq, hHsq]
    exact cond2_sq_of_key he hf hC hkey

theorem thick_k_bound {f k : ℝ} (hk0 : 0 ≤ k) (hkf : k ≤ f) (hthick : k * (2 * f - k) ≤ (f - k) * f) :
    5 * k ≤ 2 * f := by
  by_contra hcon; push Not at hcon
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 5 * k - 2 * f) (by linarith : (0 : ℝ) < 13 * f - 5 * k)]

theorem family_nb {e f : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (hdvd : (f + 1) ∣ e ^ 2) {x : ℝ} (hs : sin x = e / (2 * f)) (hx0 : 0 < x) (hx1 : x < π / 2) :
    (e ^ 2 / (f + 1) * cos x : ℝ) < min ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2) * cos ((π / 2 + x) / 2) ∧
    (e ^ 2 / (f + 1) * cos x : ℝ) * (1 + (f : ℝ) ^ 2 / min ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2))
      < (((f : ℝ) ^ 2 - e ^ 2) * sin (2 * x)) *
        √(1 - (e ^ 2 / (f + 1) * cos x : ℝ) ^ 2 / min ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2) ^ 2) := by
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have hfR : (0 : ℝ) < f := by linarith
  have hf0 : (f : ℝ) ≠ 0 := hfR.ne'
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hC : cos x ^ 2 = (4 * f ^ 2 - e ^ 2) / (4 * f ^ 2) := cos_sq_half hf0 hs
  have hC0 : 0 < cos x ^ 2 := by positivity
  have hC1 : cos x ^ 2 ≤ 1 := by rw [← cos_sq_add_sin_sq x]; nlinarith [sq_nonneg (sin x)]
  have hg := cos_sq_gamma_half hf0 hs
  have hgpos := cos_gamma_half_pos hx0 hx1
  have hsin2 : 0 < sin (2 * x) := by
    rw [sin_two_mul]
    have : 0 < sin x := by rw [hs]; positivity
    positivity
  have hb0 : 0 < (f : ℝ) ^ 2 - e ^ 2 := by nlinarith
  have hHsq : (((f : ℝ) ^ 2 - e ^ 2) * sin (2 * x)) ^ 2
      = ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * e ^ 2 * cos x ^ 2 / f ^ 2 := by
    rw [H_sq hf0 hs, hC]; field_simp
  have hhsq : (e ^ 2 / (f + 1) * cos x : ℝ) ^ 2 = (e ^ 2 / (f + 1)) ^ 2 * cos x ^ 2 := by
    rw [mul_pow]
  have hh0 : (0 : ℝ) ≤ e ^ 2 / (f + 1) * cos x := by positivity
  have hδ1 : (e : ℝ) ^ 2 / (f + 1) ≤ e ^ 2 / f :=
    div_le_div_of_nonneg_left (by positivity) hfR (by linarith)
  have hhδ : (e ^ 2 / (f + 1) * cos x : ℝ) ≤ e ^ 2 / f := by
    have : cos x ≤ 1 := cos_le_one x
    have : (0 : ℝ) ≤ e ^ 2 / (f + 1) := by positivity
    nlinarith
  have hH0 : 0 ≤ ((f : ℝ) ^ 2 - e ^ 2) * sin (2 * x) := by positivity
  have fin := fun ℓ hℓ h2ℓ hkey =>
    nb_finish (e := (e : ℝ)) (f := f) (b := (f : ℝ) ^ 2 - e ^ 2) (C := cos x ^ 2)
      (ℓ := ℓ) (by linarith) hfR (by linarith) hh0 hhsq hC0 hg hgpos hHsq hH0 hℓ h2ℓ hkey
  rcases le_total ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2) with hthin | hthick
  · 
    rw [min_eq_left hthin]
    apply fin _ (by positivity)
    · have : 2 * ((e : ℝ) ^ 2 / f) < e * f := by
        rw [← mul_div_assoc, div_lt_iff₀ hfR]; nlinarith
      linarith
    · have hp := thin_poly (e := (e : ℝ)) (f := f) (by linarith) (by linarith)
      have : (e : ℝ) ^ 4 * ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * cos x ^ 2
          ≤ (e : ℝ) ^ 4 * ((f : ℝ) ^ 2 - e ^ 2) ^ 2 :=
        mul_le_of_le_one_right (by positivity) hC1
      linarith
  · 
    rw [min_eq_right hthick]
    obtain ⟨k, hk⟩ : ∃ k, e + k = f := ⟨f - e, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have hdiv := two_mul_le_sq hcop hk hk2 hdvd
    have hkR : (f : ℝ) = e + k := by exact_mod_cast hk.symm
    have hdivR : 2 * ((f : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hdiv
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hek : (e : ℝ) = f - k := by linarith
    have hbk : (f : ℝ) ^ 2 - e ^ 2 = k * (2 * f - k) := by rw [hek]; ring
    have h52 : 5 * (k : ℝ) ≤ 2 * f := by
      apply thick_k_bound (by linarith) (by linarith)
      rw [← hbk, ← hek]; linarith
    apply fin _ hb0
    · have q1 : (k : ℝ) * (8 / 5 * f) ≤ k * (2 * f - k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have q2 : 2 * (8 / 5 * (f : ℝ)) ≤ (k : ℝ) * (8 / 5 * f) :=
        mul_le_mul_of_nonneg_right hk2R (by positivity)
      have : 3 * (f : ℝ) < (f : ℝ) ^ 2 - e ^ 2 := by rw [hbk]; linarith
      have he2 : (e : ℝ) ^ 2 < f ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
      have : (e : ℝ) ^ 2 / f < f := by
        rw [div_lt_iff₀ hfR]; have := sq (f : ℝ); linarith
      linarith
    · have hp := thick_poly (f := (f : ℝ)) (k := k) hek hbk hk2R hdivR h52
      have : (e : ℝ) ^ 4 * ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * cos x ^ 2
          ≤ (e : ℝ) ^ 4 * ((f : ℝ) ^ 2 - e ^ 2) ^ 2 :=
        mul_le_of_le_one_right (by positivity) hC1
      have hb4 : ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * ((f : ℝ) ^ 2 - e ^ 2) ^ 2
          = ((f : ℝ) ^ 2 - e ^ 2) ^ 4 := by ring
      linarith

theorem family_witnesses :
    (Nat.Coprime 4 7 ∧ 2 ≤ 4 ∧ 4 + 2 ≤ 7 ∧ (7 + 1) ∣ 4 ^ 2) ∧
    (Nat.Coprime 3 8 ∧ 2 ≤ 3 ∧ 3 + 2 ≤ 8 ∧ (8 + 1) ∣ 3 ^ 2) ∧
    (Nat.Coprime 12 17 ∧ 2 ≤ 12 ∧ 12 + 2 ≤ 17 ∧ (17 + 1) ∣ 12 ^ 2 ∧ 17 ^ 2 - 12 ^ 2 < 12 * 17) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

theorem two_mul_le_sq_needs_coprime :
    (8 + 1) ∣ 6 ^ 2 ∧ 6 + 2 = 8 ∧ ¬ (2 * (8 + 1) ≤ (2 + 1) ^ 2) ∧ ¬ Nat.Coprime 6 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Erdos634.Draft.NearBase
end PackMod_02_02

section PackMod_02_03
namespace Tiling44

abbrev Z15 := Int × Int

abbrev Pt := Int × Int × Int × Int   

def zmul (u v : Z15) : Z15 := (u.1*v.1 + 15*u.2*v.2, u.1*v.2 + u.2*v.1)
def zsub (u v : Z15) : Z15 := (u.1 - v.1, u.2 - v.2)
def zadd (u v : Z15) : Z15 := (u.1 + v.1, u.2 + v.2)

def znonneg (z : Z15) : Bool :=
  if 0 <= z.1 then
    if 0 <= z.2 then true else 15*z.2*z.2 <= z.1*z.1
  else
    if z.2 < 0 then false else z.1*z.1 <= 15*z.2*z.2
def znonpos (z : Z15) : Bool := znonneg (-z.1, -z.2)
def zpos (z : Z15) : Bool := !(znonpos z)

def px (p : Pt) : Z15 := (p.1, p.2.1)
def py (p : Pt) : Z15 := (p.2.2.1, p.2.2.2)

def cross (o a b : Pt) : Z15 :=
  zsub (zmul (zsub (px a) (px o)) (zsub (py b) (py o)))
       (zmul (zsub (py a) (py o)) (zsub (px b) (px o)))

def dist2 (p q : Pt) : Z15 :=
  zadd (zmul (zsub (px q) (px p)) (zsub (px q) (px p)))
       (zmul (zsub (py q) (py p)) (zsub (py q) (py p)))

abbrev Tri := Pt × Pt × Pt
def t1 (t : Tri) : Pt := t.1
def t2 (t : Tri) : Pt := t.2.1
def t3 (t : Tri) : Pt := t.2.2

def congOK (t : Tri) : Bool :=
  let d1 := dist2 (t1 t) (t2 t); let d2 := dist2 (t2 t) (t3 t); let d3 := dist2 (t3 t) (t1 t)
  let s : List Z15 := [d1, d2, d3]
  (s.contains ((256:Int),(0:Int)) && s.contains ((576:Int),(0:Int)) && s.contains ((1024:Int),(0:Int)))
  && d1.2 == 0 && d2.2 == 0 && d3.2 == 0
  && (d1.1 + d2.1 + d3.1 == 256 + 576 + 1024)

def target : Tri := ((0,0,0,0), (176,0,0,0), (88,0,0,24))

def insideOK (t : Tri) : Bool :=
  zpos (cross (t1 t) (t2 t) (t3 t)) &&
  [t1 t, t2 t, t3 t].all (fun v =>
    znonneg (cross (t1 target) (t2 target) v) &&
    znonneg (cross (t2 target) (t3 target) v) &&
    znonneg (cross (t3 target) (t1 target) v))

def sepBy (P Q : Pt) (A B : Tri) : Bool :=
  let sA := [t1 A, t2 A, t3 A].map (fun v => cross P Q v)
  let sB := [t1 B, t2 B, t3 B].map (fun v => cross P Q v)
  (sA.all znonneg && sB.all znonpos) || (sA.all znonpos && sB.all znonneg)

def edgeOf (t : Tri) (e : Nat) : Pt × Pt :=
  if e == 0 then (t1 t, t2 t) else if e == 1 then (t2 t, t3 t) else (t3 t, t1 t)

def area2 (t : Tri) : Z15 := cross (t1 t) (t2 t) (t3 t)

def tiles : List Tri := [
  ((0,0,0,0), (16,0,0,0), (22,0,0,6)),
  ((16,0,0,0), (32,0,0,0), (38,0,0,6)),
  ((16,0,0,0), (38,0,0,6), (22,0,0,6)),
  ((32,0,0,0), (48,0,0,0), (54,0,0,6)),
  ((32,0,0,0), (54,0,0,6), (38,0,0,6)),
  ((48,0,0,0), (64,0,0,0), (70,0,0,6)),
  ((48,0,0,0), (70,0,0,6), (54,0,0,6)),
  ((64,0,0,0), (96,0,0,0), (85,0,0,3)),
  ((64,0,0,0), (78,0,0,2), (72,0,0,8)),
  ((96,0,0,0), (128,0,0,0), (117,0,0,3)),
  ((96,0,0,0), (117,0,0,3), (85,0,0,3)),
  ((128,0,0,0), (160,0,0,0), (149,0,0,3)),
  ((128,0,0,0), (149,0,0,3), (117,0,0,3)),
  ((160,0,0,0), (176,0,0,0), (154,0,0,6)),
  ((160,0,0,0), (154,0,0,6), (138,0,0,6)),
  ((78,0,0,2), (92,0,0,4), (86,0,0,10)),
  ((78,0,0,2), (86,0,0,10), (72,0,0,8)),
  ((85,0,0,3), (117,0,0,3), (106,0,0,6)),
  ((117,0,0,3), (149,0,0,3), (138,0,0,6)),
  ((117,0,0,3), (138,0,0,6), (106,0,0,6)),
  ((92,0,0,4), (106,0,0,6), (100,0,0,12)),
  ((92,0,0,4), (100,0,0,12), (86,0,0,10)),
  ((22,0,0,6), (38,0,0,6), (44,0,0,12)),
  ((38,0,0,6), (54,0,0,6), (60,0,0,12)),
  ((38,0,0,6), (60,0,0,12), (44,0,0,12)),
  ((54,0,0,6), (70,0,0,6), (76,0,0,12)),
  ((54,0,0,6), (76,0,0,12), (60,0,0,12)),
  ((106,0,0,6), (122,0,0,6), (100,0,0,12)),
  ((122,0,0,6), (154,0,0,6), (143,0,0,9)),
  ((122,0,0,6), (143,0,0,9), (111,0,0,9)),
  ((72,0,0,8), (86,0,0,10), (80,0,0,16)),
  ((111,0,0,9), (143,0,0,9), (132,0,0,12)),
  ((111,0,0,9), (132,0,0,12), (100,0,0,12)),
  ((86,0,0,10), (100,0,0,12), (94,0,0,18)),
  ((86,0,0,10), (94,0,0,18), (80,0,0,16)),
  ((44,0,0,12), (60,0,0,12), (66,0,0,18)),
  ((60,0,0,12), (76,0,0,12), (82,0,0,18)),
  ((60,0,0,12), (82,0,0,18), (66,0,0,18)),
  ((100,0,0,12), (116,0,0,12), (94,0,0,18)),
  ((116,0,0,12), (132,0,0,12), (110,0,0,18)),
  ((116,0,0,12), (110,0,0,18), (94,0,0,18)),
  ((80,0,0,16), (94,0,0,18), (88,0,0,24)),
  ((66,0,0,18), (82,0,0,18), (88,0,0,24)),
  ((94,0,0,18), (110,0,0,18), (88,0,0,24))
]

def wit : List (Bool × Nat) := [
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,0), (true,1), (true,0), (true,1), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,1), (true,0), (true,1),
  (true,0), (true,0), (true,0), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,1), (true,1), (true,1), (true,0), (true,1), (true,0), (true,0),
  (true,0), (true,1), (true,0), (true,0), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,0), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,1), (true,0), (false,2), (true,0), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (false,2), (true,0), (true,0), (true,0), (true,0), (true,0), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,0), (true,0), (true,0), (true,1), (true,0), (true,0), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,1), (true,1), (true,0), (true,0), (true,0), (true,1), (true,1), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,1), (true,0), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,1),
  (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1),
  (true,1), (true,2), (true,1), (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,0), (true,0), (true,0), (false,0),
  (false,0), (true,1), (true,0), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1),
  (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,2), (true,2), (true,1),
  (false,2), (false,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,2), (true,0), (true,0), (true,0), (true,1), (true,1), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,1), (true,0), (true,1), (true,2), (true,1), (true,1), (true,1), (true,1), (true,2),
  (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,1), (true,1), (true,1), (false,1), (true,1), (true,0), (true,0),
  (true,0), (true,1), (true,0), (true,0), (true,0), (true,1), (true,1), (true,1), (true,1), (true,0),
  (true,0), (true,0), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (false,0), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,1), (true,1), (true,2), (true,2), (true,1), (false,0), (false,0), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,0), (true,1), (true,2),
  (true,1), (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1),
  (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,0), (true,0),
  (true,0), (true,1), (true,0), (true,0), (true,1), (true,1), (true,1), (true,1), (true,1), (false,0),
  (true,0), (false,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,1), (true,0), (true,1), (true,0),
  (true,0), (true,0), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,1), (true,0), (true,0), (true,0), (false,2), (true,0), (true,0), (false,2),
  (false,2), (true,1), (true,1), (true,1), (true,1), (true,0), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,2), (true,1), (true,1), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,1), (true,1), (true,1), (true,2), (true,2), (true,1), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,0), (true,1), (true,1), (true,2),
  (true,2), (true,2), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2),
  (false,0), (false,0), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,2), (true,2),
  (true,1), (true,2), (false,1), (false,0), (true,0), (true,0), (true,0), (true,1), (true,1), (false,0),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1),
  (true,1), (true,1), (true,1), (true,2), (true,1), (true,0), (true,0), (true,0), (false,2), (true,1),
  (true,1), (true,1), (true,1), (true,2), (true,2), (true,1), (true,2), (true,2), (true,2), (true,2),
  (false,0), (true,1), (true,1), (true,2), (true,1), (true,1)
]

def pairSep (A B : Tri) (w : Bool × Nat) : Bool :=
  let pq := edgeOf (if w.1 then A else B) w.2
  sepBy pq.1 pq.2 A B

def checkPairs : List Tri → List (Bool × Nat) → Bool
  | [], ws => ws.isEmpty
  | t :: rest, ws =>
      let n := rest.length
      let (wsHead, wsTail) := (ws.take n, ws.drop n)
      wsHead.length == n
      && (List.zip rest wsHead).all (fun (u, w) => pairSep t u w)
      && checkPairs rest wsTail

def zsum (l : List Z15) : Z15 := l.foldl zadd ((0:Int),(0:Int))

def checkAll : Bool :=
  tiles.length == 44
  && tiles.all congOK
  && tiles.all insideOK
  && checkPairs tiles wit
  && zsum (tiles.map area2) == area2 target

set_option maxRecDepth 8192 in
theorem tiling44_certificate : checkAll = true := by decide

end Tiling44
end PackMod_02_03

section PackMod_02_04
namespace Erdos634.LemmaSEvenT

section
variable {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]

noncomputable def Phi5 (c1 c2 c3 z : ℂ) (w y y' V : R) (u : R) : ℂ :=
  (if u = 2 * w then c1 else 0) + (if u = w then -z * c1 else 0) + (if u = y then c2 else 0) +
    (if u = y' then -z * c2 else 0) + (if u = V then c3 else 0)

theorem nek {w a b c : R} (hw : IsUnit w) (hc : IsUnit c) (h : a - b = c * w) : a ≠ b := by
  intro hab; rw [hab, sub_self] at h; exact (hc.mul hw).ne_zero h.symm

theorem small_units (u2 : IsUnit (2 : R)) (u3 : IsUnit (3 : R)) (u5 : IsUnit (5 : R)) :
    IsUnit (4 : R) ∧ IsUnit (6 : R) ∧ IsUnit (8 : R) ∧ IsUnit (9 : R) ∧ IsUnit (10 : R) ∧
      IsUnit (12 : R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := u2.mul u2; norm_num at this; exact this
  · have := u2.mul u3; norm_num at this; exact this
  · have := (u2.mul u2).mul u2; norm_num at this; exact this
  · have := u3.mul u3; norm_num at this; exact this
  · have := u2.mul u5; norm_num at this; exact this
  · have := (u2.mul u2).mul u3; norm_num at this; exact this

end

section
variable {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]

set_option maxHeartbeats 4000000 in

theorem key1 {w y y' V : R} {c1 c2 c3 z s : ℂ} (u2 : IsUnit (2 : R)) (u3 : IsUnit (3 : R))
    (u5 : IsUnit (5 : R)) (hrel : 2 * w + y + 2 * V = 0) (hy' : 2 * y' = y) (hw : IsUnit w)
    (hz : z ≠ 0)
    (hsym : ∀ u, IsUnit u → Phi5 c1 c2 c3 z w y y' V u = s * Phi5 c1 c2 c3 z w y y' V (-u))
    (hne1 : y ≠ 2 * w) (hne2 : y ≠ -(2 * w)) : c1 = 0 := by
  obtain ⟨k4, k6, k8, k9, k10, k12⟩ := small_units u2 u3 u5
  have k2 := u2; have k3 := u3; have k5 := u5
  by_cases hA : y = 4 * w
  · subst hA
    obtain rfl : y' = 2 * w := u2.mul_left_cancel (by rw [hy']; ring)
    obtain rfl : V = -3 * w := u2.mul_left_cancel (by linear_combination hrel)
    have E := hsym w hw
    simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E
    have h : z * c1 = 0 := by linear_combination -E
    exact (mul_eq_zero.1 h).resolve_left hz
  by_cases hC : y = -4 * w
  · subst hC
    obtain rfl : y' = -2 * w := u2.mul_left_cancel (by rw [hy']; ring)
    obtain rfl : V = 1 * w := u2.mul_left_cancel (by linear_combination hrel)
    have E1 := hsym (2 * w) (u2.mul hw)
    have E2 := hsym (-4 * w) (k4.neg.mul hw)
    simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E1 E2
    linear_combination E1 - s * z * E2
  by_cases hB : y = -6 * w
  · subst hB
    obtain rfl : y' = -3 * w := u2.mul_left_cancel (by rw [hy']; ring)
    obtain rfl : V = 2 * w := u2.mul_left_cancel (by linear_combination hrel)
    by_cases h7 : (7 : R) = 0
    · have h76 : w = -6 * w := by linear_combination w * h7
      have E1 := hsym w hw
      have E2 := hsym (-3 * w) (k3.neg.mul hw)
      simp only [Phi5, if_pos h76] at E1
      simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E1 E2
      have h2 : z * c2 = 0 := by linear_combination -E2
      have hc2 : c2 = 0 := (mul_eq_zero.1 h2).resolve_left hz
      have h1 : z * c1 = 0 := by linear_combination -E1 + hc2
      exact (mul_eq_zero.1 h1).resolve_left hz
    · have h76 : ¬ (w = -6 * w) := by
        intro h
        apply h7
        have h' : (7 : R) * w = 0 := by linear_combination h
        obtain ⟨uw, rfl⟩ := hw
        have := congrArg (· * ((uw⁻¹ : Rˣ) : R)) h'
        simpa [mul_assoc] using this
      have E1 := hsym w hw
      simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E1
      have h1 : z * c1 = 0 := by linear_combination -E1
      exact (mul_eq_zero.1 h1).resolve_left hz
  · 
    have h1 : ¬ (2 * w = y) := fun h => hne1 h.symm
    have h2 : ¬ (2 * w = y') := fun h => hA (by rw [← hy', ← h]; ring)
    have h3 : ¬ (2 * w = V) := fun h => hB (by linear_combination hrel + 2 * h)
    have h4 : ¬ (-(2 * w) = y) := fun h => hne2 h.symm
    have h5 : ¬ (-(2 * w) = y') := fun h => hC (by rw [← hy', ← h]; ring)
    have h6 : ¬ (-(2 * w) = V) := fun h => hne1 (by linear_combination hrel + 2 * h)
    have E := hsym (2 * w) (u2.mul hw)
    simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E
    linear_combination E

theorem Phi5_swap (c1 c2 c3 z : ℂ) (w y y' V : R) (hy' : 2 * y' = y) (u : R) :
    Phi5 c2 c1 c3 z y' (2 * w) w V u = Phi5 c1 c2 c3 z w y y' V u := by
  unfold Phi5; rw [hy']; ring

set_option maxHeartbeats 4000000 in

theorem theoremT {w y y' V : R} {c1 c2 c3 z s : ℂ} (u2 : IsUnit (2 : R)) (u3 : IsUnit (3 : R))
    (u5 : IsUnit (5 : R)) (hrel : 2 * w + y + 2 * V = 0) (hy' : 2 * y' = y) (hz : z ≠ 0)
    (hc1 : c1 ≠ 0 → IsUnit w) (hc2 : c2 ≠ 0 → IsUnit y') (hc3 : c3 ≠ 0 → IsUnit V)
    (hsym : ∀ u, IsUnit u → Phi5 c1 c2 c3 z w y y' V u = s * Phi5 c1 c2 c3 z w y y' V (-u)) :
    c3 = 0 ∧ ((c1 = 0 ∧ c2 = 0) ∨ (y = 2 * w ∧ c1 + c2 = 0) ∨ (y = -(2 * w) ∧ c1 = s * c2)) := by
  obtain ⟨k4, k6, k8, k9, k10, k12⟩ := small_units u2 u3 u5
  have k2 := u2; have k3 := u3; have k5 := u5
  have K1 : c1 ≠ 0 → y = 2 * w ∨ y = -(2 * w) := by
    intro h
    by_contra hc
    push Not at hc
    exact h (key1 u2 u3 u5 hrel hy' (hc1 h) hz hsym hc.1 hc.2)
  have K2 : c2 ≠ 0 → y = 2 * w ∨ y = -(2 * w) := by
    intro h
    by_contra hc
    push Not at hc
    apply h
    refine key1 (c2 := c1) (y := 2 * w) (y' := w) (V := V) (s := s) u2 u3 u5
      (by rw [← hy'] at hrel; linear_combination hrel) rfl (hc2 h) hz
      (fun u hu => by rw [Phi5_swap _ _ _ _ _ _ _ _ hy', Phi5_swap _ _ _ _ _ _ _ _ hy']; exact hsym u hu)
      (fun h' => hc.1 (by rw [← hy']; linear_combination -h'))
      (fun h' => hc.2 (by rw [← hy']; linear_combination h'))
  by_cases h12 : c1 = 0 ∧ c2 = 0
  · refine ⟨?_, Or.inl h12⟩
    by_contra h3
    have hw := hc3 h3
    have E := hsym V hw
    obtain ⟨rfl, rfl⟩ := h12
    simp only [Phi5, mul_zero, neg_zero, ite_self, zero_add] at E
    simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E
    exact h3 (by linear_combination E)
  · have hcase : y = 2 * w ∨ y = -(2 * w) := by
      by_cases h1 : c1 = 0
      · exact K2 (fun h2 => h12 ⟨h1, h2⟩)
      · exact K1 h1
    have hw : IsUnit w := by
      by_cases h1 : c1 = 0
      · have hy := hc2 (fun h2 => h12 ⟨h1, h2⟩)
        rcases hcase with h | h
        · have : y' = w := u2.mul_left_cancel (by rw [hy', h])
          rw [← this]; exact hy
        · have : y' = -w := u2.mul_left_cancel (by rw [hy', h]; ring)
          have := hy.neg; rw [‹y' = -w›, neg_neg] at this; exact this
      · exact hc1 h1
    rcases hcase with rfl | rfl
    · obtain rfl : y' = 1 * w := u2.mul_left_cancel (by rw [hy']; ring)
      obtain rfl : V = -2 * w := u2.mul_left_cancel (by linear_combination hrel)
      have E1 := hsym w hw
      have E2 := hsym (-2 * w) (k2.neg.mul hw)
      simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E1 E2
      have hsum : c1 + c2 = 0 := by
        have : z * (c1 + c2) = 0 := by linear_combination -E1
        exact (mul_eq_zero.1 this).resolve_left hz
      exact ⟨by linear_combination E2 + s * hsum, Or.inr (Or.inl ⟨rfl, hsum⟩)⟩
    · obtain rfl : y' = -w := u2.mul_left_cancel (by rw [hy']; ring)
      obtain rfl : V = 0 := u2.mul_left_cancel (by linear_combination hrel)
      have h3 : c3 = 0 := by
        by_contra h; exact not_isUnit_zero (hc3 h)
      have E := hsym (2 * w) (u2.mul hw)
      subst h3
      simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [Phi5, if_pos, if_neg, ↓reduceIte] at E
      exact ⟨rfl, Or.inr (Or.inr ⟨rfl, by linear_combination E⟩)⟩

end

theorem Phi5_P2_even {R : Type*} [CommRing R] [DecidableEq R] (c z : ℂ) (w : R) (u : R) :
    Phi5 c c 0 z w (-(2 * w)) (-w) 0 u = Phi5 c c 0 z w (-(2 * w)) (-w) 0 (-u) := by
  have e1 : (-u = 2 * w) ↔ (u = -(2 * w)) := neg_eq_iff_eq_neg
  have e2 : (-u = w) ↔ (u = -w) := neg_eq_iff_eq_neg
  have e3 : (-u = -(2 * w)) ↔ (u = 2 * w) := neg_inj
  have e4 : (-u = -w) ↔ (u = w) := neg_inj
  unfold Phi5
  simp only [e1, e2, e3, e4, mul_zero, ite_self, add_zero]
  split_ifs <;> ring

instance fact17 : Fact (1 < 7) := ⟨by norm_num⟩

theorem witness_T_P2 : (0 : ℂ) = 0 ∧ (((1 : ℂ) = 0 ∧ (1 : ℂ) = 0) ∨
    ((-(2 * 4) : ZMod 7) = 2 * 4 ∧ (1 : ℂ) + 1 = 0) ∨ ((-(2 * 4) : ZMod 7) = -(2 * 4) ∧ (1 : ℂ) = 1 * 1)) :=
  theoremT (R := ZMod 7) (w := 4) (y := -(2 * 4)) (y' := -4) (V := 0) (by decide) (by decide) (by decide) (by decide)
    (by ring) one_ne_zero (fun _ => by decide) (fun _ => by decide) (fun h => absurd rfl h)
    (fun u _ => by rw [one_mul]; exact Phi5_P2_even 1 1 4 u)

theorem witness_T_P1 : (0 : ℂ) = 0 ∧ (((1 : ℂ) = 0 ∧ (-1 : ℂ) = 0) ∨
    ((2 * 4 : ZMod 7) = 2 * 4 ∧ (1 : ℂ) + -1 = 0) ∨ ((2 * 4 : ZMod 7) = -(2 * 4) ∧ (1 : ℂ) = 1 * -1)) :=
  theoremT (R := ZMod 7) (w := 4) (y' := 4) (V := -(4 * 2)) (by decide) (by decide) (by decide) (by decide)
    (by ring) one_ne_zero (fun _ => by decide) (fun _ => by decide) (fun h => absurd rfl h)
    (fun u _ => by
      simp only [Phi5]
      split_ifs <;> ring)

end Erdos634.LemmaSEvenT
end PackMod_02_04

section PackMod_02_05
open scoped BigOperators

namespace Erdos634.LemmaS

def saw (t : ℚ) : ℚ := if Int.fract t = 0 then 0 else Int.fract t - 1 / 2

def relSpace (n : ℕ) (a : Fin 3 → ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  ⨅ (k : ℕ) (_ : k.Coprime n),
    LinearMap.ker (∑ i, saw ((k * a i : ℕ) / (n : ℚ)) •
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) i)

def trivSpace (n : ℕ) (a : Fin 3 → ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ ({v | ∃ i j, i ≠ j ∧ a i = a j ∧ v = Pi.single i 1 - Pi.single j 1} ∪
                    {v | ∃ i, 2 * a i = n ∧ v = Pi.single i 1})

theorem mem_relSpace {n : ℕ} {a : Fin 3 → ℕ} {e : Fin 3 → ℚ} :
    e ∈ relSpace n a ↔ ∀ k : ℕ, k.Coprime n → ∑ i, saw ((k * a i : ℕ) / (n : ℚ)) * e i = 0 := by
  simp [relSpace, Submodule.mem_iInf, LinearMap.mem_ker]

def sawZ (n m : ℕ) : ℤ := if (HMod.hMod (m) (n)) == 0 then 0 else 2 * (((HMod.hMod (m) (n)) : ℕ) : ℤ) - n

theorem saw_eq {n : ℕ} (hn : 0 < n) (m : ℕ) :
    saw ((m : ℕ) / (n : ℚ)) = (sawZ n m : ℚ) / (2 * n) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold saw sawZ
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  by_cases h : (HMod.hMod (m) (n)) = 0
  · simp [h]
  · have h' : (((HMod.hMod (m) (n)) : ℕ) : ℚ) / n ≠ 0 := div_ne_zero (by exact_mod_cast h) hn'
    rw [if_neg h']
    simp only [beq_iff_eq, h, if_false]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    field_simp

theorem sawZ_mod (n k a : ℕ) : sawZ n (k * a) = sawZ n (((HMod.hMod (k) (n))) * a) := by
  unfold sawZ
  rw [Nat.mul_mod k a n, Nat.mul_mod ((HMod.hMod (k) (n))) a n, Nat.mod_mod]

theorem mem_relSpace_Z {n : ℕ} (hn : 0 < n) {a : Fin 3 → ℕ} {e : Fin 3 → ℚ} :
    e ∈ relSpace n a ↔ ∀ k : ℕ, k.Coprime n →
      (sawZ n (k * a 0) : ℚ) * e 0 + (sawZ n (k * a 1) : ℚ) * e 1 + (sawZ n (k * a 2) : ℚ) * e 2 = 0 := by
  rw [mem_relSpace]
  have h2n : (2 * n : ℚ) ≠ 0 := by positivity
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [Fin.sum_univ_three, saw_eq hn, saw_eq hn, saw_eq hn]
  constructor
  · intro h
    have := congrArg (· * (2 * n : ℚ)) h
    simp only [zero_mul] at this
    rw [← this]; field_simp
  · intro h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      ← add_div, h, zero_div]

theorem sawZ_half {n a k : ℕ} (h : 2 * a = n) (hk : k.Coprime n) : sawZ n (k * a) = 0 := by
  have hodd : (HMod.hMod (k) (2)) = 1 := by
    by_contra hc
    have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ Nat.gcd k n := Nat.dvd_gcd h2k ⟨a, h.symm⟩
    rw [hk] at this
    omega
  unfold sawZ
  by_cases ha : a = 0
  · subst ha; simp
  have hk' : k * a = (k / 2) * n + a := by
    rw [← h]
    have := Nat.div_add_mod k 2
    calc k * a = (2 * (k / 2) + (HMod.hMod (k) (2))) * a := by rw [this]
      _ = (k / 2) * (2 * a) + a := by rw [hodd]; ring
  have hmod : (HMod.hMod (k * a) (n)) = a := by
    rw [hk', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [beq_iff_eq, ha, if_false]
  rw [← h]; push_cast; ring

theorem trivSpace_le (n : ℕ) (a : Fin 3 → ℕ) : trivSpace n a ≤ relSpace n a := by
  unfold trivSpace
  rw [Submodule.span_le]
  rintro v (⟨i, j, hij, haij, rfl⟩ | ⟨i, hi, rfl⟩)
  · rw [SetLike.mem_coe, mem_relSpace]
    intro k _
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, haij]
  · rw [SetLike.mem_coe, mem_relSpace]
    intro k hk
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [saw]
    · rw [saw_eq hn, sawZ_half hi hk]; simp

theorem two_by_two {u0 u1 v0 v1 x y : ℚ} (h1 : u0 * x + v0 * y = 0) (h2 : u1 * x + v1 * y = 0)
    (hd : u0 * v1 - u1 * v0 ≠ 0) : x = 0 ∧ y = 0 := by
  constructor
  · have : (u0 * v1 - u1 * v0) * x = 0 := by linear_combination v1 * h1 - v0 * h2
    exact (mul_eq_zero.mp this).resolve_left hd
  · have : (u0 * v1 - u1 * v0) * y = 0 := by linear_combination u0 * h2 - u1 * h1
    exact (mul_eq_zero.mp this).resolve_left hd

def det3 (p0 q0 r0 p1 q1 r1 p2 q2 r2 : ℤ) : ℤ :=
  p0 * (q1 * r2 - r1 * q2) - q0 * (p1 * r2 - r1 * p2) + r0 * (p1 * q2 - q1 * p2)

theorem three_by_three {p0 q0 r0 p1 q1 r1 p2 q2 r2 : ℤ} {x y z : ℚ}
    (h0 : (p0 : ℚ) * x + q0 * y + r0 * z = 0) (h1 : (p1 : ℚ) * x + q1 * y + r1 * z = 0)
    (h2 : (p2 : ℚ) * x + q2 * y + r2 * z = 0) (hd : det3 p0 q0 r0 p1 q1 r1 p2 q2 r2 ≠ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hd' : ((det3 p0 q0 r0 p1 q1 r1 p2 q2 r2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd
  unfold det3 at hd'
  push_cast at hd'
  refine ⟨?_, ?_, ?_⟩
  · have : ((p0 : ℚ) * (q1 * r2 - r1 * q2) - q0 * (p1 * r2 - r1 * p2) + r0 * (p1 * q2 - q1 * p2)) * x
        = 0 := by
      linear_combination (↑q1 * ↑r2 - ↑r1 * ↑q2) * h0 - (↑q0 * ↑r2 - ↑r0 * ↑q2) * h1
        + (↑q0 * ↑r1 - ↑r0 * ↑q1) * h2
    exact (mul_eq_zero.mp this).resolve_left hd'
  · have : ((p0 : ℚ) * (q1 * r2 - r1 * q2) - q0 * (p1 * r2 - r1 * p2) + r0 * (p1 * q2 - q1 * p2)) * y
        = 0 := by
      linear_combination -(↑p1 * ↑r2 - ↑r1 * ↑p2) * h0 + (↑p0 * ↑r2 - ↑r0 * ↑p2) * h1
        - (↑p0 * ↑r1 - ↑r0 * ↑p1) * h2
    exact (mul_eq_zero.mp this).resolve_left hd'
  · have : ((p0 : ℚ) * (q1 * r2 - r1 * q2) - q0 * (p1 * r2 - r1 * p2) + r0 * (p1 * q2 - q1 * p2)) * z
        = 0 := by
      linear_combination (↑p1 * ↑q2 - ↑q1 * ↑p2) * h0 - (↑p0 * ↑q2 - ↑q0 * ↑p2) * h1
        + (↑p0 * ↑q1 - ↑q0 * ↑p1) * h2
    exact (mul_eq_zero.mp this).resolve_left hd'

def unitsL (n : ℕ) : List ℕ := (List.range n).filter (fun k => Nat.gcd k n == 1)

theorem coprime_of_mem_unitsL {n k : ℕ} (h : k ∈ unitsL n) : k.Coprime n := by
  unfold unitsL at h
  rw [List.mem_filter] at h
  exact beq_iff_eq.mp h.2

def minor2 (n a b : ℕ) : Bool :=
  (unitsL n).any fun k => (unitsL n).any fun k' =>
    sawZ n (k * a) * sawZ n (k' * b) - sawZ n (k' * a) * sawZ n (k * b) != 0

def minor3 (n a b c : ℕ) : Bool :=
  (unitsL n).any fun k => (unitsL n).any fun k' => (unitsL n).any fun k'' =>
    det3 (sawZ n (k * a)) (sawZ n (k * b)) (sawZ n (k * c))
      (sawZ n (k' * a)) (sawZ n (k' * b)) (sawZ n (k' * c))
      (sawZ n (k'' * a)) (sawZ n (k'' * b)) (sawZ n (k'' * c)) != 0

def cert (n a0 a1 a2 : ℕ) : Bool :=
  if a0 = a1 then minor2 n a0 a2 else if a1 = a2 then minor2 n a0 a1
  else if a0 = a2 then minor2 n a0 a1 else if 2 * a0 = n then minor2 n a1 a2
  else if 2 * a1 = n then minor2 n a0 a2 else if 2 * a2 = n then minor2 n a0 a1
  else minor3 n a0 a1 a2

def allCert (n : ℕ) : Bool :=
  (List.range n).all fun a0 => (List.range n).all fun a1 =>
    if 1 ≤ a0 ∧ 1 ≤ a1 ∧ a0 + a1 < n ∧ Nat.gcd a0 (Nat.gcd a1 (n - a0 - a1)) = 1 then
      cert n a0 a1 (n - a0 - a1) else true

theorem minor2_sound {n a b : ℕ} (h : minor2 n a b = true) {x y : ℚ}
    (hrow : ∀ k : ℕ, k.Coprime n → (sawZ n (k * a) : ℚ) * x + (sawZ n (k * b) : ℚ) * y = 0) :
    x = 0 ∧ y = 0 := by
  unfold minor2 at h
  simp only [List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨k, hk, k', hk', hd⟩ := h
  refine two_by_two (hrow k (coprime_of_mem_unitsL hk)) (hrow k' (coprime_of_mem_unitsL hk')) ?_
  exact_mod_cast hd

theorem minor3_sound {n a b c : ℕ} (h : minor3 n a b c = true) {x y z : ℚ}
    (hrow : ∀ k : ℕ, k.Coprime n →
      (sawZ n (k * a) : ℚ) * x + (sawZ n (k * b) : ℚ) * y + (sawZ n (k * c) : ℚ) * z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  unfold minor3 at h
  simp only [List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨k, hk, k', hk', k'', hk'', hd⟩ := h
  exact three_by_three (hrow k (coprime_of_mem_unitsL hk)) (hrow k' (coprime_of_mem_unitsL hk'))
    (hrow k'' (coprime_of_mem_unitsL hk'')) hd

theorem pair_mem {n : ℕ} {a : Fin 3 → ℕ} {i j : Fin 3} (hij : i ≠ j) (h : a i = a j) (t : ℚ) :
    t • (Pi.single i 1 - Pi.single j 1 : Fin 3 → ℚ) ∈ trivSpace n a :=
  Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, j, hij, h, rfl⟩))

theorem half_mem {n : ℕ} {a : Fin 3 → ℕ} {i : Fin 3} (h : 2 * a i = n) (t : ℚ) :
    t • (Pi.single i 1 : Fin 3 → ℚ) ∈ trivSpace n a :=
  Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, h, rfl⟩))

theorem cert_sound {n : ℕ} (hn : 0 < n) {a : Fin 3 → ℕ} (hc : cert n (a 0) (a 1) (a 2) = true)
    {e : Fin 3 → ℚ} (he : e ∈ relSpace n a) : e ∈ trivSpace n a := by
  rw [mem_relSpace_Z hn] at he
  unfold cert at hc
  split_ifs at hc with h01 h12 h02 h0 h1 h2
  · obtain ⟨hx, hy⟩ := minor2_sound hc (x := e 0 + e 1) (y := e 2) fun k hk => by
      have := he k hk; rw [← h01] at this; linear_combination this
    have : e = e 0 • (Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp <;> linarith
    rw [this]; exact pair_mem (by decide) h01 _
  · obtain ⟨hx, hy⟩ := minor2_sound hc (x := e 0) (y := e 1 + e 2) fun k hk => by
      have := he k hk; rw [← h12] at this; linear_combination this
    have : e = e 1 • (Pi.single 1 1 - Pi.single 2 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp <;> linarith
    rw [this]; exact pair_mem (by decide) h12 _
  · obtain ⟨hx, hy⟩ := minor2_sound hc (x := e 0 + e 2) (y := e 1) fun k hk => by
      have := he k hk; rw [← h02] at this; linear_combination this
    have : e = e 0 • (Pi.single 0 1 - Pi.single 2 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp <;> linarith
    rw [this]; exact pair_mem (by decide) h02 _
  · obtain ⟨hx, hy⟩ := minor2_sound hc (x := e 1) (y := e 2) fun k hk => by
      have := he k hk; rw [sawZ_half h0 hk] at this; linear_combination this
    have : e = e 0 • (Pi.single 0 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp [hx, hy]
    rw [this]; exact half_mem h0 _
  · obtain ⟨hx, hy⟩ := minor2_sound hc (x := e 0) (y := e 2) fun k hk => by
      have := he k hk; rw [sawZ_half h1 hk] at this; linear_combination this
    have : e = e 1 • (Pi.single 1 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp [hx, hy]
    rw [this]; exact half_mem h1 _
  · obtain ⟨hx, hy⟩ := minor2_sound hc (x := e 0) (y := e 1) fun k hk => by
      have := he k hk; rw [sawZ_half h2 hk] at this; linear_combination this
    have : e = e 2 • (Pi.single 2 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp [hx, hy]
    rw [this]; exact half_mem h2 _
  · obtain ⟨hx, hy, hz⟩ := minor3_sound hc (x := e 0) (y := e 1) (z := e 2) fun k hk => he k hk
    have : e = 0 := by funext i; fin_cases i <;> simp [hx, hy, hz]
    rw [this]; exact Submodule.zero_mem _

theorem of_allCert {n : ℕ} (hA : allCert n = true) (a : Fin 3 → ℕ) (hpos : ∀ i, 0 < a i)
    (hsum : ∑ i, a i = n) (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    relSpace n a = trivSpace n a := by
  rw [Fin.sum_univ_three] at hsum
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  have hn : 0 < n := by omega
  have ha2 : a 2 = n - a 0 - a 1 := by omega
  unfold allCert at hA
  simp only [List.all_eq_true, List.mem_range] at hA
  have hc := hA (a 0) (by omega) (a 1) (by omega)
  rw [← ha2, if_pos ⟨h0, h1, by omega, hgcd⟩] at hc
  exact le_antisymm (fun e he => cert_sound hn hc he) (trivSpace_le n a)

theorem allCert_21 : allCert 21 = true := by decide +kernel
theorem allCert_28 : allCert 28 = true := by decide +kernel
theorem allCert_42 : allCert 42 = true := by decide +kernel
theorem allCert_66 : allCert 66 = true := by decide +kernel

theorem lemmaS_finite {n : ℕ} (hn : n = 21 ∨ n = 28 ∨ n = 42 ∨ n = 66) (a : Fin 3 → ℕ)
    (hpos : ∀ i, 0 < a i) (hsum : ∑ i, a i = n)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    relSpace n a = trivSpace n a := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact of_allCert allCert_21 a hpos hsum hgcd
  · exact of_allCert allCert_28 a hpos hsum hgcd
  · exact of_allCert allCert_42 a hpos hsum hgcd
  · exact of_allCert allCert_66 a hpos hsum hgcd

theorem lemmaS_finite_witness :
    relSpace 21 ![1, 2, 18] = trivSpace 21 ![1, 2, 18] :=
  lemmaS_finite (by decide) _ (by intro i; fin_cases i <;> decide)
    (by simp [Fin.sum_univ_three]) (by decide)

theorem negative_control_n10 : relSpace 10 ![1, 2, 7] ≠ trivSpace 10 ![1, 2, 7] := by
  intro hEq
  have hmem : (![1, -2, -1] : Fin 3 → ℚ) ∈ relSpace 10 ![1, 2, 7] := by
    rw [mem_relSpace_Z (by norm_num)]
    intro k hk
    have hr : Nat.gcd ((HMod.hMod (k) (10))) 10 = 1 := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [sawZ_mod 10 k 1, sawZ_mod 10 k 2, sawZ_mod 10 k 7]
    have hlt : (HMod.hMod (k) (10)) < 10 := Nat.mod_lt _ (by norm_num)
    generalize (HMod.hMod (k) (10)) = r at hr hlt
    interval_cases r <;> simp_all [sawZ] <;> norm_num
  have htriv : trivSpace 10 ![1, 2, 7] = ⊥ := by
    unfold trivSpace
    rw [Submodule.span_eq_bot]
    rintro v (⟨i, j, hij, h, -⟩ | ⟨i, h, -⟩)
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp_all
  rw [hEq, htriv, Submodule.mem_bot] at hmem
  have := congrFun hmem 0
  simp at this

end Erdos634.LemmaS
end PackMod_02_05

section PackMod_02_06
open scoped BigOperators

namespace Erdos634.Draft.LemmaCArith

lemma rat_prop (x : Fin 3 → ℝ) (hsum : x 0 + x 1 + x 2 = Real.pi)
    (hirr : ∃ i, ¬ ∃ r : ℚ, x i = (r : ℝ) * Real.pi)
    (g e : Fin 3 → ℤ)
    (hg : (g 0 : ℝ) * x 0 + g 1 * x 1 + g 2 * x 2 = 0)
    (he : (e 0 : ℝ) * x 0 + e 1 * x 1 + e 2 * x 2 = 0) (hne : e ≠ 0) :
    ∀ i j, g i * e j = g j * e i := by
  by_contra hcon
  have hw : ¬ (g 1 * e 2 - g 2 * e 1 = 0 ∧ g 2 * e 0 - g 0 * e 2 = 0 ∧
      g 0 * e 1 - g 1 * e 0 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hcon
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  obtain ⟨i0, hi0⟩ := hirr
  set w0 : ℤ := g 1 * e 2 - g 2 * e 1 with hw0
  set w1 : ℤ := g 2 * e 0 - g 0 * e 2 with hw1
  set w2 : ℤ := g 0 * e 1 - g 1 * e 0 with hw2
  have h01 : x 0 * (w1 : ℝ) = x 1 * w0 := by
    simp only [hw0, hw1]; push_cast
    linear_combination (g 2 : ℝ) * he - (e 2 : ℝ) * hg
  have h02 : x 0 * (w2 : ℝ) = x 2 * w0 := by
    simp only [hw0, hw2]; push_cast
    linear_combination (-(g 1 : ℝ)) * he + (e 1 : ℝ) * hg
  have h12 : x 1 * (w2 : ℝ) = x 2 * w1 := by
    simp only [hw1, hw2]; push_cast
    linear_combination (g 0 : ℝ) * he - (e 0 : ℝ) * hg
  have hS : ((w0 + w1 + w2 : ℤ) : ℝ) ≠ 0 := by
    intro hS0
    push_cast at hS0
    have a0 : (w0 : ℝ) * Real.pi = 0 := by
      have : x 0 * ((w0 : ℝ) + w1 + w2) = (w0 : ℝ) * Real.pi := by
        rw [← hsum]; linear_combination h01 + h02
      rw [← this, hS0]; ring
    have a1 : (w1 : ℝ) * Real.pi = 0 := by
      have : x 1 * ((w0 : ℝ) + w1 + w2) = (w1 : ℝ) * Real.pi := by
        rw [← hsum]; linear_combination (-1 : ℝ) * h01 + h12
      rw [← this, hS0]; ring
    have a2 : (w2 : ℝ) * Real.pi = 0 := by
      have : x 2 * ((w0 : ℝ) + w1 + w2) = (w2 : ℝ) * Real.pi := by
        rw [← hsum]; linear_combination (-1 : ℝ) * h02 - h12
      rw [← this, hS0]; ring
    have hpi := Real.pi_pos.ne'
    have b0 : (w0 : ℝ) = 0 := by
      rcases mul_eq_zero.mp a0 with h | h
      · exact h
      · exact absurd h hpi
    have b1 : (w1 : ℝ) = 0 := by
      rcases mul_eq_zero.mp a1 with h | h
      · exact h
      · exact absurd h hpi
    have b2 : (w2 : ℝ) = 0 := by
      rcases mul_eq_zero.mp a2 with h | h
      · exact h
      · exact absurd h hpi
    exact hw ⟨by exact_mod_cast b0, by exact_mod_cast b1, by exact_mod_cast b2⟩
  apply hi0
  have hSq : ((w0 + w1 + w2 : ℤ) : ℚ) ≠ 0 := by
    intro h; apply hS; have := congrArg (fun q : ℚ => (q : ℝ)) h; simpa using this
  have hx0 : x 0 * ((w0 : ℝ) + w1 + w2) = (w0 : ℝ) * Real.pi := by
    rw [← hsum]; linear_combination h01 + h02
  have hx1 : x 1 * ((w0 : ℝ) + w1 + w2) = (w1 : ℝ) * Real.pi := by
    rw [← hsum]; linear_combination (-1 : ℝ) * h01 + h12
  have hx2 : x 2 * ((w0 : ℝ) + w1 + w2) = (w2 : ℝ) * Real.pi := by
    rw [← hsum]; linear_combination (-1 : ℝ) * h02 - h12
  push_cast at hS
  fin_cases i0
  · refine ⟨(w0 : ℚ) / ((w0 : ℚ) + w1 + w2), ?_⟩
    push_cast; field_simp; linarith
  · refine ⟨(w1 : ℚ) / ((w0 : ℚ) + w1 + w2), ?_⟩
    push_cast; field_simp; linarith
  · refine ⟨(w2 : ℚ) / ((w0 : ℚ) + w1 + w2), ?_⟩
    push_cast; field_simp; linarith

theorem lemmaC_arith (x : Fin 3 → ℝ) (hpos : ∀ i, 0 < x i)
    (hsum : x 0 + x 1 + x 2 = Real.pi)
    (hirr : ∃ i, ¬ ∃ r : ℚ, x i = (r : ℝ) * Real.pi)
    (c : Fin 3 → ℕ) (hc3 : 3 ≤ c 0 + c 1 + c 2)
    (hc : (c 0 : ℝ) * x 0 + c 1 * x 1 + c 2 * x 2 = Real.pi)
    (hne : ¬ (c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1))
    {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℕ) (k : ι → ℕ)
    (hk : ∀ v ∈ s, k v = 1 ∨ k v = 2)
    (hf : ∀ v ∈ s, (f v 0 : ℝ) * x 0 + f v 1 * x 1 + f v 2 * x 2 = (k v : ℝ) * Real.pi)
    (N : ℕ) (hN : ∀ j, ∑ v ∈ s, f v j + c j = N) :
    ∃ d : Fin 3 → ℤ, (∀ j, (c j : ℤ) = 1 + d j) ∧ (∀ j, -1 ≤ d j ∧ d j ≤ 2) ∧
      (∃ j, d j = -1) ∧ (∃ j, 0 < d j) ∧ 0 ≤ d 0 + d 1 + d 2 ∧
      (d 0 : ℝ) * x 0 + d 1 * x 1 + d 2 * x 2 = 0 := by
  classical
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  set e : Fin 3 → ℤ := fun j => (c j : ℤ) - 1 with he_def
  have hex : (e 0 : ℝ) * x 0 + e 1 * x 1 + e 2 * x 2 = 0 := by
    simp only [he_def]; push_cast; linarith
  have hene : e ≠ 0 := by
    intro h
    apply hne
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [he_def, Pi.zero_apply] at h0 h1 h2
    omega
  set g : ι → Fin 3 → ℤ := fun v j => (f v j : ℤ) - k v with hg_def
  have hgx : ∀ v ∈ s, (g v 0 : ℝ) * x 0 + g v 1 * x 1 + g v 2 * x 2 = 0 := by
    intro v hv
    simp only [hg_def]; push_cast
    have := hf v hv
    linear_combination this - (k v : ℝ) * hsum
  have hp : ∀ v ∈ s, ∀ i j, g v i * e j = g v j * e i := fun v hv =>
    rat_prop x hsum hirr (g v) e (hgx v hv) hex hene
  
  obtain ⟨n, hnpos, hndvd, α, hnα⟩ : ∃ n : ℤ, 0 < n ∧ (∀ j, n ∣ e j) ∧
      ∃ α : Fin 3 → ℤ, n = α 0 * e 0 + α 1 * e 1 + α 2 * e 2 := by
    set m : ℤ := (Int.gcd (e 0) (e 1) : ℤ) with hm
    have hm0 : m ∣ e 0 := Int.gcd_dvd_left ..
    have hm1 : m ∣ e 1 := Int.gcd_dvd_right ..
    have hmB : m = e 0 * Int.gcdA (e 0) (e 1) + e 1 * Int.gcdB (e 0) (e 1) :=
      Int.gcd_eq_gcd_ab _ _
    set n : ℤ := (Int.gcd m (e 2) : ℤ) with hn
    have hnm : n ∣ m := Int.gcd_dvd_left ..
    have hn2 : n ∣ e 2 := Int.gcd_dvd_right ..
    have hnB : n = m * Int.gcdA m (e 2) + e 2 * Int.gcdB m (e 2) := Int.gcd_eq_gcd_ab _ _
    have hdv : ∀ j, n ∣ e j := by
      intro j; fin_cases j
      · exact hnm.trans hm0
      · exact hnm.trans hm1
      · exact hn2
    refine ⟨n, ?_, hdv, ![Int.gcdA (e 0) (e 1) * Int.gcdA m (e 2),
      Int.gcdB (e 0) (e 1) * Int.gcdA m (e 2), Int.gcdB m (e 2)], ?_⟩
    · have hn0 : n ≠ 0 := by
        intro h0
        apply hene
        funext j
        have := hdv j
        rw [h0, zero_dvd_iff] at this
        simpa using this
      exact lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn0)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hnB, hmB]; ring
  have hn0 : n ≠ 0 := hnpos.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  set d : Fin 3 → ℤ := fun j => e j / n with hd_def
  have hed : ∀ j, e j = n * d j := fun j => (Int.mul_ediv_cancel' (hndvd j)).symm
  have hdx : (d 0 : ℝ) * x 0 + d 1 * x 1 + d 2 * x 2 = 0 := by
    have h : (n : ℝ) * ((d 0 : ℝ) * x 0 + d 1 * x 1 + d 2 * x 2) = 0 := by
      have := hex
      rw [hed 0, hed 1, hed 2] at this
      push_cast at this; linarith
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hnR
    · exact h
  have hdne : ∃ j, d j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hene; funext j; rw [hed j, hcon j]; simp
  set t : ι → ℤ := fun v => α 0 * g v 0 + α 1 * g v 1 + α 2 * g v 2 with ht_def
  have hgt : ∀ v ∈ s, ∀ j, g v j = t v * d j := by
    intro v hv j
    have hp' := hp v hv
    have key : n * g v j = n * (t v * d j) := by
      have h1 : n * g v j = t v * e j := by
        rw [hnα]; simp only [ht_def]
        linear_combination α 0 * hp' j 0 + α 1 * hp' j 1 + α 2 * hp' j 2
      rw [h1, hed j]; ring
    exact mul_left_cancel₀ hn0 key
  have hfv : ∀ v ∈ s, ∀ j, (f v j : ℤ) = k v + t v * d j := by
    intro v hv j
    have := hgt v hv j
    simp only [hg_def] at this
    linarith
  have hcj : ∀ j, (c j : ℤ) = 1 + n * d j := by
    intro j; have := hed j; simp only [he_def] at this; linarith
  
  set T : ℤ := ∑ v ∈ s, t v with hT
  set K : ℤ := ∑ v ∈ s, (k v : ℤ) with hK
  have hcount : ∀ j, K + T * d j = (N : ℤ) - c j := by
    intro j
    have h1 : ∑ v ∈ s, (f v j : ℤ) = (N : ℤ) - c j := by
      have := hN j
      have h2 : ((∑ v ∈ s, f v j : ℕ) : ℤ) + c j = N := by exact_mod_cast this
      push_cast at h2; linarith
    rw [← h1, Finset.sum_congr rfl (fun v hv => hfv v hv j), Finset.sum_add_distrib, ← Finset.sum_mul]
  have hTn : ∀ j, (T + n) * d j = (N : ℤ) - 1 - K := by
    intro j; have := hcount j; have := hcj j; linarith
  have hNK : (N : ℤ) - 1 - K = 0 := by
    have h : ((N : ℝ) - 1 - K) * Real.pi = 0 := by
      have e0 := hTn 0; have e1 := hTn 1; have e2 := hTn 2
      have r0 : (((T + n) * d 0 : ℤ) : ℝ) = (((N : ℤ) - 1 - K : ℤ) : ℝ) := by rw [e0]
      have r1 : (((T + n) * d 1 : ℤ) : ℝ) = (((N : ℤ) - 1 - K : ℤ) : ℝ) := by rw [e1]
      have r2 : (((T + n) * d 2 : ℤ) : ℝ) = (((N : ℤ) - 1 - K : ℤ) : ℝ) := by rw [e2]
      push_cast at r0 r1 r2
      have : ((N : ℝ) - 1 - K) * (x 0 + x 1 + x 2)
          = ((T : ℝ) + n) * ((d 0 : ℝ) * x 0 + d 1 * x 1 + d 2 * x 2) := by
        linear_combination (-x 0) * r0 + (-x 1) * r1 + (-x 2) * r2
      rw [hsum, hdx] at this; linarith
    rcases mul_eq_zero.mp h with h | h
    · exact_mod_cast (by linarith : ((N : ℝ) - 1 - K) = 0)
    · exact absurd h hpi
  have hTn0 : T + n = 0 := by
    obtain ⟨j, hj⟩ := hdne
    have := hTn j
    rw [hNK] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hj
  have hTneg : T = -n := by linarith
  obtain ⟨v0, hv0, htv0⟩ : ∃ v ∈ s, t v < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ T := Finset.sum_nonneg h
    linarith
  have hk2 : (k v0 : ℤ) ≤ 2 := by have := hk v0 hv0; omega
  have hdle : ∀ j, d j ≤ 2 := by
    intro j
    by_contra hj
    push Not at hj
    have h1 := hfv v0 hv0 j
    have h2 : (0 : ℤ) ≤ (f v0 j : ℤ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -1 - t v0) (by linarith : (0 : ℤ) ≤ d j)]
  have hneg : ∃ j, d j < 0 := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := hdne
    have hjpos : 0 < d j := lt_of_le_of_ne (h j) (Ne.symm hj)
    have t0 : 0 ≤ (d 0 : ℝ) * x 0 := mul_nonneg (by exact_mod_cast h 0) (hpos 0).le
    have t1 : 0 ≤ (d 1 : ℝ) * x 1 := mul_nonneg (by exact_mod_cast h 1) (hpos 1).le
    have t2 : 0 ≤ (d 2 : ℝ) * x 2 := mul_nonneg (by exact_mod_cast h 2) (hpos 2).le
    have hjr : 0 < (d j : ℝ) * x j := mul_pos (by exact_mod_cast hjpos) (hpos j)
    fin_cases j <;> simp at hjr <;> linarith
  have hposx : ∃ j, 0 < d j := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := hdne
    have hjneg : d j < 0 := lt_of_le_of_ne (h j) hj
    have t0 : (d 0 : ℝ) * x 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h 0) (hpos 0).le
    have t1 : (d 1 : ℝ) * x 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h 1) (hpos 1).le
    have t2 : (d 2 : ℝ) * x 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h 2) (hpos 2).le
    have hjr : (d j : ℝ) * x j < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hjneg) (hpos j)
    fin_cases j <;> simp at hjr <;> linarith
  obtain ⟨j0, hj0⟩ := hneg
  have hc0 : (0 : ℤ) ≤ (c j0 : ℤ) := Nat.cast_nonneg _
  have hn1 : n = 1 := by
    have := hcj j0
    nlinarith [mul_nonneg hnpos.le (by linarith : (0 : ℤ) ≤ -1 - d j0)]
  subst hn1
  have hcj1 : ∀ j, (c j : ℤ) = 1 + d j := fun j => by have := hcj j; linarith
  have hge : ∀ j, -1 ≤ d j := fun j => by
    have := hcj1 j; have : (0 : ℤ) ≤ (c j : ℤ) := Nat.cast_nonneg _; linarith
  refine ⟨d, hcj1, fun j => ⟨hge j, hdle j⟩, ⟨j0, by have := hge j0; omega⟩, hposx, ?_, hdx⟩
  have h0 := hcj1 0; have h1 := hcj1 1; have h2 := hcj1 2
  omega

def sixVectors : Finset (ℤ × ℤ × ℤ) :=
  {(-1, 1, 0), (-1, 0, 2), (-1, 1, 1), (-1, 1, 2), (-1, 2, 2), (-1, -1, 2)}

theorem enum_six (a b c : ℤ) (ha : -1 ≤ a ∧ a ≤ 2) (hb : -1 ≤ b ∧ b ≤ 2) (hc : -1 ≤ c ∧ c ≤ 2)
    (hm : a = -1 ∨ b = -1 ∨ c = -1) (hp : 0 < a ∨ 0 < b ∨ 0 < c) (hs : 0 ≤ a + b + c) :
    ∃ i j l : Fin 3, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧
      (![a, b, c] i, ![a, b, c] j, ![a, b, c] l) ∈ sixVectors := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | (exfalso; omega)
    | decide

end Erdos634.Draft.LemmaCArith
end PackMod_02_06

section PackMod_02_07
namespace Erdos634.Geometry.CaseA.LemmaV

open Ideal NumberField UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  [IsCyclotomicExtension {m} ℚ K]

theorem span_squarefree {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hm : ¬ ℓ ∣ m) :
    Squarefree (span {((ℓ : ℤ) : 𝓞 K)}) := by
  have hmap : map (algebraMap ℤ (𝓞 K)) (span {(ℓ : ℤ)}) = span {((ℓ : ℤ) : 𝓞 K)} := by
    rw [map_span, Set.image_singleton]; simp
  have hne : span {((ℓ : ℤ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    exact_mod_cast hℓ.out.ne_zero
  rw [squarefree_iff_nodup_normalizedFactors hne, Multiset.nodup_iff_count_le_one]
  intro P
  by_cases hP : P ∈ normalizedFactors (span {((ℓ : ℤ) : 𝓞 K)})
  · have hPp : Prime P := prime_of_normalized_factor P hP
    have hP0 : P ≠ ⊥ := hPp.ne_zero
    haveI hPi : P.IsPrime := isPrime_of_prime hPp
    have hle : span {((ℓ : ℤ) : 𝓞 K)} ≤ P := le_of_dvd (dvd_of_mem_normalizedFactors hP)
    haveI : P.LiesOver (span {(ℓ : ℤ)}) := by
      constructor
      have hmax : (span {(ℓ : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible
          (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ.out)).irreducible
      refine hmax.eq_of_le (IsPrime.ne_top inferInstance) ?_
      rw [← map_le_iff_le_comap, hmap]; exact hle
    have h1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ K P hm
    rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(ℓ : ℤ)}) P
      (by rw [hmap]; exact hne), hmap] at h1
    omega
  · rw [Multiset.count_eq_zero_of_notMem hP]; omega

theorem reduced {ℓ : ℕ} [Fact ℓ.Prime] (hm : ¬ ℓ ∣ m) {x : 𝓞 K}
    (h : ((ℓ : ℤ) : 𝓞 K) ∣ x ^ 2) : ((ℓ : ℤ) : 𝓞 K) ∣ x := by
  have hs := span_squarefree (K := K) hm
  rw [← mem_span_singleton, ← dvd_span_singleton] at h ⊢
  rw [← span_singleton_pow] at h
  exact (hs.dvd_pow_iff_dvd two_ne_zero).mp h

theorem not_unit {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ IsUnit ((ℓ : ℤ) : 𝓞 K) := by
  intro h
  have hu := h.map (Algebra.norm ℤ (S := 𝓞 K))
  rw [show ((ℓ : ℤ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (ℓ : ℤ) by simp, Algebra.norm_algebraMap] at hu
  have hd : Module.finrank ℤ (𝓞 K) ≠ 0 := by
    rw [RingOfIntegers.rank]; exact Module.finrank_pos.ne'
  rw [isUnit_pow_iff hd, Int.isUnit_iff] at hu
  rcases hu with hu | hu <;> have := hℓ.two_le <;> omega

theorem not_dvd_int {ℓ : ℕ} (hℓ : ℓ.Prime) {c : ℤ} (hc : ¬ (ℓ : ℤ) ∣ c)
    (h : ((ℓ : ℤ) : 𝓞 K) ∣ (c : 𝓞 K)) : False := by
  have hcop : IsCoprime (ℓ : ℤ) c :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hℓ).irreducible).mpr hc
  obtain ⟨u, v, huv⟩ := hcop
  apply not_unit (K := K) hℓ
  rw [isUnit_iff_dvd_one]
  have : ((u * ℓ + v * c : ℤ) : 𝓞 K) = 1 := by rw [huv]; simp
  rw [← this, Int.cast_add, Int.cast_mul, Int.cast_mul]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)

def LUnit (ℓ : ℕ) {R : Type*} [CommRing R] (A : R) : Prop :=
  ∃ t : R, ∃ c : ℤ, ¬ (ℓ : ℤ) ∣ c ∧ A * t = c

theorem LUnit.mul {ℓ : ℕ} (hℓ : ℓ.Prime) {R : Type*} [CommRing R] {A B : R}
    (hA : LUnit ℓ A) (hB : LUnit ℓ B) : LUnit ℓ (A * B) := by
  obtain ⟨t, c, hc, h⟩ := hA
  obtain ⟨t', c', hc', h'⟩ := hB
  refine ⟨t * t', c * c', ?_, ?_⟩
  · exact fun hd => ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hd).elim hc hc'
  · rw [Int.cast_mul, ← h, ← h']; ring

theorem LUnit.of_isUnit {ℓ : ℕ} (hℓ : ℓ.Prime) {R : Type*} [CommRing R] {A : R}
    (hA : IsUnit A) : LUnit ℓ A := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨(u⁻¹ : Rˣ), 1, ?_, by simp⟩
  exact fun hd => hℓ.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)

theorem LUnit.int {ℓ : ℕ} {R : Type*} [CommRing R] {c : ℤ} (hc : ¬ (ℓ : ℤ) ∣ c) :
    LUnit ℓ (c : R) := ⟨1, c, hc, by simp⟩

theorem one_sub_dvd {R : Type*} [CommRing R] [IsDomain R] {ω : R} {m : ℕ}
    (hω : ω ^ m = 1) (h1 : ω ≠ 1) : (1 - ω) ∣ (m : R) := by
  have hs : ∑ i ∈ Finset.range m, ω ^ i = 0 := by
    have := geom_sum_mul ω m
    rw [hω, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)
  have : (m : R) = ∑ i ∈ Finset.range m, (1 - ω ^ i) := by
    rw [Finset.sum_sub_distrib, hs]; simp
  rw [this]
  exact Finset.dvd_sum fun i _ => by simpa using one_sub_dvd_one_sub_pow ω i

theorem LUnit.one_sub {ℓ : ℕ} {R : Type*} [CommRing R] [IsDomain R] {ω : R} {m : ℕ}
    (hω : ω ^ m = 1) (h1 : ω ≠ 1) (hm : ¬ ℓ ∣ m) : LUnit ℓ (1 - ω) := by
  obtain ⟨t, ht⟩ := one_sub_dvd hω h1
  exact ⟨t, m, by exact_mod_cast hm, by rw [← ht]; simp⟩

theorem dvd_of_dvd_mul_lunit {ℓ : ℕ} (hℓ : ℓ.Prime) {R : Type*} [CommRing R] {Y B : R}
    (hB : LUnit ℓ B) (h : ((ℓ : ℤ) : R) ∣ Y * B) : ((ℓ : ℤ) : R) ∣ Y := by
  obtain ⟨t, c, hc, hBt⟩ := hB
  obtain ⟨u, v, huv⟩ :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hℓ).irreducible).mpr hc
  have hY : Y = ((u : ℤ) : R) * ((ℓ : ℤ) : R) * Y + ((v : ℤ) : R) * (Y * B * t) := by
    rw [mul_assoc Y B t, hBt]
    have : ((u * ℓ + v * c : ℤ) : R) = 1 := by rw [huv]; simp
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul] at this
    linear_combination (-Y) * this
  rw [hY]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)

theorem even_exp {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hm : ¬ ℓ ∣ m) :
    ∀ a : ℕ, ∀ A Y B : 𝓞 K, LUnit ℓ A → LUnit ℓ B →
      ((ℓ : ℤ) : 𝓞 K) ^ a * A = Y ^ 2 * B → Even a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro A Y B hA hB h
  rcases Nat.lt_or_ge a 1 with ha | ha
  · interval_cases a; exact ⟨0, rfl⟩
  have hl0 : ((ℓ : ℤ) : 𝓞 K) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  have hdY : ((ℓ : ℤ) : 𝓞 K) ∣ Y := by
    apply reduced (K := K) hm
    apply dvd_of_dvd_mul_lunit hℓ.out hB
    rw [← h]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨Y', rfl⟩ := hdY
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · 
    obtain rfl : a = 1 := by omega
    have hA' : A = ((ℓ : ℤ) : 𝓞 K) * (Y' ^ 2 * B) := by
      apply mul_left_cancel₀ hl0
      rw [← pow_one ((ℓ : ℤ) : 𝓞 K), h]; ring
    obtain ⟨t, c, hc, hAt⟩ := hA
    refine (not_dvd_int (K := K) hℓ.out hc ?_).elim
    rw [← hAt, hA']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have h' : ((ℓ : ℤ) : 𝓞 K) ^ b * A = Y' ^ 2 * B := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hl0)
      linear_combination h
    have := ih b (by omega) A Y' B hA hB h'
    exact this.add even_two

theorem even_padicValNat {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hm : ¬ ℓ ∣ m) {N : ℕ} (hN : N ≠ 0)
    {A Y B : 𝓞 K} (hA : LUnit ℓ A) (hB : LUnit ℓ B)
    (h : ((N : ℤ) : 𝓞 K) * A = Y ^ 2 * B) : Even (multiplicity ℓ N) := by
  set a := multiplicity ℓ N
  obtain ⟨M, hM⟩ : ℓ ^ a ∣ N := pow_multiplicity_dvd ℓ N
  have hMl : ¬ ℓ ∣ M := by
    intro hd
    have : ℓ ^ (a + 1) ∣ N := by rw [hM, pow_succ]; exact mul_dvd_mul_left _ hd
    exact pow_succ_padicValNat_not_dvd hN this
  apply even_exp (K := K) hm a (((M : ℤ) : 𝓞 K) * A) Y B
    ((LUnit.int (by exact_mod_cast hMl)).mul hℓ.out hA) hB
  rw [← h, hM]; push_cast; ring

section Witness

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
instance cyc4 : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

example : Even (multiplicity 3 9) :=
  even_padicValNat (K := CyclotomicField 4 ℚ) (m := 4) (ℓ := 3) (by norm_num) (by norm_num)
    (A := 1) (B := 1) (Y := 3) (LUnit.of_isUnit (by norm_num) isUnit_one)
    (LUnit.of_isUnit (by norm_num) isUnit_one) (by push_cast; ring)

theorem three_ne_sq (Y : 𝓞 (CyclotomicField 4 ℚ)) : ((3 : ℕ) : ℤ) * (1 : 𝓞 (CyclotomicField 4 ℚ)) ≠
    Y ^ 2 * 1 := by
  intro h
  have := even_padicValNat (K := CyclotomicField 4 ℚ) (m := 4) (ℓ := 3) (N := 3) (by norm_num)
    (by norm_num) (LUnit.of_isUnit (by norm_num) isUnit_one)
    (LUnit.of_isUnit (by norm_num) isUnit_one) (by exact_mod_cast h)
  rw [Nat.Prime.multiplicity_self] at this
  exact (Nat.not_even_one) this

example : (1 - Complex.I) ∣ ((4 : ℕ) : ℂ) :=
  one_sub_dvd (by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul]; simp) (by
    intro h; have := congrArg Complex.im h; simp at this)

end Witness

end Erdos634.Geometry.CaseA.LemmaV
end PackMod_02_07

section PackMod_02_08
namespace Erdos634.InvariantProduct

theorem F1_num (a b c : ℤ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (2 * a + b - c) * (2 * a + b + c) = 3 * a * (a + b) := by
  linear_combination -hc

theorem XY_eq (a b c : ℤ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c + a - b) * (c + b - a) = 3 * (a * b) := by
  linear_combination hc

theorem F1_Ma (a b c k Ma : ℤ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) (ha : a ≠ 0)
    (hMa : Ma * (c + a - b) = k * (2 * a + b - c)) :
    Ma * b = k * (c - a) := by
  have h3a : (3 : ℤ) * a ≠ 0 := by simpa using ha
  refine mul_left_cancel₀ h3a ?_
  have e1 : (3 * a) * (Ma * b) = Ma * ((c + a - b) * (c + b - a)) := by
    rw [XY_eq a b c hc]; ring
  have e2 : (3 * a) * (k * (c - a)) = k * ((2 * a + b - c) * (c + b - a)) := by
    linear_combination k * hc
  rw [e1, e2, ← mul_assoc, hMa, mul_assoc]

theorem F1_Mb (a b c k Mb : ℤ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) (ha : a ≠ 0)
    (hMb : Mb * (c + b - a) = k * (2 * a + b + c)) :
    Mb * b = k * (c + a) := by
  have h3a : (3 : ℤ) * a ≠ 0 := by simpa using ha
  refine mul_left_cancel₀ h3a ?_
  have e1 : (3 * a) * (Mb * b) = Mb * ((c + b - a) * (c + a - b)) := by
    rw [show (c + b - a) * (c + a - b) = (c + a - b) * (c + b - a) by ring, XY_eq a b c hc]; ring
  have e2 : (3 * a) * (k * (c + a)) = k * ((2 * a + b + c) * (c + a - b)) := by
    linear_combination (-k) * hc
  rw [e1, e2, ← mul_assoc, hMb, mul_assoc]

theorem F1_product (a b c k N Ma Mb : ℤ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : N * b = k ^ 2 * (a + b))
    (hMa : Ma * (c + a - b) = k * (2 * a + b - c))
    (hMb : Mb * (c + b - a) = k * (2 * a + b + c)) :
    Ma * Mb = N := by
  have e1 := F1_Ma a b c k Ma hc ha hMa
  have e2 := F1_Mb a b c k Mb hc ha hMb
  have key : (Ma * Mb) * (b * b) = N * (b * b) :=
    calc (Ma * Mb) * (b * b) = (Ma * b) * (Mb * b) := by ring
      _ = (k * (c - a)) * (k * (c + a)) := by rw [e1, e2]
      _ = k ^ 2 * (a + b) * b := by linear_combination (k ^ 2) * hc
      _ = (N * b) * b := by rw [hN]
      _ = N * (b * b) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hb hb) key

theorem F1_ratio (a b c k Ma Mb : ℤ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hMa : Ma * (c + a - b) = k * (2 * a + b - c))
    (hMb : Mb * (c + b - a) = k * (2 * a + b + c)) :
    Mb * (c - a) = Ma * (c + a) := by
  have e1 := F1_Ma a b c k Ma hc ha hMa
  have e2 := F1_Mb a b c k Mb hc ha hMb
  refine mul_right_cancel₀ hb ?_
  calc Mb * (c - a) * b = (Mb * b) * (c - a) := by ring
    _ = (k * (c + a)) * (c - a) := by rw [e2]
    _ = (k * (c - a)) * (c + a) := by ring
    _ = (Ma * b) * (c + a) := by rw [e1]
    _ = Ma * (c + a) * b := by ring

theorem F1_pin (a c N : ℤ) (h : N * (c - a) = 1 * (c + a)) : c * (N - 1) = a * (N + 1) := by
  linear_combination h

theorem disc_not_square (N q : ℤ) (hN : 6 < N) : N ^ 2 + 14 * N + 1 ≠ q ^ 2 := by
  intro h
  obtain ⟨r, habs, hq⟩ : ∃ r : ℤ, 0 ≤ r ∧ N ^ 2 + 14 * N + 1 = r ^ 2 :=
    ⟨|q|, abs_nonneg q, by rw [h, sq_abs]⟩
  
  have hlt : r < N + 7 := by nlinarith
  
  have hbig : N ≤ 17 := by
    by_contra hcon
    push_neg at hcon
    have h1 : N + 6 < r := by nlinarith
    omega
  
  have hr23 : r ≤ 23 := by omega
  interval_cases N <;> interval_cases r <;> omega

theorem tile_similar_not_prime (N Ma : ℤ) (hN : N = Ma ^ 2) : ¬ Prime N :=
  fun hp => hp.irreducible.not_isSquare ⟨Ma, by rw [hN]; ring⟩

end Erdos634.InvariantProduct
end PackMod_02_08

