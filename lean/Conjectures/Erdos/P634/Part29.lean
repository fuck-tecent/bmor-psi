import Mathlib
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part26
import Conjectures.Erdos.P634.Part27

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

section PackMod_29_01
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSR1F2

open DirichletCharacter
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSElim (classSum lemmaIso_class)
open Erdos634.LemmaSFC (fullPts card_N)
open Erdos634.LemmaSPhi (dm)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.LemmaSGprime (Sp tau)
open Erdos634.LemmaSGpp (SpPP)

theorem dvd_div_swap {m f g : ℕ} (hm : m ≠ 0) (hf : f ∣ m) (hg : g ∣ m) (h : f ∣ m / g) :
    g ∣ m / f := by
  obtain ⟨k, hk⟩ := h
  have hg0 : g ≠ 0 := fun h0 => by rw [h0] at hg; exact hm (Nat.eq_zero_of_zero_dvd hg)
  have hf0 : f ≠ 0 := fun h0 => by rw [h0] at hf; exact hm (Nat.eq_zero_of_zero_dvd hf)
  have : m = f * (g * k) := by
    rw [← mul_assoc, mul_comm f g, mul_assoc, ← hk, Nat.mul_div_cancel' hg]
  exact ⟨k, by rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf0)]⟩

section R1F2
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem xy_mod_mprime {q : ℕ} (hq : q.Prime) {z : ℤ} (hSp : Sp m z)
    (h3 : q ≠ 3 → 3 ∣ m → z ≡ 1 [ZMOD 3 ^ m.factorization 3])
    (h2 : q ≠ 2 → ¬ 2 ∣ m) {x y : ℕ} (hz : z * (1 * y) ≡ x [ZMOD m]) :
    x ≡ y [MOD m / q ^ m.factorization q] := by
  have hm0 : m ≠ 0 := NeZero.ne m
  set m' := m / q ^ m.factorization q
  have hm'0 : m' ≠ 0 := by
    have := Nat.ordCompl_pos q hm0; omega
  have hm'm : m' ∣ m := Nat.ordCompl_dvd m q
  have hz1 : z ≡ 1 [ZMOD m'] := by
    refine Erdos634.LemmaSR1p.modEq_of_components hm'0 (fun ℓ hℓ => ?_)
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓm : ℓ ∈ m.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hℓp, dvd_trans (Nat.dvd_of_mem_primeFactors hℓ) hm'm, hm0⟩
    have hℓq : ℓ ≠ q := by
      rintro rfl; exact Nat.not_dvd_ordCompl hq hm0 (Nat.dvd_of_mem_primeFactors hℓ)
    have hfac : m'.factorization ℓ = m.factorization ℓ := by
      simp only [m', Nat.factorization_ordCompl, Finsupp.erase_ne hℓq]
    rw [hfac]
    rcases hSp ℓ hℓm with h | ⟨rfl, hv1, -⟩ | ⟨rfl, -, -⟩
    · exact h
    · exact h3 (Ne.symm hℓq) (Nat.dvd_of_mem_primeFactors hℓm)
    · exact absurd (Nat.dvd_of_mem_primeFactors hℓm) (h2 (Ne.symm hℓq))
  have := (hz.of_dvd (by exact_mod_cast hm'm)).symm.trans ((hz1.mul_right (1 * (y : ℤ))))
  rw [one_mul, one_mul] at this
  exact Int.natCast_modEq_iff.1 this

theorem cast_rel {d : ℕ} (hd : d ∣ m) {z : ℤ} {x y : ℕ}
    (h : ((z : ℤ) : ZMod m) * (y : ZMod m) = x) : ((z : ℤ) : ZMod d) * (y : ZMod d) = x := by
  have := congrArg (ZMod.castHom hd (ZMod d)) h
  rwa [map_mul, map_intCast, map_natCast, map_natCast] at this

theorem xy_iff_z {d : ℕ} {z : ℤ} {x y : ℕ} (hy : y.Coprime d)
    (h : ((z : ℤ) : ZMod d) * (y : ZMod d) = x) : x ≡ y [MOD d] ↔ z ≡ 1 [ZMOD d] := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime y d).2 hy
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.intCast_eq_intCast_iff, ← h, ← hu, Int.cast_one]
  constructor
  · intro h1
    have := congrArg (· * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) h1
    simpa [mul_assoc] using this
  · intro h1; rw [h1, one_mul]

theorem lemmaR1F2 (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y l : ℕ) (himg : univ.image a = {x, y, l}) (hsum : x + y + l = p ^ r * m)
    (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hpl : ¬ p ∣ l) (hlm : ¬ l.Coprime m)
    (hxy : x ≠ y) (hβ : (y : ZMod (p ^ r)) = x) :
    classSum a e x = 0 ∧ classSum a e y = 0 ∧ classSum a e l = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hm0 : m ≠ 0 := NeZero.ne m
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  have hxm := hxf.2.2
  have hym := hyf.2.2
  have hmem : ∀ w, w ∈ univ.image a ↔ w = x ∨ w = y ∨ w = l := by
    intro w; rw [himg]; simp
  have hsub : ∀ w ∈ fullPts p m a, w = x ∨ w = y := by
    intro w hw
    have hwf := mem_filter.1 hw
    rcases (hmem w).1 hwf.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd hwf.2.2 hlm
  have hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x := by
    intro w hw hwx hwy; rcases hsub w hw with h | h <;> contradiction
  have hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card := by
    have hc : ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card ≤ 1 := by
      refine card_le_one.2 (fun u hu v hv => ?_)
      obtain ⟨w1, hw1, rfl⟩ := mem_image.1 hu
      obtain ⟨w2, hw2, rfl⟩ := mem_image.1 hv
      rcases hsub w1 hw1 with rfl | rfl <;> rcases hsub w2 hw2 with rfl | rfl <;> simp [hβ]
    rw [card_N hr]; split_ifs <;> omega
  have hlim : l ∈ univ.image a := (hmem l).2 (Or.inr (Or.inr rfl))
  have hEl_of : classSum a e x = 0 → classSum a e y = 0 → classSum a e l = 0 := by
    intro h1 h2
    refine lemmaIso_class hp7 hr hpm a e hP l hlim hpl (fun w hw hwl _ hE => ?_)
    rcases (hmem w).1 hw with rfl | rfl | rfl
    · exact absurd h1 hE
    · exact absurd h2 hE
    · exact absurd rfl hwl
  have finish : classSum a e x = 0 ∧ classSum a e y = 0 →
      classSum a e x = 0 ∧ classSum a e y = 0 ∧ classSum a e l = 0 :=
    fun h => ⟨h.1, h.2, hEl_of h.1 h.2⟩
  
  set z : ℤ := ((((x : ZMod m) * (y : ZMod m)⁻¹)).val : ℤ)
  have hzm : ((z : ℤ) : ZMod m) * (y : ZMod m) = x := by
    simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc]
    rw [mul_comm ((y : ZMod m))⁻¹, ZMod.coe_mul_inv_eq_one y hym, mul_one]
  have hz : z * (1 * y) ≡ x [ZMOD m] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [one_mul]; exact hzm
  have hkey := Erdos634.LemmaSL.fc_key hp7 hr hpm a e hP x y hx hy hxy 1 (Or.inl rfl)
    (by rw [hβ]; push_cast; ring) hsep hN
  rcases Erdos634.LemmaSL.rel_Gprime hm4 _ _ x y hxm hym 1 (Or.inl rfl) z hz hkey with
    h | ⟨hSp, -⟩
  · exact finish h
  have hβ1 : (y : ZMod (p ^ r)) = ((1 : ℤ) : ZMod (p ^ r)) * x := by rw [hβ]; push_cast; ring
  
  have hlrel : ((l : ℕ) : ZMod m) = -(y : ZMod m) * (((z : ℤ) : ZMod m) + 1) := by
    have hs : ((x + y + l : ℕ) : ZMod m) = 0 := by
      rw [hsum, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left _ _)]
    push_cast at hs; rw [← hzm] at hs; linear_combination hs
  have hlreld : ∀ d, d ∣ m → ((l : ℕ) : ZMod d) = -(y : ZMod d) * (((z : ℤ) : ZMod d) + 1) := by
    intro d hd
    have := congrArg (ZMod.castHom hd (ZMod d)) hlrel
    rwa [map_natCast, map_mul, map_neg, map_natCast, map_add, map_intCast, map_one] at this
  have hdie_of : ∀ f : ℕ, f ∣ m → (¬ m.gcd l ∣ m / f) →
      ∀ w ∈ univ.image a, w ≠ x → w ≠ y → ¬ p ∣ w → classSum a e w ≠ 0 → ¬ f ∣ dm m w := by
    intro f hf hno w hw hwx hwy _ _ hfd
    rcases (hmem w).1 hw with h | h | rfl
    · exact hwx h
    · exact hwy h
    · exact hno (dvd_div_swap hm0 hf (Nat.gcd_dvd_left m w) hfd)
  have hgcd1 : m.gcd l ≠ 1 := fun h => hlm (Nat.coprime_comm.1 h)
  by_cases B3 : 3 ∣ m ∧ ¬ z ≡ 1 [ZMOD 3 ^ m.factorization 3]
  · 
    have h3m : 3 ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, B3.1, hm0⟩
    set v3 := m.factorization 3
    have hv3 : v3 = 1 := by
      rcases hSp 3 h3m with h | ⟨-, h, -⟩ | ⟨h, -, -⟩
      · exact absurd (by exact_mod_cast h) B3.2
      · exact h
      · norm_num at h
    set m' := m / 3 ^ v3
    have hmm' : m = 3 ^ v3 * m' := (Nat.ordProj_mul_ordCompl_eq_self m 3).symm
    have h3m' : ¬ 3 ∣ m' := Nat.not_dvd_ordCompl Nat.prime_three hm0
    have hm'm : m' ∣ m := Nat.ordCompl_dvd m 3
    by_cases hg3 : m.gcd l = 3
    · 
      have hodd : (HMod.hMod (m) (2)) = 1 := by
        by_contra hev
        have h2m : 2 ∣ m := by omega
        have hy2 : y.Coprime 2 := hym.coprime_dvd_right h2m
        have hx2 : x.Coprime 2 := hxm.coprime_dvd_right h2m
        have hz2 : ((z : ℤ) : ZMod 2) = 1 := by
          have hr2 := cast_rel h2m hzm
          have hxo : ¬ 2 ∣ x := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 (Nat.coprime_comm.1 hx2)
          have hyo : ¬ 2 ∣ y := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 (Nat.coprime_comm.1 hy2)
          have hx1 : ((x : ℕ) : ZMod 2) = 1 := by
            rw [← ZMod.natCast_mod, show (HMod.hMod (x) (2)) = 1 by omega]; rfl
          have hy1 : ((y : ℕ) : ZMod 2) = 1 := by
            rw [← ZMod.natCast_mod, show (HMod.hMod (y) (2)) = 1 by omega]; rfl
          rw [hx1, hy1, mul_one] at hr2; exact hr2
        have hl2 := hlreld 2 h2m
        rw [hz2] at hl2
        have : ((l : ℕ) : ZMod 2) = 0 := by
          rw [hl2, show (1 + 1 : ZMod 2) = 0 by decide, mul_zero]
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.dvd_gcd h2m this
        rw [hg3] at this; omega
      have hxym' := xy_mod_mprime Nat.prime_three hSp (fun h => absurd rfl h)
        (fun _ h2 => by omega) hz
      have hxy3 : ¬ x ≡ y [MOD 3] := by
        intro h
        have := (xy_iff_z (hym.coprime_dvd_right B3.1) (cast_rel B3.1 hzm)).1 h
        apply B3.2; rw [hv3, pow_one]; exact this
      exact Erdos634.LemmaSR3.lemmaR3 hp7 hr hpm (m' := m') (by rw [hmm', hv3, pow_one]) h3m' hodd a e hP x y l himg
        hsum hxf.2.1 hyf.2.1 hpl hxm hym hg3 hxy hβ hxym' hxy3
    · 
      refine finish (Erdos634.LemmaSL.lemmaL hp7 hr hpm (q := 3) (v := v3) (v' := 0) (m' := m')
        (Or.inr rfl) (by omega) h3m' hmm' hm4 (Or.inl rfl) a e hP x y hx hy hxy 1 (Or.inl rfl) hβ1
        hsep hN z hz (by exact_mod_cast B3.2) ?_)
      refine hdie_of _ (by rw [pow_zero, one_mul]; exact hm'm) (fun h => ?_)
      simp only [pow_zero, one_mul] at h
      rw [Nat.div_div_self (Nat.ordProj_dvd m 3) hm0, show m.factorization 3 = 1 from hv3,
        pow_one] at h
      rcases (Nat.dvd_prime Nat.prime_three).1 h with h | h
      · exact hgcd1 h
      · exact hg3 h
  · 
    have hg1 : ¬ z ≡ 1 [ZMOD m] := by
      intro h1
      have hxym : x ≡ y [MOD m] := (xy_iff_z hym hzm).2 h1
      have hxyP : x ≡ y [MOD p ^ r] := ((ZMod.natCast_eq_natCast_iff _ _ _).1 hβ).symm
      have hn := (Nat.modEq_and_modEq_iff_modEq_mul (Erdos634.LemmaSPhi.cop_pr hpm)).1 ⟨hxyP, hxym⟩
      have hl0 : 0 < l := Nat.pos_of_ne_zero (fun h => hpl (h ▸ dvd_zero p))
      have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => hyf.2.1 (h ▸ dvd_zero p))
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hxf.2.1 (h ▸ dvd_zero p))
      exact hxy (Nat.ModEq.eq_of_lt_of_lt hn (by omega) (by omega))
    obtain ⟨q, hq, hbad⟩ : ∃ q ∈ m.primeFactors, ¬ z ≡ 1 [ZMOD (q : ℤ) ^ m.factorization q] := by
      by_contra hno; push Not at hno
      exact hg1 (Erdos634.LemmaSR1p.modEq_of_components hm0 hno)
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq2 : q = 2 ∧ 2 ≤ m.factorization q ∧
        z ≡ 1 + 2 ^ (m.factorization q - 1) [ZMOD 2 ^ m.factorization q] := by
      rcases hSp q hq with h | ⟨rfl, -, -⟩ | h
      · exact absurd h hbad
      · exact absurd ⟨Nat.dvd_of_mem_primeFactors hq, by exact_mod_cast hbad⟩ B3
      · exact h
    obtain ⟨rfl, hv2, hzv⟩ := hq2
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hq
    set v := m.factorization 2
    set m' := m / 2 ^ v
    have hmm' : m = 2 ^ v * m' := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    have h2m' : ¬ 2 ∣ m' := Nat.not_dvd_ordCompl Nat.prime_two hm0
    have hm'm : m' ∣ m := Nat.ordCompl_dvd m 2
    have hxym' := xy_mod_mprime Nat.prime_two hSp
      (fun _ h3 => by
        by_contra hc; exact B3 ⟨h3, by exact_mod_cast hc⟩) (fun h => absurd rfl h) hz
    have hpv : 2 ^ v ∣ m := Nat.ordProj_dvd m 2
    rcases Nat.lt_or_ge v 3 with hv3 | hv3
    · have hv : v = 2 := by omega
      by_cases hg4 : m.gcd l = 4
      · 
        have hxy4 : ¬ x ≡ y [MOD 4] := by
          intro h
          have h4 : 4 ∣ m := by rw [show (4 : ℕ) = 2 ^ v by rw [hv]; norm_num]; exact hpv
          have := (xy_iff_z (hym.coprime_dvd_right h4) (cast_rel h4 hzm)).1 h
          apply hbad
          have e : ((2 : ℕ) : ℤ) ^ m.factorization 2 = ((4 : ℕ) : ℤ) := by
            rw [show m.factorization 2 = 2 from hv]; norm_num
          rw [e]; exact this
        by_cases hm'3 : m' = 3
        · exact Erdos634.LemmaSR2b12.lemmaR2b_12 hp7 hr hpm (m' := m') (by rw [hmm', hv]; norm_num)
            hm'3 a e hP x y l himg hsum hxf.2.1 hyf.2.1 hpl hxm hym hg4 hxy hβ hxym' hxy4
        · exact Erdos634.LemmaSR3.lemmaR2b hp7 hr hpm (m' := m') (by rw [hmm', hv]; norm_num) (by omega)
            hm'3 a e hP x y l himg hsum hxf.2.1 hyf.2.1 hpl hxm hym hg4 hxy hβ hxym' hxy4
      · refine finish (Erdos634.LemmaSL.lemmaL hp7 hr hpm (q := 2) (v := v) (v' := 0) (m' := m')
          (Or.inl rfl) (by omega) h2m' hmm' hm4 (Or.inl rfl) a e hP x y hx hy hxy 1 (Or.inl rfl) hβ1
          hsep hN z hz (by exact_mod_cast hbad) ?_)
        refine hdie_of _ (by rw [pow_zero, one_mul]; exact hm'm) (fun h => ?_)
        simp only [pow_zero, one_mul] at h
        rw [Nat.div_div_self hpv hm0, hv] at h
        obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
        interval_cases i
        · exact hgcd1 (by simpa using hgi)
        · 
          have h4 : 4 ∣ m := by rw [show (4 : ℕ) = 2 ^ v by rw [hv]; norm_num]; exact hpv
          have hz4 : ((z : ℤ) : ZMod 4) = 3 := by
            have := (ZMod.intCast_eq_intCast_iff z (1 + 2 ^ (v - 1)) 4).2
              (by rw [show ((4 : ℕ) : ℤ) = 2 ^ v by rw [hv]; norm_num]; exact hzv)
            rw [this, hv]; push_cast; rfl
          have hl4 := hlreld 4 h4
          rw [hz4] at hl4
          have : ((l : ℕ) : ZMod 4) = 0 := by
            rw [hl4, show (3 + 1 : ZMod 4) = 0 by decide, mul_zero]
          rw [ZMod.natCast_eq_zero_iff] at this
          have := Nat.dvd_gcd h4 this
          rw [hgi] at this; norm_num at this
        · exact hg4 (by simpa using hgi)
    · by_cases hg2 : m.gcd l = 2
      · 
        have hg2' : x ≡ y * (1 + 2 ^ (v - 1)) [MOD 2 ^ v] := by
          have hr := cast_rel hpv hzm
          have hzz := (ZMod.intCast_eq_intCast_iff z (1 + 2 ^ (v - 1)) (2 ^ v)).2
            (by push_cast; exact hzv)
          rw [hzz] at hr
          rw [← ZMod.natCast_eq_natCast_iff, ← hr]; push_cast; ring
        exact Erdos634.LemmaSR2a.lemmaR2a hp7 hr hpm (v := v) (m' := m') hv3 hmm' (by omega) a e hP x y l himg hsum
          hxf.2.1 hyf.2.1 hpl hxm hym hg2 hxy hβ hxym' hg2'
      · refine finish (Erdos634.LemmaSL.lemmaL hp7 hr hpm (q := 2) (v := v) (v' := v - 1) (m' := m')
          (Or.inl rfl) (by omega) h2m' hmm' hm4 (Or.inr ⟨rfl, rfl, hv3⟩) a e hP x y hx hy hxy 1
          (Or.inl rfl) hβ1 hsep hN z hz (by exact_mod_cast hbad) ?_)
        have hf2 : 2 ^ (v - 1) * m' ∣ m := by
          rw [hmm']; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _
        refine hdie_of _ hf2 (fun h => ?_)
        have hmf : m / (2 ^ (v - 1) * m') = 2 := by
          rw [hmm', show v = (v - 1) + 1 by omega, pow_succ]
          rw [show 2 ^ (v - 1) * 2 * m' = 2 * (2 ^ (v - 1) * m') by ring]
          exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num))
            (fun h0 => by rw [h0, mul_zero] at hmm'; exact hm0 hmm')))
        rw [hmf] at h
        rcases (Nat.dvd_prime Nat.prime_two).1 h with h | h
        · exact hgcd1 h
        · exact hg2 h

end R1F2

theorem consequence_R1F2c_168 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 24), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 113, 54] : Fin 3 → ℕ) j) = 0) :
    classSum ![1, 113, 54] e 1 = 0 ∧ classSum ![1, 113, 54] e 113 = 0 ∧
      classSum ![1, 113, 54] e 54 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfp : fullPts 7 24 (![1, 113, 54] : Fin 3 → ℕ) = {1, 113} := by decide
  exact lemmaR1F2 (p := 7) (r := 1) (m := 24) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ e hP 1 113 54 (by decide) (by norm_num) (by rw [hfp]; decide)
    (by rw [hfp]; decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem consequence_R1F2o_56 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 8), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![29, 1, 26] : Fin 3 → ℕ) j) = 0) :
    classSum ![29, 1, 26] e 29 = 0 ∧ classSum ![29, 1, 26] e 1 = 0 ∧
      classSum ![29, 1, 26] e 26 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfp : fullPts 7 8 (![29, 1, 26] : Fin 3 → ℕ) = {29, 1} := by decide
  exact lemmaR1F2 (p := 7) (r := 1) (m := 8) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ e hP 29 1 26 (by decide) (by norm_num) (by rw [hfp]; decide)
    (by rw [hfp]; decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

end Erdos634.LemmaSR1F2
end PackMod_29_01

section PackMod_29_02
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSEven

open DirichletCharacter
open Erdos634.LemmaS (relSpace trivSpace)
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSPhi (dm)
open Erdos634.LemmaSElim (classSum lemmaElim)
open Erdos634.LemmaSIso (fpc)
open Erdos634.LemmaSEvenT (Phi5)
open Erdos634.LemmaSEvenComp
open Erdos634.LemmaSEvenTop
open Erdos634.LemmaSEvenD

theorem exists_ijk (a : Fin 3 → ℕ) (hs : (HMod.hMod ((a 0 + a 1 + a 2)) (2)) = 0)
    (h2 : ¬ (2 ∣ a 0 ∧ 2 ∣ a 1 ∧ 2 ∣ a 2)) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (HMod.hMod (a i) (2)) = 1 ∧ (HMod.hMod (a j) (2)) = 1 ∧ (HMod.hMod (a k) (2)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (a 0) with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one (a 1) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (a 2) with h3 | h3
  · exact absurd ⟨Nat.dvd_of_mod_eq_zero h0, Nat.dvd_of_mod_eq_zero h1, Nat.dvd_of_mod_eq_zero h3⟩ h2
  · omega
  · omega
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h3, h0⟩
  · omega
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h3, h1⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h3⟩
  · omega

theorem sum3q (f : Fin 3 → ℚ) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ t, f t = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | (simp [Fin.sum_univ_three]; done) | (simp [Fin.sum_univ_three]; ring)

theorem fin3_cover (t i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t = i ∨ t = j ∨ t = k := by
  revert t i j k; decide

section Full
variable {p r m m' : ℕ} [hp : Fact p.Prime] [NeZero m] [NeZero m']

theorem fullEven (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hexc : ¬ (r = 1 ∧ m' = 3 ∧ p < 13)) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (hpos : ∀ t, 0 < a t) (hsum : a 0 + a 1 + a 2 = p ^ r * m)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x : ℕ) (hx : x ∈ univ.image a) (hpx : ¬ p ∣ x) (hxm : x.Coprime m') :
    classSum a e x = 0 := by
  have hdvd : m' ∣ m := Dvd.intro_left 2 hm.symm
  have hs2 : (HMod.hMod ((a 0 + a 1 + a 2)) (2)) = 0 := by
    rw [hsum, hm]; simp [Nat.mul_mod]
  have h2 : ¬ (2 ∣ a 0 ∧ 2 ∣ a 1 ∧ 2 ∣ a 2) := by
    rintro ⟨h0, h1, h3⟩
    have := Nat.dvd_gcd h0 (Nat.dvd_gcd h1 h3)
    rw [hgcd] at this; omega
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := exists_ijk a hs2 h2
  
  have hm'4 : (HMod.hMod (m') (4)) ≠ 2 := by omega
  obtain ⟨η, hη, hcase⟩ : ∃ η : DirichletCharacter ℂ m', η.IsPrimitive ∧
      (2 ≤ r ∨ (r = 1 ∧ (η.Even ∨ ∃ P : Finset (ZMod (p ^ r)),
        (∀ v : ZMod (p ^ r), IsUnit v → (PhiTop p r m' η a e i j k v ≠ 0 ∨
          PhiTop p r m' η a e i j k (-v) ≠ 0) → v ∈ P) ∧ P.card < p - 1))) := by
    by_cases hr2 : 2 ≤ r
    · obtain ⟨η, hη⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne m') hm'4
      exact ⟨η, hη, Or.inl hr2⟩
    have hr1 : r = 1 := by omega
    by_cases h3 : m' = 3
    · obtain ⟨η, hη⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne m') hm'4
      have hp13 : 13 ≤ p := by
        by_contra hlt; exact hexc ⟨hr1, h3, by omega⟩
      refine ⟨η, hη, Or.inr ⟨hr1, Or.inr ⟨(
        [2 * ((2 : ZMod (p ^ r))⁻¹ * a i), -(2 * ((2 : ZMod (p ^ r))⁻¹ * a i)),
         (2 : ZMod (p ^ r))⁻¹ * a i, -((2 : ZMod (p ^ r))⁻¹ * a i),
         2 * ((2 : ZMod (p ^ r))⁻¹ * a j), -(2 * ((2 : ZMod (p ^ r))⁻¹ * a j)),
         (2 : ZMod (p ^ r))⁻¹ * a j, -((2 : ZMod (p ^ r))⁻¹ * a j),
         ((a k / 2 : ℕ) : ZMod (p ^ r)), -((a k / 2 : ℕ) : ZMod (p ^ r))]).toFinset, ?_, ?_⟩⟩⟩
      · intro v _ hv
        rw [List.mem_toFinset]
        rcases hv with hv | hv
        · rcases PhiTop_supp hp7 η a e i j k v hv with h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> simp
        · rcases PhiTop_supp hp7 η a e i j k (-v) hv with h1 | h1 | h1 | h1 | h1 <;>
            rw [← neg_neg v, h1] <;> simp
      · exact lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega)
    · obtain ⟨η, hη, hev⟩ := (Erdos634.LemmaSParity.exists_even_primitive_iff (NeZero.ne m')
        hm'4).2 ⟨h3, by omega⟩
      exact ⟨η, hη, Or.inr ⟨hr1, Or.inl hev⟩⟩
  have hsym := top_sym hp7 hr hpm hm hodd hdvd hη a e hP i j k hij hik hjk hi hj hk hcase
  obtain ⟨hk0, hT⟩ := top_T hp7 hr hpm hm hodd hdvd hη a e hsum i j k hij hik hjk hk hsym
  
  have hηne : ∀ b : ℕ, b.Coprime m' → η (b : ZMod m') ≠ 0 := by
    intro b hb
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b m').2 hb
    rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hcodd : ∀ t, (HMod.hMod (a t) (2)) = 1 → ¬ p ∣ a t ∧ (a t).Coprime m' →
      cT p m' η a e t = (e t : ℂ) * η (a t : ZMod m') := by
    intro t ht hf; unfold cT; rw [if_pos hf, if_pos ht]
  have hcnf : ∀ t, ¬ (¬ p ∣ a t ∧ (a t).Coprime m') → cT p m' η a e t = 0 := by
    intro t hf; unfold cT; rw [if_neg hf]
  have hzero : ∀ t, (HMod.hMod (a t) (2)) = 1 → ¬ p ∣ a t ∧ (a t).Coprime m' → cT p m' η a e t = 0 →
      e t = 0 := by
    intro t ht hf h0
    rw [hcodd t ht hf] at h0
    exact_mod_cast (mul_eq_zero.1 h0).resolve_right (hηne _ hf.2)
  
  have hcs : classSum a e x = (if a i = x then e i else 0) + (if a j = x then e j else 0) +
      (if a k = x then e k else 0) := by
    unfold classSum; rw [sum_filter, sum3q _ i j k hij hik hjk]
  have hfx : ¬ p ∣ x ∧ x.Coprime m' := ⟨hpx, hxm⟩
  rw [hcs]
  by_cases hkx : a k = x
  · 
    have hix : a i ≠ x := fun h => by omega
    have hjx : a j ≠ x := fun h => by omega
    rw [if_neg hix, if_neg hjx, if_pos hkx]
    have hf : ¬ p ∣ a k ∧ (a k).Coprime m' := hkx ▸ hfx
    have hk' : ¬ (HMod.hMod (a k) (2)) = 1 := by omega
    unfold cT at hk0
    rw [if_pos hf, if_neg hk'] at hk0
    have hb : (a k / 2).Coprime m' :=
      Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk))) hf.2
    simp only [zero_add]
    exact_mod_cast (mul_eq_zero.1 hk0).resolve_right (hηne _ hb)
  rw [if_neg hkx, add_zero]
  by_cases hix : a i = x <;> by_cases hjx : a j = x
  · 
    have hfi : ¬ p ∣ a i ∧ (a i).Coprime m' := hix ▸ hfx
    have hfj : ¬ p ∣ a j ∧ (a j).Coprime m' := hjx ▸ hfx
    rw [if_pos hix, if_pos hjx]
    have hij' : a i = a j := hix.trans hjx.symm
    rcases hT with ⟨h1, h2⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · rw [hzero i hi hfi h1, hzero j hj hfj h2, add_zero]
    · rw [hcodd i hi hfi, hcodd j hj hfj, show (a j : ZMod m') = a i by rw [hij']] at h
      have : (((e i : ℚ) : ℂ) + (e j : ℚ)) * η (a i : ZMod m') = 0 := by linear_combination h
      exact_mod_cast (mul_eq_zero.1 this).resolve_right (hηne _ hfi.2)
    · exfalso
      rw [hij'] at h
      have h2u := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
      haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
      have hju : IsUnit ((a j : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime _ _).2
        (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hfj.1).symm)
      have : ((2 : ℕ) : ZMod (p ^ r)) * a j = 0 := by push_cast; linear_combination h
      exact (h2u.mul hju).ne_zero this
  · 
    have hfi : ¬ p ∣ a i ∧ (a i).Coprime m' := hix ▸ hfx
    rw [if_pos hix, if_neg hjx, add_zero]
    by_cases hfj : ¬ p ∣ a j ∧ (a j).Coprime m'
    · have hne : a i ≠ a j := fun h => hjx (h ▸ hix)
      rcases hT with ⟨h1, -⟩ | ⟨hβ, -⟩ | ⟨hβ, -⟩
      · exact hzero i hi hfi h1
      · exact (lemmaD1 hp7 hr hpm hm hodd hdvd a e hpos hsum hP i j k hij hik hjk hi hj hk hfi hfj
          hβ hne).1
      · exact (lemmaD2 hp7 hr hpm hm hodd hdvd a e hpos hsum hP i j k hij hik hjk hi hj hk hfi hfj
          hβ).1
    · have hcj := hcnf j hfj
      rcases hT with ⟨h1, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact hzero i hi hfi h1
      · exact hzero i hi hfi (by rw [hcj, add_zero] at h; exact h)
      · exact hzero i hi hfi (by rw [hcj, mul_zero] at h; exact h)
  · 
    have hfj : ¬ p ∣ a j ∧ (a j).Coprime m' := hjx ▸ hfx
    rw [if_neg hix, if_pos hjx, zero_add]
    by_cases hfi : ¬ p ∣ a i ∧ (a i).Coprime m'
    · have hne : a i ≠ a j := fun h => hix (h ▸ hjx)
      rcases hT with ⟨-, h2⟩ | ⟨hβ, -⟩ | ⟨hβ, -⟩
      · exact hzero j hj hfj h2
      · exact (lemmaD1 hp7 hr hpm hm hodd hdvd a e hpos hsum hP i j k hij hik hjk hi hj hk hfi hfj
          hβ hne).2
      · exact (lemmaD2 hp7 hr hpm hm hodd hdvd a e hpos hsum hP i j k hij hik hjk hi hj hk hfi hfj
          hβ).2
    · have hci := hcnf i hfi
      have hη1 : η (-1) ≠ 0 := by
        rcases η.even_or_odd with h | h
        · rw [show η (-1) = 1 from h]; exact one_ne_zero
        · rw [show η (-1) = -1 from h]; norm_num
      rcases hT with ⟨-, h2⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact hzero j hj hfj h2
      · exact hzero j hj hfj (by rw [hci, zero_add] at h; exact h)
      · rw [hci] at h
        exact hzero j hj hfj ((mul_eq_zero.1 h.symm).resolve_left hη1)
  · 
    exfalso
    obtain ⟨t, -, ht⟩ := mem_image.1 hx
    have : t = i ∨ t = j ∨ t = k := fin3_cover t i j k hij hik hjk
    rcases this with rfl | rfl | rfl
    · exact hix ht
    · exact hjx ht
    · exact hkx ht

end Full

theorem cop_of_fpc {m m' x : ℕ} (hm : m = 2 * m') (hodd : (HMod.hMod (m') (2)) = 1) (hm'0 : 0 < m')
    (h : fpc m ∣ dm m x) : x.Coprime m' := by
  have hfpc : fpc m = m' := by
    unfold fpc; rw [if_pos (by omega), hm, Nat.mul_div_cancel_left m' (by norm_num)]
  rw [hfpc] at h
  have hg : m.gcd x ∣ m := Nat.gcd_dvd_left _ _
  obtain ⟨t, ht⟩ := h
  have h1 : m = m' * t * m.gcd x := by
    unfold dm at ht; rw [← ht, Nat.div_mul_cancel hg]
  have h2 : m.gcd x * t = 2 := by
    have : m' * (m.gcd x * t) = m' * 2 := by
      rw [show m' * (m.gcd x * t) = m' * t * m.gcd x by ring, ← h1, hm]; ring
    exact Nat.eq_of_mul_eq_mul_left hm'0 this
  have hg2 : m.gcd x ∣ 2 := Dvd.intro t h2
  have hdvd : m' ∣ m := Dvd.intro_left 2 hm.symm
  have hd1 : x.gcd m' ∣ m.gcd x :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right x m') hdvd) (Nat.gcd_dvd_left x m')
  rcases (Nat.dvd_prime Nat.prime_two).1 (dvd_trans hd1 hg2) with h | h
  · exact h
  · have : 2 ∣ m' := h ▸ Nat.gcd_dvd_right x m'
    omega

theorem lemmaS_even {p r m : ℕ} [hp : Fact p.Prime] [NeZero m] (hp7 : 7 ≤ p) (hr : 1 ≤ r)
    (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) = 2)
    (a : Fin 3 → ℕ) (hpos : ∀ i, 0 < a i) (hsum : ∑ i, a i = p ^ r * m)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    relSpace (p ^ r * m) a = trivSpace (p ^ r * m) a := by
  haveI : NeZero (p ^ r * m) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (NeZero.ne m)⟩
  have hsum3 : a 0 + a 1 + a 2 = p ^ r * m := by rw [← hsum, Fin.sum_univ_three]
  by_cases hexc : r = 1 ∧ m / 2 = 3 ∧ p < 13
  · obtain ⟨rfl, h3, hp13⟩ := hexc
    have hm6 : m = 6 := by omega
    subst hm6
    have hp' : p = 7 ∨ p = 11 := by
      have := hp.out
      interval_cases p <;> first | (left; rfl) | (right; rfl) | (exfalso; revert this; decide)
    have hn : p ^ 1 * 6 = 21 ∨ p ^ 1 * 6 = 28 ∨ p ^ 1 * 6 = 42 ∨ p ^ 1 * 6 = 66 := by
      rcases hp' with rfl | rfl <;> norm_num
    exact Erdos634.LemmaS.lemmaS_finite hn a hpos hsum hgcd
  set m' := m / 2 with hm'_def
  have hm : m = 2 * m' := by omega
  have hodd : (HMod.hMod (m') (2)) = 1 := by omega
  haveI : NeZero m' := ⟨by omega⟩
  have hgcd' : univ.gcd a = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (Finset.gcd_dvd (mem_univ 0))
      (Nat.dvd_gcd (Finset.gcd_dvd (mem_univ 1)) (Finset.gcd_dvd (mem_univ 2)))
  refine Erdos634.LemmaSR.lemmaR a hpos hsum hgcd hp.out
    (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m) (fun e he j hpj => ?_)
  have hcrit := (Erdos634.LemmaSC.mem_relSpace_iff_odd a e).1 he
  have hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0 := fun χ ho _ => hcrit χ ho
  have hall := lemmaElim hp7 hr hpm a e hsum3 hgcd' hP (fun x hx hpx hfull =>
    fullEven hp7 hr hpm hm hodd hexc a e hpos hsum3 hgcd hP x hx hpx
      (cop_of_fpc hm hodd (by omega) hfull)) (a j) (mem_image_of_mem a (mem_univ j)) hpj
  unfold classSum at hall
  rw [filter_filter]
  rw [← hall]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [h]; exact hpj, h⟩

theorem instance_70 : relSpace (7 ^ 1 * 10) ![3, 33, 34] = trivSpace (7 ^ 1 * 10) ![3, 33, 34] := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaS_even (p := 7) (r := 1) (m := 10) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ (by decide) (by decide) (by decide)

theorem instance_98 : relSpace (7 ^ 2 * 2) ![1, 3, 94] = trivSpace (7 ^ 2 * 2) ![1, 3, 94] := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaS_even (p := 7) (r := 2) (m := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ (by decide) (by decide) (by decide)

theorem witness_D2 : ((fun _ => 0 : Fin 3 → ℚ) 0 = 0) ∧ ((fun _ => 0 : Fin 3 → ℚ) 1 = 0) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaD2 (p := 7) (r := 1) (m := 10) (m' := 5) (by norm_num) le_rfl (by norm_num) rfl rfl
    (by norm_num) ![3, 53, 14] (fun _ => 0) (by decide) (by decide) (fun χ _ _ => by simp)
    0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by decide)

theorem witness_D1 : ((fun _ => 0 : Fin 3 → ℚ) 0 = 0) ∧ ((fun _ => 0 : Fin 3 → ℚ) 1 = 0) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaD1 (p := 7) (r := 1) (m := 10) (m' := 5) (by norm_num) le_rfl (by norm_num) rfl rfl
    (by norm_num) ![1, 29, 40] (fun _ => 0) (by decide) (by decide) (fun χ _ _ => by simp)
    0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by decide) (by decide)

theorem witness_D1_descent :
    ((fun _ => 0 : Fin 3 → ℚ) 0 = 0) ∧ ((fun _ => 0 : Fin 3 → ℚ) 1 = 0) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaD1 (p := 7) (r := 1) (m := 30) (m' := 15) (by norm_num) le_rfl (by norm_num) rfl rfl
    (by norm_num) ![1, 71, 138] (fun _ => 0) (by decide) (by decide) (fun χ _ _ => by simp)
    0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by decide) (by decide)

end Erdos634.LemmaSEven
end PackMod_29_02

section PackMod_29_03
open scoped Classical

namespace Erdos634.Geometry

open Real

variable {N : ℕ}

noncomputable def CongruentDissection.eType (D : CongruentDissection N) (e : Fin N × Fin 3) :
    Fin 3 :=
  (D.eLen_mem e).choose

theorem CongruentDissection.eLen_eType (D : CongruentDissection N) (e : Fin N × Fin 3) :
    D.eLen e = D.model.oppLen (D.eType e) :=
  (D.eLen_mem e).choose_spec

noncomputable def CongruentDissection.sideCountT (D : CongruentDissection N) (i k : Fin 3) : ℕ :=
  ((D.sideEdges (i + 1)).filter (fun e => D.eType e = k)).card

theorem CongruentDissection.sideCountT_sum (D : CongruentDissection N) (i : Fin 3) :
    ∑ k, (D.sideCountT i k : ℝ) * D.model.oppLen k = D.target.oppLen i := by
  have hlen := D.toDissection.side_len_sum (i + 1)
  have hopp : D.target.oppLen i = dist (D.target.pts (i + 1)) (D.target.pts (i + 1 + 1)) := by
    unfold Tri.oppLen
    rw [show i + 1 + 1 = i + 2 by fin_cases i <;> rfl]
  rw [hopp, ← hlen]
  have hsplit : ∀ e ∈ D.sideEdges (i + 1), D.eLen e
      = ∑ k, if D.eType e = k then D.model.oppLen k else 0 := by
    intro e _
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    exact D.eLen_eType e
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold CongruentDissection.sideCountT
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem Row2.sideCountT_eigen (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k) (i : Fin 3) :
    ∑ j, (D.sideCountT i j : ℝ) * D.model.oppLen j = μ * D.model.oppLen i := by
  rw [D.sideCountT_sum i, hside i]

theorem Row2.lemmaK_general (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k) (hN : ¬ IsSquare N) :
    μ ^ 2 = N ∧
      ¬ ((∃ r : ℚ, D.model.oppLen 0 = r * D.model.oppLen 2) ∧
        (∃ r : ℚ, D.model.oppLen 1 = r * D.model.oppLen 2)) ∧
      ∀ k, Row2.QMu μ (Real.cos (D.model.angleAt k)) := by
  obtain ⟨hμ, hp⟩ := Row2.mu_irrational D μ hside hN
  have hDv := Row2.sideCountT_eigen D μ hside
  obtain ⟨-, -, knot⟩ := Row2.lemmaK D.sideCountT D.model.oppLen D.model.oppLen_pos hμ hp hDv
  obtain ⟨c0, c1, c2⟩ :=
    Row2.lemmaK_cos D.sideCountT D.model.oppLen D.model.oppLen_pos hμ hp hDv
  refine ⟨by exact_mod_cast hp, knot, fun k => ?_⟩
  have hpos := D.model.oppLen_pos
  have hcos : ∀ k, Real.cos (D.model.angleAt k)
      = (D.model.oppLen (k + 1) ^ 2 + D.model.oppLen (k + 2) ^ 2 - D.model.oppLen k ^ 2)
        / (2 * D.model.oppLen (k + 1) * D.model.oppLen (k + 2)) := by
    intro k
    have hl := D.model.lawCos k
    have hne : 2 * D.model.oppLen (k + 1) * D.model.oppLen (k + 2) ≠ 0 :=
      (mul_pos (mul_pos two_pos (hpos _)) (hpos _)).ne'
    rw [eq_div_iff hne]
    linarith
  rw [hcos k]
  fin_cases k
  · exact c0
  · exact c1
  · exact c2

theorem Row2.fin3_pairs : ∀ a b : Fin 3, a ≠ b →
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
      (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide

theorem Row2.fin3_triples : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b →
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by decide

theorem Tri.angleAt_add_lt (T : Tri) {i j : Fin 3} (hij : i ≠ j) :
    T.angleAt i + T.angleAt j < π := by
  have hsum := T.angleAt_sum
  have h0 := T.angleAt_pos' 0
  have h1 := T.angleAt_pos' 1
  have h2 := T.angleAt_pos' 2
  rcases Row2.fin3_pairs i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem Tri.angle_eq_of_oppLen_eq (T : Tri) {i j : Fin 3} (hij : i ≠ j)
    (h : T.oppLen i = T.oppLen j) : T.angleAt i = T.angleAt j := by
  have hs := T.lawSin i j
  rw [h] at hs
  have hsin : Real.sin (T.angleAt i) = Real.sin (T.angleAt j) :=
    mul_right_cancel₀ (T.oppLen_pos j).ne' hs
  have hlt := T.angleAt_add_lt hij
  have hi0 := T.angleAt_pos' i
  have hj0 := T.angleAt_pos' j
  by_contra hne
  have hsub := Real.sin_sub_sin (T.angleAt i) (T.angleAt j)
  rw [hsin, sub_self] at hsub
  have hc : 0 < Real.cos ((T.angleAt i + T.angleAt j) / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hs0 : Real.sin ((T.angleAt i - T.angleAt j) / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt' | hgt
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero hs0) hc.ne' hsub.symm

theorem Row2.third_angle (θ : Fin 3 → ℝ) (hsum : θ 0 + θ 1 + θ 2 = π) {i j l : Fin 3}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) : θ l = π - θ i - θ j := by
  rcases Row2.fin3_triples i j l hij hli hlj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith

theorem Row2.lemmaE_abs (θ : Fin 3 → ℝ) (hsum : θ 0 + θ 1 + θ 2 = π)
    (hQ : ∀ k, (∃ r : ℚ, θ k = r * π) → θ k = π / 3 ∨ θ k = π / 2 ∨ θ k = π * (2 / 3))
    (hneq : ¬ ∀ k, θ k = π / 3)
    (hπ : ∃ y ∈ AddSubgroup.closure ({θ 0, θ 1, π} : Set ℝ), π = 2 * y)
    {i j : Fin 3} (hij : i ≠ j) (k : ℕ) : θ j ≠ k * θ i := by
  intro hjk
  set H : AddSubgroup ℝ := AddSubgroup.zmultiples (θ i) ⊔ AddSubgroup.zmultiples π with hH
  have mem : ∀ a b : ℤ, (a : ℝ) * θ i + b * π ∈ H := by
    intro a b
    refine AddSubgroup.mem_sup.mpr ⟨a * θ i, ?_, b * π, ?_, rfl⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a, by rw [zsmul_eq_mul]⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨b, by rw [zsmul_eq_mul]⟩
  have hall : ∀ l, θ l ∈ H := by
    intro l
    by_cases hli : l = i
    · rw [hli]; simpa using mem 1 0
    by_cases hlj : l = j
    · rw [hlj, hjk]; simpa using mem k 0
    · rw [Row2.third_angle θ hsum hij hli hlj, hjk]
      have := mem (-(k : ℤ) - 1) 1
      convert this using 1
      push_cast; ring
  have hle : AddSubgroup.closure ({θ 0, θ 1, π} : Set ℝ) ≤ H := by
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hall 0
    · exact hall 1
    · simpa using mem 0 1
  obtain ⟨y, hyΛ, hy⟩ := hπ
  obtain ⟨u, hu, w, hw, huw⟩ := AddSubgroup.mem_sup.mp (hle hyΛ)
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
  rw [zsmul_eq_mul, zsmul_eq_mul] at huw
  rw [← huw] at hy
  have hm : m ≠ 0 := by
    rintro rfl
    have h0 : (1 - 2 * (n : ℝ)) * π = 0 := by push_cast at hy; linear_combination hy
    have h1 : (1 : ℝ) - 2 * n = 0 := (mul_eq_zero.mp h0).resolve_right Real.pi_ne_zero
    have h2 : (1 : ℤ) - 2 * n = 0 := by exact_mod_cast h1
    omega
  have hm' : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hm)
  have hφrat : θ i = (((1 - 2 * n : ℤ) : ℚ) / (2 * m) : ℚ) * π := by
    have e : (2 * (m : ℝ)) * θ i = (1 - 2 * n) * π := by linear_combination (-1 : ℝ) * hy
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hm']
    linear_combination e
  have hrat : ∀ l, ∃ r : ℚ, θ l = r * π := by
    intro l
    obtain ⟨u', hu', w', hw', huw'⟩ := AddSubgroup.mem_sup.mp (hall l)
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu'
    obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw'
    rw [zsmul_eq_mul, zsmul_eq_mul, hφrat] at huw'
    exact ⟨a * (((1 - 2 * n : ℤ) : ℚ) / (2 * m)) + b, by rw [← huw']; push_cast; ring⟩
  have hge : ∀ l, π / 3 ≤ θ l := by
    intro l
    rcases hQ l (hrat l) with h | h | h <;> rw [h] <;> linarith [Real.pi_pos]
  apply hneq
  have h0 := hge 0
  have h1 := hge 1
  have h2 := hge 2
  intro l
  have e0 : θ 0 = π / 3 := by linarith
  have e1 : θ 1 = π / 3 := by linarith
  have e2 : θ 2 = π / 3 := by linarith
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by fin_cases l <;> simp) with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

theorem Row2.lemmaE (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k)
    (hN : N.Prime) (hN4 : (HMod.hMod (N) (4)) = 3) (hN7 : 7 ≤ N)
    (hπ : ∃ y ∈ AddSubgroup.closure ({D.model.angleAt 0, D.model.angleAt 1, π} : Set ℝ),
      π = 2 * y) :
    (∀ i j : Fin 3, i ≠ j → ∀ k : ℕ, D.model.angleAt j ≠ k * D.model.angleAt i) ∧
      (∀ i j : Fin 3, i ≠ j → D.model.oppLen i ≠ D.model.oppLen j) := by
  have hsq : ¬ IsSquare N := hN.prime.not_isSquare
  obtain ⟨hμ2, hknot, hcos⟩ := Row2.lemmaK_general D μ hside hsq
  have hsum := D.model.angleAt_sum
  have hQ : ∀ k, (∃ r : ℚ, D.model.angleAt k = r * π) →
      D.model.angleAt k = π / 3 ∨ D.model.angleAt k = π / 2 ∨ D.model.angleAt k = π * (2 / 3) := by
    intro k hr
    have hk0 := D.model.angleAt_pos' k
    have hkπ : D.model.angleAt k < π := by
      have h0 := D.model.angleAt_pos' 0
      have h1 := D.model.angleAt_pos' 1
      have h2 := D.model.angleAt_pos' 2
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
        linarith
    exact Row2.lemmaQ hN hN4 hN7 hμ2 hr hk0 hkπ (hcos k)
  have hneq : ¬ ∀ k, D.model.angleAt k = π / 3 := by
    intro hall
    have hsin : Real.sin (π / 3) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hs : ∀ i j, D.model.oppLen i = D.model.oppLen j := by
      intro i j
      have h := D.model.lawSin i j
      rw [hall i, hall j] at h
      exact (mul_left_cancel₀ hsin h).symm
    exact hknot ⟨⟨1, by rw [hs 0 2]; simp⟩, ⟨1, by rw [hs 1 2]; simp⟩⟩
  have hE : ∀ i j : Fin 3, i ≠ j → ∀ k : ℕ, D.model.angleAt j ≠ k * D.model.angleAt i :=
    fun i j hij k => Row2.lemmaE_abs D.model.angleAt hsum hQ hneq hπ hij k
  refine ⟨hE, fun i j hij hl => ?_⟩
  have := D.model.angle_eq_of_oppLen_eq hij hl
  exact hE i j hij 1 (by rw [this]; simp)

end Erdos634.Geometry
end PackMod_29_03

section PackMod_29_04
namespace Erdos634.SixPlacements

open Erdos634.Geometry Erdos634.PlacementCompleteness

noncomputable def placeThird (v d : Plane) (ℓ₁ ℓ₂ ℓ₃ : ℝ) : Plane :=
  v + ((ℓ₁ ^ 2 + ℓ₂ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₁)) • d
    + Real.sqrt (ℓ₂ ^ 2 - ((ℓ₁ ^ 2 + ℓ₂ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₁)) ^ 2) • perp d

theorem dist_smul_unit (v d : Plane) (hunit : d 0 ^ 2 + d 1 ^ 2 = 1) {c : ℝ} (hc : 0 < c) :
    dist v (v + c • d) = c := by
  have hsq : dist v (v + c • d) ^ 2 = c ^ 2 := by
    rw [dist_sq_coord]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination c ^ 2 * hunit
  nlinarith [dist_nonneg (x := v) (y := v + c • d)]

theorem third_vertex (v d w : Plane) (hunit : d 0 ^ 2 + d 1 ^ 2 = 1) (ℓ₁ ℓ₂ ℓ₃ : ℝ)
    (hℓ₁ : 0 < ℓ₁) (h₂ : dist w v = ℓ₂) (h₃ : dist w (v + ℓ₁ • d) = ℓ₃)
    (hccw : 0 < cross d (w - v)) :
    w = placeThird v d ℓ₁ ℓ₂ ℓ₃ := by
  set P := d 0 * (w 0 - v 0) + d 1 * (w 1 - v 1) with hP
  set Q := cross d (w - v) with hQ
  have hQ' : Q = d 0 * (w 1 - v 1) - d 1 * (w 0 - v 0) := by
    rw [hQ]; simp [cross]
  
  have hdec : w = v + P • d + Q • perp d := by
    refine plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero, hP, hQ']
      linear_combination (-(w 0 - v 0)) * hunit
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_one, hP, hQ']
      linear_combination (-(w 1 - v 1)) * hunit
  
  have e₂ : P ^ 2 + Q ^ 2 = ℓ₂ ^ 2 := by
    rw [← h₂, dist_sq_coord, hP, hQ']
    linear_combination ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2) * hunit
  have e₃ : (P - ℓ₁) ^ 2 + Q ^ 2 = ℓ₃ ^ 2 := by
    rw [← h₃, dist_sq_coord, hP, hQ']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 - ℓ₁ ^ 2) * hunit
  have hPval : P = (ℓ₁ ^ 2 + ℓ₂ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₁) := by
    rw [eq_div_iff (by positivity)]
    linear_combination e₂ - e₃
  have hQval : Real.sqrt (ℓ₂ ^ 2 - ((ℓ₁ ^ 2 + ℓ₂ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₁)) ^ 2) = Q := by
    rw [← hPval, show ℓ₂ ^ 2 - P ^ 2 = Q ^ 2 by linarith]
    exact Real.sqrt_sq hccw.le
  rw [placeThird, hQval, ← hPval]
  exact hdec

theorem sides_perm_of_congruent {T M : Tri} (h : T.Congruent M) {a b c : ℝ}
    (hMa : dist (M.pts 0) (M.pts 1) = a) (hMb : dist (M.pts 1) (M.pts 2) = b)
    (hMc : dist (M.pts 0) (M.pts 2) = c)
    (k₀ k₁ k₂ : Fin 3) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    (dist (T.pts k₀) (T.pts k₁) = a ∧ dist (T.pts k₀) (T.pts k₂) = c ∧ dist (T.pts k₁) (T.pts k₂) = b) ∨
    (dist (T.pts k₀) (T.pts k₁) = c ∧ dist (T.pts k₀) (T.pts k₂) = a ∧ dist (T.pts k₁) (T.pts k₂) = b) ∨
    (dist (T.pts k₀) (T.pts k₁) = a ∧ dist (T.pts k₀) (T.pts k₂) = b ∧ dist (T.pts k₁) (T.pts k₂) = c) ∨
    (dist (T.pts k₀) (T.pts k₁) = b ∧ dist (T.pts k₀) (T.pts k₂) = a ∧ dist (T.pts k₁) (T.pts k₂) = c) ∨
    (dist (T.pts k₀) (T.pts k₁) = c ∧ dist (T.pts k₀) (T.pts k₂) = b ∧ dist (T.pts k₁) (T.pts k₂) = a) ∨
    (dist (T.pts k₀) (T.pts k₁) = b ∧ dist (T.pts k₀) (T.pts k₂) = c ∧ dist (T.pts k₁) (T.pts k₂) = a) := by
  obtain ⟨σ, hσ⟩ := h.dist_eq
  have e1 := hσ k₀ k₁
  have e2 := hσ k₀ k₂
  have e3 := hσ k₁ k₂
  have n01 : σ k₀ ≠ σ k₁ := fun e => h01 (σ.injective e)
  have n02 : σ k₀ ≠ σ k₂ := fun e => h02 (σ.injective e)
  have n12 : σ k₁ ≠ σ k₂ := fun e => h12 (σ.injective e)
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin (σ k₀) with h0 | h0 | h0 <;> rcases hfin (σ k₁) with h1 | h1 | h1 <;>
    rcases hfin (σ k₂) with h2 | h2 | h2 <;>
    rw [h0, h1] at n01 <;> rw [h0, h2] at n02 <;> rw [h1, h2] at n12 <;>
    first
    | exact absurd rfl n01
    | exact absurd rfl n02
    | exact absurd rfl n12
    | (rw [h0, h1] at e1; rw [h0, h2] at e2; rw [h1, h2] at e3
       try simp only [dist_comm (M.pts 1) (M.pts 0), dist_comm (M.pts 2) (M.pts 0),
         dist_comm (M.pts 2) (M.pts 1)] at e1 e2 e3
       simp only [hMa, hMb, hMc] at e1 e2 e3
       first
       | exact Or.inl ⟨e1, e2, e3⟩
       | exact Or.inr (Or.inl ⟨e1, e2, e3⟩)
       | exact Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩))
       | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩)))
       | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩))))
       | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3⟩)))))

theorem six_placements {T M : Tri} (h : T.Congruent M) {a b c : ℝ}
    (hMa : dist (M.pts 0) (M.pts 1) = a) (hMb : dist (M.pts 1) (M.pts 2) = b)
    (hMc : dist (M.pts 0) (M.pts 2) = c)
    {v d : Plane} (hunit : d 0 ^ 2 + d 1 ^ 2 = 1)
    {k₀ k₁ k₂ : Fin 3} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hk₀ : T.pts k₀ = v) {c' : ℝ} (hc' : 0 < c') (hk₁ : T.pts k₁ = v + c' • d)
    (hk₂ : 0 < cross d (T.pts k₂ - v)) :
    (T.pts k₁ = v + a • d ∧ T.pts k₂ = placeThird v d a c b) ∨
    (T.pts k₁ = v + c • d ∧ T.pts k₂ = placeThird v d c a b) ∨
    (T.pts k₁ = v + a • d ∧ T.pts k₂ = placeThird v d a b c) ∨
    (T.pts k₁ = v + b • d ∧ T.pts k₂ = placeThird v d b a c) ∨
    (T.pts k₁ = v + c • d ∧ T.pts k₂ = placeThird v d c b a) ∨
    (T.pts k₁ = v + b • d ∧ T.pts k₂ = placeThird v d b c a) := by
  have hℓ₁ : dist (T.pts k₀) (T.pts k₁) = c' := by
    rw [hk₀, hk₁]; exact dist_smul_unit v d hunit hc'
  have key : ∀ ℓ₁ ℓ₂ ℓ₃ : ℝ, dist (T.pts k₀) (T.pts k₁) = ℓ₁ → dist (T.pts k₀) (T.pts k₂) = ℓ₂ →
      dist (T.pts k₁) (T.pts k₂) = ℓ₃ →
      T.pts k₁ = v + ℓ₁ • d ∧ T.pts k₂ = placeThird v d ℓ₁ ℓ₂ ℓ₃ := by
    intro ℓ₁ ℓ₂ ℓ₃ e1 e2 e3
    have hc'ℓ : c' = ℓ₁ := hℓ₁.symm.trans e1
    subst hc'ℓ
    refine ⟨hk₁, ?_⟩
    refine third_vertex v d (T.pts k₂) hunit c' ℓ₂ ℓ₃ hc' ?_ ?_ hk₂
    · rw [dist_comm, ← hk₀]; exact e2
    · rw [dist_comm, ← hk₁]; exact e3
  rcases sides_perm_of_congruent h hMa hMb hMc k₀ k₁ k₂ h01 h02 h12 with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact Or.inl (key _ _ _ e1 e2 e3)
  · exact Or.inr (Or.inl (key _ _ _ e1 e2 e3))
  · exact Or.inr (Or.inr (Or.inl (key _ _ _ e1 e2 e3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (key _ _ _ e1 e2 e3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ _ _ e1 e2 e3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (key _ _ _ e1 e2 e3)))))

theorem mirror_pair_same_cos (ℓ₁ ℓ₂ ℓ₃ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    ((ℓ₁ ^ 2 + ℓ₂ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₁)) / ℓ₂ = ((ℓ₂ ^ 2 + ℓ₁ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₂)) / ℓ₁ := by
  field_simp
  ring

end Erdos634.SixPlacements
end PackMod_29_04

section PackMod_29_05
namespace Erdos634.CornerBaseEdgesReal

open Erdos634.Geometry Erdos634.Geometry.Dissection Erdos634.TilePlacement

theorem congruent_opposite_side {T U : Tri} (h : T.Congruent U) (j : Fin 3) :
    ∃ k : Fin 3, cornerAngle (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
      = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
      ∧ dist (T.pts (k+1)) (T.pts (k+2)) = dist (U.pts (j+1)) (U.pts (j+2)) := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  set k := σ.symm j with hk
  have hσk : σ k = j := by rw [hk]; simp
  refine ⟨k, ?_, ?_⟩
  · have h1 : σ (k + 1) ≠ j := by
      intro hh; have := σ.injective (hh.trans hσk.symm); simp at this
    have h2 : σ (k + 2) ≠ j := by
      intro hh; have := σ.injective (hh.trans hσk.symm); simp at this
    have hne12 : σ (k + 1) ≠ σ (k + 2) := by
      intro hh; have := σ.injective hh; simp at this
    have hUne1 : U.pts (j + 1) ≠ U.pts j := by
      intro hh; have := U.indep.injective hh
      exact (by fin_cases j <;> decide : j + 1 ≠ j) this
    have hUne2 : U.pts (j + 2) ≠ U.pts j := by
      intro hh; have := U.indep.injective hh
      exact (by fin_cases j <;> decide : j + 2 ≠ j) this
    rcases fin3_cases (σ (k+1)) j h1 with hc1 | hc1
    · have hc2 : σ (k + 2) = j + 2 := by
        rcases fin3_cases (σ (k+2)) j h2 with hx | hx
        · exact absurd (by rw [hc1, hx]) hne12
        · exact hx
      have ptj : U.pts j = U.pts (σ k) := by rw [hσk]
      have pt1 : U.pts (j + 1) = U.pts (σ (k + 1)) := by rw [hc1]
      have pt2 : U.pts (j + 2) = U.pts (σ (k + 2)) := by rw [hc2]
      refine angle_of_sss ?_ ?_ ?_ hUne1 hUne2
      · rw [pt1, ptj]; exact (hd (k+1) k).symm
      · rw [ptj, pt2]; exact (hd k (k+2)).symm
      · rw [pt1, pt2]; exact (hd (k+1) (k+2)).symm
    · have hc2 : σ (k + 2) = j + 1 := by
        rcases fin3_cases (σ (k+2)) j h2 with hx | hx
        · exact hx
        · exact absurd (by rw [hc1, hx]) hne12
      have hcomm : cornerAngle (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
          = cornerAngle (U.pts (j + 2)) (U.pts j) (U.pts (j + 1)) :=
        EuclideanGeometry.angle_comm (V := Plane) _ _ _
      rw [hcomm]
      have ptj : U.pts j = U.pts (σ k) := by rw [hσk]
      have pt1 : U.pts (j + 2) = U.pts (σ (k + 1)) := by rw [hc1]
      have pt2 : U.pts (j + 1) = U.pts (σ (k + 2)) := by rw [hc2]
      refine angle_of_sss ?_ ?_ ?_ hUne2 hUne1
      · rw [pt1, ptj]; exact (hd (k+1) k).symm
      · rw [ptj, pt2]; exact (hd k (k+2)).symm
      · rw [pt1, pt2]; exact (hd (k+1) (k+2)).symm
  · have h1 : σ (k + 1) ≠ j := by
      intro hh; have := σ.injective (hh.trans hσk.symm); simp at this
    have h2 : σ (k + 2) ≠ j := by
      intro hh; have := σ.injective (hh.trans hσk.symm); simp at this
    have hne12 : σ (k + 1) ≠ σ (k + 2) := by
      intro hh; have := σ.injective hh; simp at this
    rcases fin3_cases (σ (k+1)) j h1 with hc1 | hc1
    · have hc2 : σ (k + 2) = j + 2 := by
        rcases fin3_cases (σ (k+2)) j h2 with hx | hx
        · exact absurd (by rw [hc1, hx]) hne12
        · exact hx
      rw [hd (k+1) (k+2), hc1, hc2]
    · have hc2 : σ (k + 2) = j + 1 := by
        rcases fin3_cases (σ (k+2)) j h2 with hx | hx
        · exact hx
        · exact absurd (by rw [hc1, hx]) hne12
      rw [hd (k+1) (k+2), hc1, hc2, dist_comm]

theorem congruentDissection_base_corner_edges {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0) (hβ2π : β ≠ 2 * Real.pi)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hb : sideOpp D.model 1 ≠ 0)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    ∃ i : Fin N, ∃ j : Fin 3, D.target.pts k = (D.tile i).pts j ∧
      ((dist ((D.tile i).pts j) ((D.tile i).pts (j+1)) = sideOpp D.model 2 ∧
        dist ((D.tile i).pts (j+2)) ((D.tile i).pts j) = sideOpp D.model 0) ∨
       (dist ((D.tile i).pts j) ((D.tile i).pts (j+1)) = sideOpp D.model 0 ∧
        dist ((D.tile i).pts (j+2)) ((D.tile i).pts j) = sideOpp D.model 2)) := by
  classical
  obtain ⟨i, j, hij, hangle, _⟩ :=
    congruentDissection_base_corner_tile_vertex D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hβ2π
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' k hcorner
  refine ⟨i, j, hij, ?_⟩
  have hcorner_tile : cornerAngle ((D.tile i).pts (j+1)) ((D.tile i).pts j) ((D.tile i).pts (j+2))
      = β := by rw [← Tri.localAngle_vertex, ← hij]; exact hangle
  
  
  
  obtain ⟨k0, hk0angle, hk0side⟩ :=
    congruent_opposite_side (D.tiles_congruent i).symm j
  rw [hcorner_tile] at hk0angle
  
  
  have hk0eq : k0 = 1 := by
    fin_cases k0
    · exact absurd (hk0angle.trans hα') hαβ.symm
    · rfl
    · exact absurd (hk0angle.trans hγ') hβγ
  subst hk0eq
  
  have hopp : dist ((D.tile i).pts (j+1)) ((D.tile i).pts (j+2)) = sideOpp D.model 1 := by
    rw [← hk0side]; unfold sideOpp; norm_num
  
  have hmulti := (D.tiles_congruent i).sideMultiset_eq
  have hshift := Tri.sideMultiset_shift (D.tile i) j
  have hmul : ({dist ((D.tile i).pts j) ((D.tile i).pts (j+1)),
      dist ((D.tile i).pts (j+2)) ((D.tile i).pts j),
      dist ((D.tile i).pts (j+1)) ((D.tile i).pts (j+2))} : Multiset ℝ)
      = {sideOpp D.model 2, sideOpp D.model 1, sideOpp D.model 0} := by
    rw [hshift, hmulti]
    simp only [sideOpp, show (2:Fin 3)+1=0 from rfl, show (2:Fin 3)+2=1 from rfl,
      show (0:Fin 3)+1=1 from rfl, show (0:Fin 3)+2=2 from rfl,
      show (1:Fin 3)+1=2 from rfl, show (1:Fin 3)+2=0 from rfl]
  rcases corner_tile_edges (D.tile i) j (sideOpp D.model 2) (sideOpp D.model 1) (sideOpp D.model 0)
      hb hopp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

end Erdos634.CornerBaseEdgesReal
end PackMod_29_05

