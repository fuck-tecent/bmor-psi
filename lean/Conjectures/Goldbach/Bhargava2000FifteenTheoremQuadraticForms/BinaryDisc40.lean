import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.BinaryDisc20

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Upstream revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Ported to the Goldbach toolchain. -/

/-! The descent for the two binary classes of discriminant −40 used to represent even values. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Disc40

open Disc20 in
lemma natPrime_int' {r : ℕ} (hr : r.Prime) : Prime ((r : ℕ) : ℤ) := by
  rw [Int.prime_iff_natAbs_prime]
  simpa using hr

lemma val_transfer40 {p c N' : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (hc0 : c ≠ 0) (hN'0 : N' ≠ 0) :
    multiplicity p (c * N') = multiplicity p N' := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.multiplicity_mul hc0 hN'0, multiplicity_eq_zero_of_not_dvd hc, zero_add]

lemma div40 {r : ℕ} (hr : r.Prime) (hrodd : (Nat.mod r 2) = 1) {u w x y kq ε : ℤ}
    (hε : ε = 1 ∨ ε = 2)
    (hru : ε * (r : ℤ) = u ^ 2 + 10 * w ^ 2)
    (hxy : x ^ 2 + 10 * y ^ 2 = (r : ℤ) * kq) :
    ∃ X Y : ℤ, X ^ 2 + 10 * Y ^ 2 = ε * kq := by
  simp only [natRemainder_eq] at *
  have hrZ : Prime ((r : ℕ) : ℤ) := natPrime_int' hr
  have hr3 : (3 : ℤ) ≤ (r : ℤ) := by
    have h2 := hr.two_le
    have h3 : 3 ≤ r := by omega
    exact_mod_cast h3
  have hrne : ((r : ℕ) : ℤ) ≠ 0 := by positivity
  have hrne2 : ((r : ℕ) : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hrne
  have hrw : ¬ ((r : ℤ) ∣ w) := by
    rintro ⟨c, rfl⟩
    have hu2 : (r : ℤ) ∣ u ^ 2 := ⟨ε - 10 * (r:ℤ) * c ^ 2, by linear_combination -hru⟩
    obtain ⟨d, rfl⟩ := hrZ.dvd_of_dvd_pow hu2
    have hεd : ε = (r : ℤ) * (d ^ 2 + 10 * c ^ 2) := by
      refine mul_left_cancel₀ hrne ?_
      linear_combination hru
    have hd5 : (0 : ℤ) ≤ d ^ 2 + 10 * c ^ 2 := by positivity
    rcases (by omega : d ^ 2 + 10 * c ^ 2 = 0 ∨ 1 ≤ d ^ 2 + 10 * c ^ 2) with h0 | hge
    · rw [h0, mul_zero] at hεd
      omega
    · have h3ε : (3 : ℤ) ≤ ε := by nlinarith
      omega
  have hkey : (r : ℤ) ∣ (x * w - y * u) * (x * w + y * u) := by
    refine ⟨w ^ 2 * kq - ε * y ^ 2, ?_⟩
    linear_combination w ^ 2 * hxy + y ^ 2 * hru
  rcases hrZ.dvd_mul.mp hkey with hd | hd
  · obtain ⟨Y, hY⟩ := hd
    have hsq : (ε * (r:ℤ)) * ((r:ℤ) * kq)
        = (x * u + 10 * y * w) ^ 2 + 10 * ((r:ℤ) * Y) ^ 2 := by
      linear_combination (x ^ 2 + 10 * y ^ 2) * hru - ε * (r:ℤ) * hxy
        + 10 * (x * w - y * u + (r:ℤ) * Y) * hY
    have h2 : ((r : ℤ)) ^ 2 ∣ (x * u + 10 * y * w) ^ 2 :=
      ⟨ε * kq - 10 * Y ^ 2, by linear_combination -hsq⟩
    have hdX : (r : ℤ) ∣ (x * u + 10 * y * w) :=
      hrZ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ((r:ℕ):ℤ) two_ne_zero) h2)
    obtain ⟨X, hX⟩ := hdX
    refine ⟨X, Y, ?_⟩
    refine mul_left_cancel₀ hrne2 ?_
    rw [hX] at hsq
    linear_combination -hsq
  · obtain ⟨Y, hY⟩ := hd
    have hsq : (ε * (r:ℤ)) * ((r:ℤ) * kq)
        = (x * u - 10 * y * w) ^ 2 + 10 * ((r:ℤ) * Y) ^ 2 := by
      linear_combination (x ^ 2 + 10 * y ^ 2) * hru - ε * (r:ℤ) * hxy
        + 10 * (x * w + y * u + (r:ℤ) * Y) * hY
    have h2 : ((r : ℤ)) ^ 2 ∣ (x * u - 10 * y * w) ^ 2 :=
      ⟨ε * kq - 10 * Y ^ 2, by linear_combination -hsq⟩
    have hdX : (r : ℤ) ∣ (x * u - 10 * y * w) :=
      hrZ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ((r:ℕ):ℤ) two_ne_zero) h2)
    obtain ⟨X, hX⟩ := hdX
    refine ⟨X, Y, ?_⟩
    refine mul_left_cancel₀ hrne2 ?_
    rw [hX] at hsq
    linear_combination -hsq

lemma descent40 (p : ℕ) (hp : p.Prime)
    (hIH : ∀ r : ℕ, r.Prime → r < p → IsSquare (-10 : ZMod r) →
      (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = (r : ℤ)) ∨
      (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = 2 * (r : ℤ))) :
    ∀ k : ℕ, 0 < k → k < p → (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = (k : ℤ) * p) →
    (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = (p : ℤ)) ∨
    (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = 2 * (p : ℤ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk hkp hex
    obtain ⟨x, y, hxy⟩ := hex
    by_cases h1 : k = 1
    · subst h1
      exact Or.inl ⟨x, y, by simpa using hxy⟩
    by_cases h2 : k = 2
    · subst h2
      exact Or.inr ⟨x, y, by rw [hxy]; push_cast; ring⟩
    have hk3 : 3 ≤ k := by omega
    by_cases hoddf : ∃ r : ℕ, r.Prime ∧ (HMod.hMod r 2) = 1 ∧ r ∣ k
    · obtain ⟨r, hr, hrodd, hrk⟩ := hoddf
      have hrge : 2 ≤ r := hr.two_le
      have hrle : r ≤ k := Nat.le_of_dvd (by omega) hrk
      have hrZ : Prime ((r : ℕ) : ℤ) := natPrime_int' hr
      have hrZdvd : ((r : ℕ) : ℤ) ∣ x ^ 2 + 10 * y ^ 2 := by
        rw [hxy]
        exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hrk) _
      obtain ⟨k₁, rfl⟩ := hrk
      have hk₁0 : 0 < k₁ := by
        rcases Nat.eq_zero_or_pos k₁ with h | h
        · subst h; simp at hk
        · exact h
      by_cases hr5 : r = 5
      ·
        subst hr5
        have h5x : (5 : ℤ) ∣ x := by
          refine hrZ.dvd_of_dvd_pow (n := 2) ?_
          obtain ⟨c, hc⟩ := hrZdvd
          exact ⟨c - 2 * y ^ 2, by push_cast at hc ⊢; linear_combination hc⟩
        obtain ⟨x₁, rfl⟩ := h5x
        refine IH (2 * k₁) (by omega) (by omega) (by omega) ⟨2 * y, x₁, ?_⟩
        have h5ne : (5 : ℤ) ≠ 0 := by norm_num
        refine mul_left_cancel₀ h5ne ?_
        push_cast at hxy ⊢
        linear_combination 2 * hxy
      · by_cases hry : (r : ℤ) ∣ y
        · have hrx : (r : ℤ) ∣ x := by
            refine hrZ.dvd_of_dvd_pow (n := 2) ?_
            obtain ⟨c, hc⟩ := hrZdvd
            obtain ⟨d, hd⟩ := hry
            exact ⟨c - 10 * (r:ℤ) * d ^ 2, by rw [hd] at hc; linear_combination hc⟩
          obtain ⟨x₁, rfl⟩ := hrx
          obtain ⟨y₁, rfl⟩ := hry
          have hrk₁ : (r : ℕ) ∣ k₁ := by
            have hdvdZ : ((r : ℕ) : ℤ) ∣ (k₁ : ℤ) * p := by
              have hcan : ((r:ℤ)) * ((k₁:ℤ) * (p:ℤ))
                  = (r:ℤ) * ((r:ℤ) * (x₁ ^ 2 + 10 * y₁ ^ 2)) := by
                push_cast at hxy
                linear_combination -hxy
              have := mul_left_cancel₀ (by positivity : ((r:ℕ):ℤ) ≠ 0) hcan
              exact ⟨x₁ ^ 2 + 10 * y₁ ^ 2, this⟩
            have hrp : ¬ ((r:ℕ) ∣ p) := by
              intro hdp
              rcases (Nat.Prime.eq_one_or_self_of_dvd hp r hdp) with h | h <;> omega
            have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr (by omega)
            have : (r:ℕ) ∣ k₁ * p := by exact_mod_cast hdvdZ
            exact (Nat.Coprime.dvd_of_dvd_mul_right hcop this)
          obtain ⟨k₂, rfl⟩ := hrk₁
          have hk₂0 : 0 < k₂ := by
            rcases Nat.eq_zero_or_pos k₂ with h | h
            · subst h; simp at hk
            · exact h
          refine IH k₂ (by nlinarith) hk₂0 (by nlinarith) ⟨x₁, y₁, ?_⟩
          have hrne2 : ((r : ℕ) : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
          refine mul_left_cancel₀ hrne2 ?_
          push_cast at hxy ⊢
          linear_combination hxy
        · haveI : Fact r.Prime := ⟨hr⟩
          have hy0 : ((y : ZMod r)) ≠ 0 := by
            intro h0
            exact hry (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y r).mp h0)
          have hmod : ((x : ZMod r)) ^ 2 + 10 * ((y : ZMod r)) ^ 2 = 0 := by
            obtain ⟨c, hc⟩ := hrZdvd
            have hcast := congrArg (fun t : ℤ => (t : ZMod r)) hc
            push_cast at hcast
            rw [ZMod.natCast_self, zero_mul] at hcast
            exact hcast
          have hsqr : IsSquare (-10 : ZMod r) := by
            refine ⟨(x : ZMod r) * ((y : ZMod r))⁻¹, ?_⟩
            field_simp
            linear_combination -hmod
          have hxyr : x ^ 2 + 10 * y ^ 2 = ((r:ℕ):ℤ) * ((k₁:ℤ) * (p:ℤ)) := by
            push_cast at hxy ⊢
            linear_combination hxy
          rcases hIH r hr (by omega) hsqr with ⟨u, w, huw⟩ | ⟨u, w, huw⟩
          · obtain ⟨X, Y, hXY⟩ :=
              div40 hr hrodd (Or.inl rfl)
                (show (1:ℤ) * (r:ℤ) = u ^ 2 + 10 * w ^ 2 by linear_combination -huw)
                hxyr
            refine IH k₁ (by nlinarith) hk₁0 (by nlinarith) ⟨X, Y, ?_⟩
            push_cast
            linear_combination hXY
          · obtain ⟨X, Y, hXY⟩ :=
              div40 hr hrodd (Or.inr rfl)
                (show (2:ℤ) * (r:ℤ) = u ^ 2 + 10 * w ^ 2 by linear_combination -huw)
                hxyr
            have hr3 : 3 ≤ r := by omega
            refine IH (2 * k₁) (by nlinarith) (by omega) (by nlinarith) ⟨X, Y, ?_⟩
            push_cast
            linear_combination hXY
    ·
      have h2k : 2 ∣ k := by
        by_contra h2
        refine hoddf ⟨k.minFac, Nat.minFac_prime h1, ?_, Nat.minFac_dvd k⟩
        rcases (Nat.minFac_prime h1).eq_two_or_odd with h | h
        · exfalso
          have hd := Nat.minFac_dvd k
          rw [h] at hd
          exact h2 hd
        · exact h
      obtain ⟨k', rfl⟩ := h2k
      have hk'1 : k' ≠ 1 := by omega
      have h2k' : 2 ∣ k' := by
        by_contra h2'
        refine hoddf ⟨k'.minFac, Nat.minFac_prime hk'1, ?_,
          (Nat.minFac_dvd k').mul_left 2⟩
        rcases (Nat.minFac_prime hk'1).eq_two_or_odd with h | h
        · exfalso
          have hd := Nat.minFac_dvd k'
          rw [h] at hd
          exact h2' hd
        · exact h
      obtain ⟨k'', rfl⟩ := h2k'
      have hk''0 : 0 < k'' := by
        rcases Nat.eq_zero_or_pos k'' with h | h
        · subst h; simp at hk
        · exact h
      rcases Int.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Int.even_or_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
      · refine IH k'' (by omega) hk''0 (by omega) ⟨a, b, ?_⟩
        have h4 : (4 : ℤ) ≠ 0 := by norm_num
        refine mul_left_cancel₀ h4 ?_
        rw [ha, hb] at hxy
        push_cast at hxy ⊢
        linear_combination hxy
      · exfalso
        rw [ha, hb] at hxy
        push_cast at hxy
        have hK : 4 * (a ^ 2 + 10 * b ^ 2 + 10 * b - (k'':ℤ) * (p:ℤ)) = -10 := by
          linear_combination hxy
        omega
      · exfalso
        rw [ha, hb] at hxy
        push_cast at hxy
        have hK : 4 * (a ^ 2 + a + 10 * b ^ 2 - (k'':ℤ) * (p:ℤ)) = -1 := by
          linear_combination hxy
        omega
      · exfalso
        rw [ha, hb] at hxy
        push_cast at hxy
        have hK : 4 * (a ^ 2 + a + 10 * b ^ 2 + 10 * b - (k'':ℤ) * (p:ℤ)) = -11 := by
          linear_combination hxy
        omega

theorem prime_sq10_or_double : ∀ p : ℕ, p.Prime → IsSquare (-10 : ZMod p) →
    (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = (p : ℤ)) ∨
    (∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = 2 * (p : ℤ)) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p IHp =>
    intro hp hsq
    by_cases hp2 : p = 2
    · subst hp2
      exact Or.inr ⟨2, 0, by norm_num⟩
    by_cases hp3 : p = 3
    · subst hp3
      exact absurd hsq (by decide)
    by_cases hp5' : p = 5
    · subst hp5'
      exact Or.inr ⟨0, 1, by norm_num⟩
    have hp5 : 7 ≤ p := by
      have h2 := hp.two_le
      rcases (by omega : p = 4 ∨ p = 6 ∨ 7 ≤ p ∨ p = 2 ∨ p = 3 ∨ p = 5) with h | h | h | h | h | h
      · exfalso; subst h; exact (by decide : ¬ Nat.Prime 4) hp
      · exfalso; subst h; exact (by decide : ¬ Nat.Prime 6) hp
      · exact h
      · omega
      · omega
      · omega
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := hsq
    set s : ℤ := ((r.val : ℕ) : ℤ) with hs
    have hcast : ((s : ℤ) : ZMod p) = r := by
      rw [hs]
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id]
    have hdvd : (p : ℤ) ∣ s ^ 2 + 10 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hcast]
      linear_combination -hr
    obtain ⟨kz, hkz⟩ := hdvd
    have hkpos : 0 < kz := by nlinarith [sq_nonneg s]
    have hsbound : s < p := by
      rw [hs]
      exact_mod_cast ZMod.val_lt r
    have hs0 : 0 ≤ s := by
      rw [hs]
      positivity
    have hkbound : kz < p := by nlinarith [hkz]
    refine descent40 p hp
      (fun q hq hqlt hqs => IHp q hqlt hq hqs) kz.toNat (by omega) (by omega)
      ⟨s, 1, ?_⟩
    have hc : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
    rw [hc]
    linear_combination hkz

lemma sq10_mul {a b : ℤ} (ha : ∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = a)
    (hb : ∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = b) :
    ∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = a * b := by
  obtain ⟨x, y, hx⟩ := ha
  obtain ⟨u, v, hu⟩ := hb
  exact ⟨x * u + 10 * y * v, x * v - y * u, by rw [← hx, ← hu]; ring⟩

lemma sq10_quarter {N : ℤ} (h : ∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = 4 * N) :
    ∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = N := by
  obtain ⟨x, y, hxy⟩ := h
  rcases Int.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨a, b, ?_⟩
    have h4 : (4 : ℤ) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h4 ?_
    rw [ha, hb] at hxy
    linear_combination hxy
  · exfalso
    rw [ha, hb] at hxy
    have hK : 4 * (a ^ 2 + 10 * b ^ 2 + 10 * b - N) = -10 := by linear_combination hxy
    omega
  · exfalso
    rw [ha, hb] at hxy
    have hK : 4 * (a ^ 2 + a + 10 * b ^ 2 - N) = -1 := by linear_combination hxy
    omega
  · exfalso
    rw [ha, hb] at hxy
    have hK : 4 * (a ^ 2 + a + 10 * b ^ 2 + 10 * b - N) = -11 := by linear_combination hxy
    omega

lemma two_not_bad40 : IsSquare (-10 : ZMod 2) := by decide
lemma five_not_bad40 : IsSquare (-10 : ZMod 5) := by decide

lemma qmod8_of_P40 {q : ℕ} (hodd : (Nat.mod q 2) = 1) {u w : ℤ}
    (huw : u ^ 2 + 10 * w ^ 2 = (q : ℤ)) : (Nat.mod q 8) = 1 ∨ (Nat.mod q 8) = 3 := by
  simp only [natRemainder_eq] at *
  have hq8 : (HMod.hMod ((q : ℤ)) 8) = 1 ∨ (HMod.hMod ((q : ℤ)) 8) = 3 := by
    rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    · exfalso
      rw [ha] at huw
      have h2 : 2 * (2 * a ^ 2 + 5 * w ^ 2) = (q:ℤ) := by linear_combination huw
      omega
    · rcases Int.even_or_odd w with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [ha, hb] at huw
      · obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
        have h8 : 8 * (c + 5 * b ^ 2) + 1 = (q:ℤ) := by
          linear_combination huw - 4 * hc
        omega
      · obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
        obtain ⟨d, hd⟩ := Int.even_mul_succ_self b
        have h8 : 8 * c + 80 * d + 11 = (q:ℤ) := by
          linear_combination huw - 4 * hc - 40 * hd
        omega
  omega

lemma qmod8_of_M40 {q : ℕ} (hodd : (Nat.mod q 2) = 1) {u w : ℤ}
    (huw : u ^ 2 + 10 * w ^ 2 = 2 * (q : ℤ)) : (Nat.mod q 8) = 5 ∨ (Nat.mod q 8) = 7 := by
  simp only [natRemainder_eq] at *
  have hq8 : (HMod.hMod ((q : ℤ)) 8) = 5 ∨ (HMod.hMod ((q : ℤ)) 8) = 7 := by
    rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    ·
      rw [ha] at huw
      rcases Int.even_or_odd w with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [hb] at huw
      · exfalso
        have h4 : 4 * (a ^ 2 + 10 * b ^ 2) = 2 * (q:ℤ) := by linear_combination huw
        omega
      · rcases Int.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] at huw
        · obtain ⟨d, hd⟩ := Int.even_mul_succ_self b
          have h8 : 16 * c ^ 2 + 80 * d + 10 = 2 * (q:ℤ) := by
            linear_combination huw - 40 * hd
          omega
        · obtain ⟨d, hd⟩ := Int.even_mul_succ_self b
          obtain ⟨f, hf⟩ := Int.even_mul_succ_self c
          have h8 : 32 * f + 80 * d + 14 = 2 * (q:ℤ) := by
            linear_combination huw - 40 * hd - 16 * hf
          omega
    · exfalso
      rw [ha] at huw
      have h2 : 2 * (2 * a ^ 2 + 2 * a + 5 * w ^ 2) + 1 = 2 * (q:ℤ) := by
        linear_combination huw
      omega
  omega

theorem sq10_of_conditions : ∀ N : ℕ, 0 < N →
    (∀ p : ℕ, p.Prime → ¬ IsSquare (-10 : ZMod p) → Even (multiplicity p N)) →
    (∃ e f u : ℕ, N = 2 ^ e * (5 ^ f * u) ∧ (Nat.mod u 2) = 1 ∧ ¬ 5 ∣ u ∧
      (((Nat.mod (e + f) 2) = 0 ∧ ((Nat.mod u 8) = 1 ∨ (Nat.mod u 8) = 3)) ∨
       ((Nat.mod (e + f) 2) = 1 ∧ ((Nat.mod u 8) = 5 ∨ (Nat.mod u 8) = 7)))) →
    ∃ x y : ℤ, x ^ 2 + 10 * y ^ 2 = (N : ℤ) := by
  simp only [natRemainder_eq] at *
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
    intro hN0 hbadval hχ
    obtain ⟨e, f, u, hNm, huodd, hu5, hχ2⟩ := hχ
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hNm; omega
      · exact h
    have h2e0 : (0:ℕ) < 2 ^ e := by positivity
    have h5f0 : (0:ℕ) < 5 ^ f := by positivity
    by_cases hf0 : f = 0
    ·
      by_cases hu1 : u = 1
      ·
        subst hu1
        rcases hχ2 with ⟨he, -⟩ | ⟨he, h8⟩
        · obtain ⟨e', he'⟩ : ∃ e', e = 2 * e' := ⟨e / 2, by omega⟩
          refine ⟨(2 : ℤ) ^ e', 0, ?_⟩
          rw [hNm, hf0, he']
          push_cast
          ring
        · omega
      ·
        set q := u.minFac with hqdef
        have hq : q.Prime := Nat.minFac_prime hu1
        have hqu : q ∣ u := Nat.minFac_dvd u
        have hqodd : (HMod.hMod q 2) = 1 := by
          rcases hq.eq_two_or_odd with h | h
          · exfalso
            have h2u : (2:ℕ) ∣ u := h ▸ hqu
            omega
          · exact h
        have hq5 : q ≠ 5 := by
          intro h5
          exact hu5 (h5 ▸ hqu)
        have hq2 : 2 ≤ q := hq.two_le
        have hq3 : 3 ≤ q := by omega
        obtain ⟨u₁, hu₁⟩ := hqu
        have hu₁0 : 0 < u₁ := by
          rcases Nat.eq_zero_or_pos u₁ with h | h
          · subst h; simp at hu₁; omega
          · exact h
        have hu₁odd : (HMod.hMod u₁ 2) = 1 := by
          by_contra h2
          have h2' : (2:ℕ) ∣ u₁ := by omega
          have h2u : (2:ℕ) ∣ u := hu₁ ▸ h2'.mul_left q
          omega
        have hu₁5 : ¬ 5 ∣ u₁ := by
          intro h5
          exact hu5 (hu₁ ▸ h5.mul_left q)
        have hu₁lt : u₁ < u := by nlinarith
        have hNu : N = 2 ^ e * u := by rw [hNm, hf0, pow_zero, one_mul]
        by_cases hqbad : IsSquare (-10 : ZMod q)
        · rcases prime_sq10_or_double q hq hqbad with ⟨v, w, hvw⟩ | ⟨v, w, hvw⟩
          ·
            rcases qmod8_of_P40 hqodd hvw with hq8 | hq8 <;> simp only [natRemainder_eq] at hq8
            · have hu8 : (HMod.hMod u 8) = (HMod.hMod (1 * (HMod.hMod u₁ 8)) 8) := by
                rw [hu₁, Nat.mul_mod, hq8]
              have hrec := IHN (2 ^ e * u₁)
                (by rw [hNu]; exact mul_lt_mul_of_pos_left hu₁lt h2e0)
                (by positivity)
                (fun p hp hbad => by
                  have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                  have hval : multiplicity p N = multiplicity p (2 ^ e * u₁) := by
                    rw [hNu, hu₁, show 2 ^ e * (q * u₁) = q * (2 ^ e * u₁) by ring]
                    exact val_transfer40 hp
                      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                      (by omega) (by positivity)
                  rw [← hval]
                  exact hbadval p hp hbad)
                ⟨e, 0, u₁, by rw [pow_zero, one_mul], hu₁odd, hu₁5, by
                  rcases hχ2 with ⟨he, h8⟩ | ⟨he, h8⟩
                  · exact Or.inl ⟨by omega, by omega⟩
                  · exact Or.inr ⟨by omega, by omega⟩⟩
              obtain ⟨x, y, hxy⟩ := hrec
              obtain ⟨X, Y, hXY⟩ := sq10_mul ⟨v, w, hvw⟩ ⟨x, y, hxy⟩
              refine ⟨X, Y, ?_⟩
              rw [hXY, hNu, hu₁]
              push_cast
              ring
            · have hu8 : (HMod.hMod u 8) = (HMod.hMod (3 * (HMod.hMod u₁ 8)) 8) := by
                rw [hu₁, Nat.mul_mod, hq8]
              have hrec := IHN (2 ^ e * u₁)
                (by rw [hNu]; exact mul_lt_mul_of_pos_left hu₁lt h2e0)
                (by positivity)
                (fun p hp hbad => by
                  have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                  have hval : multiplicity p N = multiplicity p (2 ^ e * u₁) := by
                    rw [hNu, hu₁, show 2 ^ e * (q * u₁) = q * (2 ^ e * u₁) by ring]
                    exact val_transfer40 hp
                      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                      (by omega) (by positivity)
                  rw [← hval]
                  exact hbadval p hp hbad)
                ⟨e, 0, u₁, by rw [pow_zero, one_mul], hu₁odd, hu₁5, by
                  rcases hχ2 with ⟨he, h8⟩ | ⟨he, h8⟩
                  · exact Or.inl ⟨by omega, by omega⟩
                  · exact Or.inr ⟨by omega, by omega⟩⟩
              obtain ⟨x, y, hxy⟩ := hrec
              obtain ⟨X, Y, hXY⟩ := sq10_mul ⟨v, w, hvw⟩ ⟨x, y, hxy⟩
              refine ⟨X, Y, ?_⟩
              rw [hXY, hNu, hu₁]
              push_cast
              ring
          ·
            rcases qmod8_of_M40 hqodd hvw with hq8 | hq8 <;> simp only [natRemainder_eq] at hq8 <;>
            · first
              | (have hu8 : (HMod.hMod u 8) = (HMod.hMod (5 * (HMod.hMod u₁ 8)) 8) := by
                    rw [hu₁, Nat.mul_mod, hq8])
              | (have hu8 : (HMod.hMod u 8) = (HMod.hMod (7 * (HMod.hMod u₁ 8)) 8) := by
                    rw [hu₁, Nat.mul_mod, hq8])
              rcases Nat.eq_zero_or_pos e with he0 | hepos
              ·
                have hrec := IHN (2 ^ 1 * u₁)
                  (by
                    rw [hNu, he0]
                    have : 2 ^ 1 * u₁ = 2 * u₁ := by ring
                    rw [this, pow_zero, one_mul]
                    nlinarith)
                  (by positivity)
                  (fun p hp hbad => by
                    have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                    have hp2 : p ≠ 2 := fun h => hbad (h ▸ two_not_bad40)
                    have hval : multiplicity p N = multiplicity p (2 ^ 1 * u₁) := by
                      rw [hNu, hu₁, he0,
                        show 2 ^ 0 * (q * u₁) = q * u₁ by ring,
                        show 2 ^ 1 * u₁ = 2 * u₁ by ring,
                        val_transfer40 hp
                          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp
                            (by decide : Nat.Prime 2)).mp hd))
                          (by norm_num) (by positivity)]
                      exact val_transfer40 hp
                        (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                        (by omega) (by positivity)
                    rw [← hval]
                    exact hbadval p hp hbad)
                  ⟨1, 0, u₁, by rw [pow_zero, one_mul], hu₁odd, hu₁5, by
                    rcases hχ2 with ⟨he, h8⟩ | ⟨he, h8⟩
                    · exact Or.inr ⟨by omega, by omega⟩
                    · exact Or.inl ⟨by omega, by omega⟩⟩
                obtain ⟨x, y, hxy⟩ := hrec
                obtain ⟨X, Y, hXY⟩ := sq10_mul ⟨v, w, hvw⟩ ⟨x, y, hxy⟩
                refine sq10_quarter ⟨X, Y, ?_⟩
                rw [hXY, hNu, hu₁, he0]
                push_cast
                ring
              ·
                obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
                have hrec := IHN (2 ^ e' * u₁)
                  (by
                    rw [hNu]
                    calc 2 ^ e' * u₁ < 2 ^ e' * u :=
                          mul_lt_mul_of_pos_left hu₁lt (by positivity)
                      _ ≤ 2 ^ (e'+1) * u :=
                          Nat.mul_le_mul_right u
                            (Nat.pow_le_pow_right (by norm_num) (by omega)))
                  (by positivity)
                  (fun p hp hbad => by
                    have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                    have hp2 : p ≠ 2 := fun h => hbad (h ▸ two_not_bad40)
                    have hval : multiplicity p N = multiplicity p (2 ^ e' * u₁) := by
                      rw [hNu, hu₁,
                        show 2 ^ (e'+1) * (q * u₁) = 2 * (q * (2 ^ e' * u₁)) by ring,
                        val_transfer40 hp
                          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp
                            (by decide : Nat.Prime 2)).mp hd))
                          (by norm_num) (by positivity)]
                      exact val_transfer40 hp
                        (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                        (by omega) (by positivity)
                    rw [← hval]
                    exact hbadval p hp hbad)
                  ⟨e', 0, u₁, by rw [pow_zero, one_mul], hu₁odd, hu₁5, by
                    rcases hχ2 with ⟨he, h8⟩ | ⟨he, h8⟩
                    · exact Or.inr ⟨by omega, by omega⟩
                    · exact Or.inl ⟨by omega, by omega⟩⟩
                obtain ⟨x, y, hxy⟩ := hrec
                obtain ⟨X, Y, hXY⟩ := sq10_mul ⟨v, w, hvw⟩ ⟨x, y, hxy⟩
                refine ⟨X, Y, ?_⟩
                rw [hXY, hNu, hu₁]
                push_cast
                ring
        ·
          have hvalq : Even (multiplicity q N) := hbadval q hq hqbad
          have hq2e : ¬ q ∣ 2 ^ e := by
            intro hdvd
            have hq2' : q ∣ 2 := hq.dvd_of_dvd_pow hdvd
            have := Nat.le_of_dvd (by norm_num) hq2'
            omega
          have hvalN : multiplicity q N = multiplicity q u := by
            rw [hNu, show (2:ℕ) ^ e * u = u * 2 ^ e by ring]
            haveI : Fact q.Prime := ⟨hq⟩
            rw [Nat.multiplicity_mul (by omega) (by positivity),
              multiplicity_eq_zero_of_not_dvd hq2e, add_zero]
          have hqu₁ : q ∣ u₁ := by
            by_contra hqu₁
            haveI : Fact q.Prime := ⟨hq⟩
            have hv : multiplicity q u = 1 := by
              rw [hu₁, Nat.multiplicity_mul (by omega) (by omega),
                Nat.multiplicity_self (by omega), multiplicity_eq_zero_of_not_dvd hqu₁]
            rw [hvalN, hv] at hvalq
            obtain ⟨t, ht⟩ := hvalq
            omega
          obtain ⟨u₂, hu₂⟩ := hqu₁
          have hu₂0 : 0 < u₂ := by
            rcases Nat.eq_zero_or_pos u₂ with h | h
            · subst h; simp at hu₂; omega
            · exact h
          have hu₂odd : (HMod.hMod u₂ 2) = 1 := by
            by_contra h2
            have h2' : (2:ℕ) ∣ u₂ := by omega
            have h2u : (2:ℕ) ∣ u₁ := hu₂ ▸ h2'.mul_left q
            omega
          have hu₂5 : ¬ 5 ∣ u₂ := by
            intro h5
            exact hu₁5 (hu₂ ▸ h5.mul_left q)
          have hrec := IHN (2 ^ e * u₂)
            (by
              rw [hNu]
              refine mul_lt_mul_of_pos_left ?_ h2e0
              nlinarith)
            (by positivity)
            (fun p hp hbad => by
              by_cases hpq : p = q
              · have hval : multiplicity q N = 2 + multiplicity q (2 ^ e * u₂) := by
                  haveI : Fact q.Prime := ⟨hq⟩
                  rw [hvalN, hu₁, hu₂,
                    show q * (q * u₂) = q ^ 2 * u₂ by ring,
                    Nat.multiplicity_mul (by positivity) (by omega),
                    Nat.multiplicity_prime_pow,
                    show (2:ℕ) ^ e * u₂ = u₂ * 2 ^ e by ring,
                    Nat.multiplicity_mul (by omega) (by positivity),
                    multiplicity_eq_zero_of_not_dvd hq2e, add_zero]
                have hEv := hbadval q hq hqbad
                rw [hval] at hEv
                rw [hpq]
                obtain ⟨t, ht⟩ := hEv
                exact ⟨t - 1, by omega⟩
              · have hval : multiplicity p N = multiplicity p (2 ^ e * u₂) := by
                  rw [hNu, hu₁, hu₂,
                    show 2 ^ e * (q * (q * u₂)) = q * (q * (2 ^ e * u₂)) by ring,
                    val_transfer40 hp
                      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                      (by omega) (by positivity)]
                  exact val_transfer40 hp
                    (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                    (by omega) (by positivity)
                rw [← hval]
                exact hbadval p hp hbad)
            ⟨e, 0, u₂, by rw [pow_zero, one_mul], hu₂odd, hu₂5, by
              rcases (by omega : (HMod.hMod q 8) = 1 ∨ (HMod.hMod q 8) = 3 ∨ (HMod.hMod q 8) = 5 ∨ (HMod.hMod q 8) = 7)
                with hq8 | hq8 | hq8 | hq8 <;>
              · first
                | (have hu8a : (HMod.hMod u 8) = (HMod.hMod (1 * (HMod.hMod u₁ 8)) 8) := by
                      rw [hu₁, Nat.mul_mod, hq8]
                   have hu8b : (HMod.hMod u₁ 8) = (HMod.hMod (1 * (HMod.hMod u₂ 8)) 8) := by
                      rw [hu₂, Nat.mul_mod, hq8])
                | (have hu8a : (HMod.hMod u 8) = (HMod.hMod (3 * (HMod.hMod u₁ 8)) 8) := by
                      rw [hu₁, Nat.mul_mod, hq8]
                   have hu8b : (HMod.hMod u₁ 8) = (HMod.hMod (3 * (HMod.hMod u₂ 8)) 8) := by
                      rw [hu₂, Nat.mul_mod, hq8])
                | (have hu8a : (HMod.hMod u 8) = (HMod.hMod (5 * (HMod.hMod u₁ 8)) 8) := by
                      rw [hu₁, Nat.mul_mod, hq8]
                   have hu8b : (HMod.hMod u₁ 8) = (HMod.hMod (5 * (HMod.hMod u₂ 8)) 8) := by
                      rw [hu₂, Nat.mul_mod, hq8])
                | (have hu8a : (HMod.hMod u 8) = (HMod.hMod (7 * (HMod.hMod u₁ 8)) 8) := by
                      rw [hu₁, Nat.mul_mod, hq8]
                   have hu8b : (HMod.hMod u₁ 8) = (HMod.hMod (7 * (HMod.hMod u₂ 8)) 8) := by
                      rw [hu₂, Nat.mul_mod, hq8])
                rcases hχ2 with ⟨he, h8⟩ | ⟨he, h8⟩
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr ⟨by omega, by omega⟩⟩
          obtain ⟨x, y, hxy⟩ := hrec
          obtain ⟨X, Y, hXY⟩ :=
            sq10_mul (a := ((q:ℤ)) ^ 2) ⟨(q:ℤ), 0, by ring⟩ ⟨x, y, hxy⟩
          refine ⟨X, Y, ?_⟩
          rw [hXY, hNu, hu₁, hu₂]
          push_cast
          ring
    ·
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hN5 : N = 5 * (2 ^ e * (5 ^ f' * u)) := by
        rw [hNm]
        ring
      have hrec := IHN (2 ^ (e+1) * (5 ^ f' * u))
        (by
          rw [hN5]
          have h1 : 2 ^ (e+1) * (5 ^ f' * u) = 2 * (2 ^ e * (5 ^ f' * u)) := by ring
          rw [h1]
          nlinarith [h2e0, hu0, pow_pos (by norm_num : (0:ℕ) < 5) f'])
        (by positivity)
        (fun p hp hbad => by
          have hp2 : p ≠ 2 := fun h => hbad (h ▸ two_not_bad40)
          have hp5 : p ≠ 5 := fun h => hbad (h ▸ five_not_bad40)
          have hval : multiplicity p N = multiplicity p (2 ^ (e+1) * (5 ^ f' * u)) := by
            rw [hN5,
              show 2 ^ (e+1) * (5 ^ f' * u) = 2 * (2 ^ e * (5 ^ f' * u)) by ring,
              val_transfer40 hp
                (fun hd => hp5 ((Nat.prime_dvd_prime_iff_eq hp
                  (by decide : Nat.Prime 5)).mp hd))
                (by norm_num) (by positivity)]
            exact (val_transfer40 hp
              (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp
                (by decide : Nat.Prime 2)).mp hd))
              (by norm_num) (by positivity)).symm
          rw [← hval]
          exact hbadval p hp hbad)
        ⟨e + 1, f', u, rfl, huodd, hu5, by
          rcases hχ2 with ⟨he, h8⟩ | ⟨he, h8⟩
          · exact Or.inl ⟨by omega, h8⟩
          · exact Or.inr ⟨by omega, h8⟩⟩
      obtain ⟨x, y, hxy⟩ := hrec

      have hxeven : ∃ x₀ : ℤ, x = 2 * x₀ := by
        rcases Int.even_or_odd x with ⟨x₀, hx₀⟩ | ⟨x₀, hx₀⟩
        · exact ⟨x₀, by omega⟩
        · exfalso
          rw [hx₀] at hxy
          have hK : 4 * (x₀ ^ 2 + x₀) + 1 + 10 * y ^ 2
              = ((2 ^ (e+1) * (5 ^ f' * u) : ℕ) : ℤ) := by
            linear_combination hxy
          have h2d : (2:ℕ) ∣ 2 ^ (e+1) * (5 ^ f' * u) := ⟨2 ^ e * (5 ^ f' * u), by ring⟩
          obtain ⟨C, hC⟩ := h2d
          rw [hC] at hK
          push_cast at hK
          have h2y : ∃ D : ℤ, y ^ 2 = 2 * D ∨ y ^ 2 = 2 * D + 1 := ⟨y^2/2, by omega⟩
          omega
      obtain ⟨x₀, rfl⟩ := hxeven
      refine ⟨5 * y, x₀, ?_⟩
      have h5ne : (2 : ℤ) ≠ 0 := by norm_num
      refine mul_left_cancel₀ h5ne ?_
      push_cast at hxy ⊢
      rw [hN5]
      push_cast
      linear_combination 5 * hxy

end Disc40

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
