import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Mathlib

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Upstream revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Ported to the Goldbach toolchain. -/

/-! The two binary classes of discriminant −20 and the criterion for representation by x² + 5y². -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Disc20

lemma comp20 (x y u v : ℤ) :
    (x ^ 2 + 5 * y ^ 2) * (u ^ 2 + 5 * v ^ 2)
      = (x * u + 5 * y * v) ^ 2 + 5 * (x * v - y * u) ^ 2 := by
  ring

lemma natPrime_int {r : ℕ} (hr : r.Prime) : Prime ((r : ℕ) : ℤ) := by
  rw [Int.prime_iff_natAbs_prime]
  simpa using hr

lemma div20 {r : ℕ} (hr : r.Prime) (hrodd : (Nat.mod r 2) = 1) {u w x y kq ε : ℤ}
    (hε : ε = 1 ∨ ε = 2)
    (hru : ε * (r : ℤ) = u ^ 2 + 5 * w ^ 2)
    (hxy : x ^ 2 + 5 * y ^ 2 = (r : ℤ) * kq) :
    ∃ X Y : ℤ, X ^ 2 + 5 * Y ^ 2 = ε * kq := by
  simp only [natRemainder_eq] at *
  have hrZ : Prime ((r : ℕ) : ℤ) := natPrime_int hr
  have hr3 : (3 : ℤ) ≤ (r : ℤ) := by
    have h2 := hr.two_le
    have h3 : 3 ≤ r := by omega
    exact_mod_cast h3
  have hrne : ((r : ℕ) : ℤ) ≠ 0 := by positivity
  have hrne2 : ((r : ℕ) : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hrne

  have hrw : ¬ ((r : ℤ) ∣ w) := by
    rintro ⟨c, rfl⟩
    have hu2 : (r : ℤ) ∣ u ^ 2 := ⟨ε - 5 * (r:ℤ) * c ^ 2, by linear_combination -hru⟩
    obtain ⟨d, rfl⟩ := hrZ.dvd_of_dvd_pow hu2
    have hεd : ε = (r : ℤ) * (d ^ 2 + 5 * c ^ 2) := by
      refine mul_left_cancel₀ hrne ?_
      linear_combination hru
    have hd5 : (0 : ℤ) ≤ d ^ 2 + 5 * c ^ 2 := by positivity
    rcases (by omega : d ^ 2 + 5 * c ^ 2 = 0 ∨ 1 ≤ d ^ 2 + 5 * c ^ 2) with h0 | hge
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
        = (x * u + 5 * y * w) ^ 2 + 5 * ((r:ℤ) * Y) ^ 2 := by
      linear_combination (x ^ 2 + 5 * y ^ 2) * hru - ε * (r:ℤ) * hxy
        + 5 * (x * w - y * u + (r:ℤ) * Y) * hY
    have h2 : ((r : ℤ)) ^ 2 ∣ (x * u + 5 * y * w) ^ 2 :=
      ⟨ε * kq - 5 * Y ^ 2, by linear_combination -hsq⟩
    have hdX : (r : ℤ) ∣ (x * u + 5 * y * w) :=
      hrZ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ((r:ℕ):ℤ) two_ne_zero) h2)
    obtain ⟨X, hX⟩ := hdX
    refine ⟨X, Y, ?_⟩
    refine mul_left_cancel₀ hrne2 ?_
    rw [hX] at hsq
    linear_combination -hsq
  · obtain ⟨Y, hY⟩ := hd
    have hsq : (ε * (r:ℤ)) * ((r:ℤ) * kq)
        = (x * u - 5 * y * w) ^ 2 + 5 * ((r:ℤ) * Y) ^ 2 := by
      linear_combination (x ^ 2 + 5 * y ^ 2) * hru - ε * (r:ℤ) * hxy
        + 5 * (x * w + y * u + (r:ℤ) * Y) * hY
    have h2 : ((r : ℤ)) ^ 2 ∣ (x * u - 5 * y * w) ^ 2 :=
      ⟨ε * kq - 5 * Y ^ 2, by linear_combination -hsq⟩
    have hdX : (r : ℤ) ∣ (x * u - 5 * y * w) :=
      hrZ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ((r:ℕ):ℤ) two_ne_zero) h2)
    obtain ⟨X, hX⟩ := hdX
    refine ⟨X, Y, ?_⟩
    refine mul_left_cancel₀ hrne2 ?_
    rw [hX] at hsq
    linear_combination -hsq

lemma descent20 (p : ℕ) (hp : p.Prime)
    (hIH : ∀ r : ℕ, r.Prime → r < p → IsSquare (-5 : ZMod r) →
      (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = (r : ℤ)) ∨
      (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 2 * (r : ℤ))) :
    ∀ k : ℕ, 0 < k → k < p → (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = (k : ℤ) * p) →
    (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = (p : ℤ)) ∨
    (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 2 * (p : ℤ)) := by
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
      have hrZ : Prime ((r : ℕ) : ℤ) := natPrime_int hr
      have hrZdvd : ((r : ℕ) : ℤ) ∣ x ^ 2 + 5 * y ^ 2 := by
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
          exact ⟨c - y ^ 2, by push_cast at hc ⊢; linear_combination hc⟩
        obtain ⟨x₁, rfl⟩ := h5x
        refine IH k₁ (by nlinarith) hk₁0 (by nlinarith) ⟨y, x₁, ?_⟩
        have h5ne : (5 : ℤ) ≠ 0 := by norm_num
        refine mul_left_cancel₀ h5ne ?_
        rw [show (5:ℤ) * ((y:ℤ) ^ 2 + 5 * x₁ ^ 2) = ((5:ℤ)*x₁) ^ 2 + 5 * y ^ 2 by ring,
          hxy]
        push_cast
        ring
      · by_cases hry : (r : ℤ) ∣ y
        ·
          have hrx : (r : ℤ) ∣ x := by
            refine hrZ.dvd_of_dvd_pow (n := 2) ?_
            obtain ⟨c, hc⟩ := hrZdvd
            obtain ⟨d, hd⟩ := hry
            exact ⟨c - 5 * (r:ℤ) * d ^ 2, by rw [hd] at hc; linear_combination hc⟩
          obtain ⟨x₁, rfl⟩ := hrx
          obtain ⟨y₁, rfl⟩ := hry
          have hrk₁ : (r : ℕ) ∣ k₁ := by
            have hdvdZ : ((r : ℕ) : ℤ) ∣ (k₁ : ℤ) * p := by
              have hcan : ((r:ℤ)) * ((k₁:ℤ) * (p:ℤ))
                  = (r:ℤ) * ((r:ℤ) * (x₁ ^ 2 + 5 * y₁ ^ 2)) := by
                push_cast at hxy
                linear_combination -hxy
              have := mul_left_cancel₀ (by positivity : ((r:ℕ):ℤ) ≠ 0) hcan
              exact ⟨x₁ ^ 2 + 5 * y₁ ^ 2, this⟩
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
        ·
          haveI : Fact r.Prime := ⟨hr⟩
          have hy0 : ((y : ZMod r)) ≠ 0 := by
            intro h0
            exact hry (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y r).mp h0)
          have hmod : ((x : ZMod r)) ^ 2 + 5 * ((y : ZMod r)) ^ 2 = 0 := by
            obtain ⟨c, hc⟩ := hrZdvd
            have hcast := congrArg (fun t : ℤ => (t : ZMod r)) hc
            push_cast at hcast
            rw [ZMod.natCast_self, zero_mul] at hcast
            exact hcast
          have hsqr : IsSquare (-5 : ZMod r) := by
            refine ⟨(x : ZMod r) * ((y : ZMod r))⁻¹, ?_⟩
            field_simp
            linear_combination -hmod
          have hxyr : x ^ 2 + 5 * y ^ 2 = ((r:ℕ):ℤ) * ((k₁:ℤ) * (p:ℤ)) := by
            push_cast at hxy ⊢
            linear_combination hxy
          rcases hIH r hr (by omega) hsqr with ⟨u, w, huw⟩ | ⟨u, w, huw⟩
          · obtain ⟨X, Y, hXY⟩ :=
              div20 hr hrodd (Or.inl rfl)
                (show (1:ℤ) * (r:ℤ) = u ^ 2 + 5 * w ^ 2 by linear_combination -huw)
                hxyr
            refine IH k₁ (by nlinarith) hk₁0 (by nlinarith) ⟨X, Y, ?_⟩
            push_cast
            linear_combination hXY
          · obtain ⟨X, Y, hXY⟩ :=
              div20 hr hrodd (Or.inr rfl)
                (show (2:ℤ) * (r:ℤ) = u ^ 2 + 5 * w ^ 2 by linear_combination -huw)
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
      ·
        refine IH k'' (by omega) hk''0 (by omega) ⟨a, b, ?_⟩
        have h4 : (4 : ℤ) ≠ 0 := by norm_num
        refine mul_left_cancel₀ h4 ?_
        rw [ha, hb] at hxy
        push_cast at hxy ⊢
        linear_combination hxy
      · exfalso
        rw [ha, hb] at hxy
        push_cast at hxy
        have hK : 4 * (a ^ 2 + 5 * b ^ 2 + 5 * b - (k'':ℤ) * (p:ℤ)) = -5 := by
          linear_combination hxy
        omega
      · exfalso
        rw [ha, hb] at hxy
        push_cast at hxy
        have hK : 4 * (a ^ 2 + a + 5 * b ^ 2 - (k'':ℤ) * (p:ℤ)) = -1 := by
          linear_combination hxy
        omega
      · exfalso
        rw [ha, hb] at hxy
        push_cast at hxy
        have hK : 4 * (a ^ 2 + a + 5 * b ^ 2 + 5 * b - (k'':ℤ) * (p:ℤ)) = -6 := by
          linear_combination hxy
        omega

theorem prime_sq5_or_double : ∀ p : ℕ, p.Prime → IsSquare (-5 : ZMod p) →
    (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = (p : ℤ)) ∨
    (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 2 * (p : ℤ)) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p IHp =>
    intro hp hsq
    by_cases hp2 : p = 2
    · subst hp2
      exact Or.inr ⟨2, 0, by norm_num⟩
    by_cases hp3 : p = 3
    · subst hp3
      exact Or.inr ⟨1, 1, by norm_num⟩
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      rcases (by omega : p = 4 ∨ 5 ≤ p) with h4 | h
      · exfalso
        subst h4
        exact (by decide : ¬ Nat.Prime 4) hp
      · exact h
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := hsq
    set s : ℤ := ((r.val : ℕ) : ℤ) with hs
    have hcast : ((s : ℤ) : ZMod p) = r := by
      rw [hs]
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id]
    have hdvd : (p : ℤ) ∣ s ^ 2 + 5 := by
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
    refine descent20 p hp
      (fun q hq hqlt hqs => IHp q hqlt hq hqs) kz.toNat (by omega) (by omega)
      ⟨s, 1, ?_⟩
    have hc : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
    rw [hc]
    linear_combination hkz

lemma sq5_mul {a b : ℤ} (ha : ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = a)
    (hb : ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = b) :
    ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = a * b := by
  obtain ⟨x, y, hx⟩ := ha
  obtain ⟨u, v, hu⟩ := hb
  exact ⟨x * u + 5 * y * v, x * v - y * u, by rw [← hx, ← hu]; ring⟩

lemma sq5_quarter {N : ℤ} (h : ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 4 * N) :
    ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = N := by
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
    have hK : 4 * (a ^ 2 + 5 * b ^ 2 + 5 * b - N) = -5 := by linear_combination hxy
    omega
  · exfalso
    rw [ha, hb] at hxy
    have hK : 4 * (a ^ 2 + a + 5 * b ^ 2 - N) = -1 := by linear_combination hxy
    omega
  · exfalso
    rw [ha, hb] at hxy
    have hK : 4 * (a ^ 2 + a + 5 * b ^ 2 + 5 * b - N) = -6 := by linear_combination hxy
    omega

lemma two_not_bad : IsSquare (-5 : ZMod 2) := by decide
lemma five_not_bad : IsSquare (-5 : ZMod 5) := by decide

lemma qmod4_of_P {q : ℕ} (hodd : (Nat.mod q 2) = 1) {u w : ℤ}
    (huw : u ^ 2 + 5 * w ^ 2 = (q : ℤ)) : (Nat.mod q 4) = 1 := by
  simp only [natRemainder_eq] at *
  have hq4 : (HMod.hMod ((q : ℤ)) 4) = 1 := by
    rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd w with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rw [ha, hb] at huw
    · exfalso
      have h2 : 2 * (2 * a ^ 2 + 10 * b ^ 2) = (q:ℤ) := by linear_combination huw
      omega
    · have h4 : 4 * (a ^ 2 + 5 * b ^ 2 + 5 * b) + 5 = (q:ℤ) := by linear_combination huw
      omega
    · have h4 : 4 * (a ^ 2 + a + 5 * b ^ 2) + 1 = (q:ℤ) := by linear_combination huw
      omega
    · exfalso
      have h2 : 2 * (2*a^2 + 2*a + 10*b^2 + 10*b + 3) = (q:ℤ) := by linear_combination huw
      omega
  omega

lemma qmod4_of_M {q : ℕ} (hodd : (Nat.mod q 2) = 1) {u w : ℤ}
    (huw : u ^ 2 + 5 * w ^ 2 = 2 * (q : ℤ)) : (Nat.mod q 4) = 3 := by
  simp only [natRemainder_eq] at *
  have hq4 : (HMod.hMod ((q : ℤ)) 4) = 3 := by
    rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd w with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rw [ha, hb] at huw
    · exfalso
      have h2 : 4 * (a ^ 2 + 5 * b ^ 2) = 2 * (q:ℤ) := by linear_combination huw
      have hoddZ : (HMod.hMod ((q:ℤ)) 2) = 1 := by omega
      omega
    · exfalso
      have h4 : 4 * a ^ 2 + 20 * b ^ 2 + 20 * b + 5 = 2 * (q:ℤ) := by
        linear_combination huw
      omega
    · exfalso
      have h4 : 4 * a ^ 2 + 4 * a + 1 + 20 * b ^ 2 = 2 * (q:ℤ) := by
        linear_combination huw
      omega
    · obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
      obtain ⟨d, hd⟩ := Int.even_mul_succ_self b
      have h8 : 8 * (c + 5 * d) + 6 = 2 * (q:ℤ) := by
        linear_combination huw - 4 * hc - 20 * hd
      omega
  omega

lemma val_transfer {p c N' : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (hc0 : c ≠ 0) (hN'0 : N' ≠ 0) :
    multiplicity p (c * N') = multiplicity p N' := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.multiplicity_mul hc0 hN'0, multiplicity_eq_zero_of_not_dvd hc, zero_add]

theorem sq5_of_conditions : ∀ N : ℕ, 0 < N →
    (∀ p : ℕ, p.Prime → ¬ IsSquare (-5 : ZMod p) → Even (multiplicity p N)) →
    (∃ e m : ℕ, N = 2 ^ e * m ∧ (Nat.mod m 2) = 1 ∧
      (((Nat.mod e 2) = 0 ∧ (Nat.mod m 4) = 1) ∨ ((Nat.mod e 2) = 1 ∧ (Nat.mod m 4) = 3))) →
    ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = (N : ℤ) := by
  simp only [natRemainder_eq] at *
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
    intro hN0 hbadval hχ
    obtain ⟨e, m, hNm, hmodd, hχ2⟩ := hχ
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hNm; omega
      · exact h
    have h2e0 : (0:ℕ) < 2 ^ e := by positivity
    by_cases hm1 : m = 1
    · subst hm1
      rcases hχ2 with ⟨he, -⟩ | ⟨-, h3⟩
      · obtain ⟨e', he'⟩ : ∃ e', e = 2 * e' := ⟨e / 2, by omega⟩
        refine ⟨(2 : ℤ) ^ e', 0, ?_⟩
        rw [hNm, he']
        push_cast
        ring
      · omega
    · set q := m.minFac with hqdef
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hqodd : (HMod.hMod q 2) = 1 := by
        rcases hq.eq_two_or_odd with h | h
        · exfalso
          have h2m : (2:ℕ) ∣ m := h ▸ hqm
          omega
        · exact h
      have hq2 : 2 ≤ q := hq.two_le
      have hq3 : 3 ≤ q := by omega
      obtain ⟨m₁, hm₁⟩ := hqm
      have hm₁0 : 0 < m₁ := by
        rcases Nat.eq_zero_or_pos m₁ with h | h
        · subst h; simp at hm₁; omega
        · exact h
      have hm₁odd : (HMod.hMod m₁ 2) = 1 := by
        by_contra h2
        have h2' : (2:ℕ) ∣ m₁ := by omega
        have h2m : (2:ℕ) ∣ m := hm₁ ▸ h2'.mul_left q
        omega
      have hm₁lt : m₁ < m := by nlinarith
      by_cases hqbad : IsSquare (-5 : ZMod q)
      · by_cases hq5 : q = 5
        ·
          have hq14 : (HMod.hMod q 4) = 1 := by omega
          have hm4 : (HMod.hMod m 4) = (HMod.hMod (1 * (HMod.hMod m₁ 4)) 4) := by
            rw [hm₁, Nat.mul_mod, hq14]
          have hrec := IHN (2 ^ e * m₁)
            (by
              rw [hNm]
              exact mul_lt_mul_of_pos_left hm₁lt h2e0)
            (by positivity)
            (fun p hp hbad => by
              have hp5 : p ≠ 5 := fun h => hbad (h ▸ five_not_bad)
              have hval : multiplicity p N = multiplicity p (2 ^ e * m₁) := by
                rw [hNm, hm₁, hq5,
                  show 2 ^ e * (5 * m₁) = 5 * (2 ^ e * m₁) by ring]
                exact val_transfer hp
                  (fun hd => hp5 ((Nat.prime_dvd_prime_iff_eq hp
                    (by decide : Nat.Prime 5)).mp hd))
                  (by norm_num) (by positivity)
              rw [← hval]
              exact hbadval p hp hbad)
            ⟨e, m₁, rfl, hm₁odd, by
              rcases hχ2 with ⟨he, h4⟩ | ⟨he, h4⟩
              · exact Or.inl ⟨he, by omega⟩
              · exact Or.inr ⟨he, by omega⟩⟩
          obtain ⟨x, y, hxy⟩ := hrec
          push_cast at hxy
          refine ⟨5 * y, x, ?_⟩
          rw [hNm, hm₁, hq5]
          push_cast
          linear_combination 5 * hxy
        · rcases prime_sq5_or_double q hq hqbad with ⟨u, w, huw⟩ | ⟨u, w, huw⟩
          ·
            have hq4 : (HMod.hMod q 4) = 1 := qmod4_of_P hqodd huw
            have hm4 : (HMod.hMod m 4) = (HMod.hMod (1 * (HMod.hMod m₁ 4)) 4) := by
              rw [hm₁, Nat.mul_mod, hq4]
            have hrec := IHN (2 ^ e * m₁)
              (by
                rw [hNm]
                exact mul_lt_mul_of_pos_left hm₁lt h2e0)
              (by positivity)
              (fun p hp hbad => by
                have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                have hval : multiplicity p N = multiplicity p (2 ^ e * m₁) := by
                  rw [hNm, hm₁, show 2 ^ e * (q * m₁) = q * (2 ^ e * m₁) by ring]
                  exact val_transfer hp
                    (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                    (by omega) (by positivity)
                rw [← hval]
                exact hbadval p hp hbad)
              ⟨e, m₁, rfl, hm₁odd, by
                rcases hχ2 with ⟨he, h4⟩ | ⟨he, h4⟩
                · exact Or.inl ⟨he, by omega⟩
                · exact Or.inr ⟨he, by omega⟩⟩
            obtain ⟨x, y, hxy⟩ := hrec
            obtain ⟨X, Y, hXY⟩ := sq5_mul ⟨u, w, huw⟩ ⟨x, y, hxy⟩
            refine ⟨X, Y, ?_⟩
            rw [hXY, hNm, hm₁]
            push_cast
            ring
          ·
            have hq4 : (HMod.hMod q 4) = 3 := qmod4_of_M hqodd huw
            have hm4 : (HMod.hMod m 4) = (HMod.hMod (3 * (HMod.hMod m₁ 4)) 4) := by
              rw [hm₁, Nat.mul_mod, hq4]
            rcases hχ2 with ⟨he, h4⟩ | ⟨he, h4⟩
            ·
              have hrec := IHN (2 ^ (e+1) * m₁)
                (by
                  rw [hNm, show (2:ℕ) ^ (e+1) * m₁ = 2 ^ e * (2 * m₁) by ring]
                  refine mul_lt_mul_of_pos_left ?_ h2e0
                  nlinarith)
                (by positivity)
                (fun p hp hbad => by
                  have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                  have hp2 : p ≠ 2 := fun h => hbad (h ▸ two_not_bad)
                  have hval : multiplicity p N = multiplicity p (2 ^ (e+1) * m₁) := by
                    rw [hNm, hm₁,
                      show 2 ^ e * (q * m₁) = q * (2 ^ e * m₁) by ring,
                      show 2 ^ (e+1) * m₁ = 2 * (2 ^ e * m₁) by ring,
                      val_transfer hp
                        (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                        (by omega) (by positivity),
                      val_transfer hp
                        (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp
                          (by decide : Nat.Prime 2)).mp hd))
                        (by norm_num) (by positivity)]
                  rw [← hval]
                  exact hbadval p hp hbad)
                ⟨e + 1, m₁, rfl, hm₁odd, Or.inr ⟨by omega, by omega⟩⟩
              obtain ⟨x, y, hxy⟩ := hrec
              obtain ⟨X, Y, hXY⟩ := sq5_mul ⟨u, w, huw⟩ ⟨x, y, hxy⟩
              refine sq5_quarter ⟨X, Y, ?_⟩
              rw [hXY, hNm, hm₁]
              push_cast
              ring
            ·
              obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
              have hrec := IHN (2 ^ e' * m₁)
                (by
                  rw [hNm]
                  calc 2 ^ e' * m₁ < 2 ^ e' * m :=
                        mul_lt_mul_of_pos_left hm₁lt (by positivity)
                    _ ≤ 2 ^ (e'+1) * m :=
                        Nat.mul_le_mul_right m
                          (Nat.pow_le_pow_right (by norm_num) (by omega)))
                (by positivity)
                (fun p hp hbad => by
                  have hpq : p ≠ q := fun h => hbad (h ▸ hqbad)
                  have hp2 : p ≠ 2 := fun h => hbad (h ▸ two_not_bad)
                  have hval : multiplicity p N = multiplicity p (2 ^ e' * m₁) := by
                    rw [hNm, hm₁,
                      show 2 ^ (e'+1) * (q * m₁) = 2 * (q * (2 ^ e' * m₁)) by ring,
                      val_transfer hp
                        (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp
                          (by decide : Nat.Prime 2)).mp hd))
                        (by norm_num) (by positivity),
                      val_transfer hp
                        (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                        (by omega) (by positivity)]
                  rw [← hval]
                  exact hbadval p hp hbad)
                ⟨e', m₁, rfl, hm₁odd, Or.inl ⟨by omega, by omega⟩⟩
              obtain ⟨x, y, hxy⟩ := hrec
              obtain ⟨X, Y, hXY⟩ := sq5_mul ⟨u, w, huw⟩ ⟨x, y, hxy⟩
              refine ⟨X, Y, ?_⟩
              rw [hXY, hNm, hm₁]
              push_cast
              ring
      ·
        have hvalq : Even (multiplicity q N) := hbadval q hq hqbad
        have hq2e : ¬ q ∣ 2 ^ e := by
          intro hdvd
          have hq2' : q ∣ 2 := hq.dvd_of_dvd_pow hdvd
          have := Nat.le_of_dvd (by norm_num) hq2'
          omega
        have hvalN : multiplicity q N = multiplicity q m := by
          rw [hNm, show (2:ℕ) ^ e * m = m * 2 ^ e by ring]
          haveI : Fact q.Prime := ⟨hq⟩
          rw [Nat.multiplicity_mul (by omega) (by positivity),
            multiplicity_eq_zero_of_not_dvd hq2e, add_zero]
        have hqm₁ : q ∣ m₁ := by
          by_contra hqm₁
          haveI : Fact q.Prime := ⟨hq⟩
          have hv : multiplicity q m = 1 := by
            rw [hm₁, Nat.multiplicity_mul (by omega) (by omega),
              Nat.multiplicity_self (by omega), multiplicity_eq_zero_of_not_dvd hqm₁]
          rw [hvalN, hv] at hvalq
          obtain ⟨t, ht⟩ := hvalq
          omega
        obtain ⟨m₂, hm₂⟩ := hqm₁
        have hm₂0 : 0 < m₂ := by
          rcases Nat.eq_zero_or_pos m₂ with h | h
          · subst h; simp at hm₂; omega
          · exact h
        have hm₂odd : (HMod.hMod m₂ 2) = 1 := by
          by_contra h2
          have h2' : (2:ℕ) ∣ m₂ := by omega
          have h2m : (2:ℕ) ∣ m₁ := hm₂ ▸ h2'.mul_left q
          omega
        have hrec := IHN (2 ^ e * m₂)
          (by
            rw [hNm]
            refine mul_lt_mul_of_pos_left ?_ h2e0
            nlinarith)
          (by positivity)
          (fun p hp hbad => by
            by_cases hpq : p = q
            · have hval : multiplicity q N = 2 + multiplicity q (2 ^ e * m₂) := by
                haveI : Fact q.Prime := ⟨hq⟩
                rw [hvalN, hm₁, hm₂,
                  show q * (q * m₂) = q ^ 2 * m₂ by ring,
                  Nat.multiplicity_mul (by positivity) (by omega),
                  Nat.multiplicity_prime_pow,
                  show (2:ℕ) ^ e * m₂ = m₂ * 2 ^ e by ring,
                  Nat.multiplicity_mul (by omega) (by positivity),
                  multiplicity_eq_zero_of_not_dvd hq2e, add_zero]
              have hEv := hbadval q hq hqbad
              rw [hval] at hEv
              rw [hpq]
              obtain ⟨t, ht⟩ := hEv
              exact ⟨t - 1, by omega⟩
            · have hval : multiplicity p N = multiplicity p (2 ^ e * m₂) := by
                rw [hNm, hm₁, hm₂,
                  show 2 ^ e * (q * (q * m₂)) = q * (q * (2 ^ e * m₂)) by ring,
                  val_transfer hp
                    (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                    (by omega) (by positivity),
                  val_transfer hp
                    (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
                    (by omega) (by positivity)]
              rw [← hval]
              exact hbadval p hp hbad)
          ⟨e, m₂, rfl, hm₂odd, by
            rcases (by omega : (HMod.hMod q 4) = 1 ∨ (HMod.hMod q 4) = 3) with hq4 | hq4
            · have hm4a : (HMod.hMod m 4) = (HMod.hMod (1 * (HMod.hMod m₁ 4)) 4) := by
                rw [hm₁, Nat.mul_mod, hq4]
              have hm4b : (HMod.hMod m₁ 4) = (HMod.hMod (1 * (HMod.hMod m₂ 4)) 4) := by
                rw [hm₂, Nat.mul_mod, hq4]
              rcases hχ2 with ⟨he, h4⟩ | ⟨he, h4⟩
              · exact Or.inl ⟨he, by omega⟩
              · exact Or.inr ⟨he, by omega⟩
            · have hm4a : (HMod.hMod m 4) = (HMod.hMod (3 * (HMod.hMod m₁ 4)) 4) := by
                rw [hm₁, Nat.mul_mod, hq4]
              have hm4b : (HMod.hMod m₁ 4) = (HMod.hMod (3 * (HMod.hMod m₂ 4)) 4) := by
                rw [hm₂, Nat.mul_mod, hq4]
              rcases hχ2 with ⟨he, h4⟩ | ⟨he, h4⟩
              · exact Or.inl ⟨he, by omega⟩
              · exact Or.inr ⟨he, by omega⟩⟩
        obtain ⟨x, y, hxy⟩ := hrec
        obtain ⟨X, Y, hXY⟩ :=
          sq5_mul (a := ((q:ℤ)) ^ 2) ⟨(q:ℤ), 0, by ring⟩ ⟨x, y, hxy⟩
        refine ⟨X, Y, ?_⟩
        rw [hXY, hNm, hm₁, hm₂]
        push_cast
        ring

end Disc20

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
