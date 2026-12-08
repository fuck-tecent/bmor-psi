import Mathlib

theorem Conjectures.Goldbach.KcTargetLem36ExceptionalEndpoints : ((∀ a b N m n r s : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → Nat.Coprime a N → Nat.Coprime b N →
    b * m * n + a * N = a * r * s + b * N → Nat.Coprime b s ∧ Nat.Coprime a n) ∧
(∀ a b m n r s z : ℕ, 1 ≤ z →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ z) → (∀ p : ℕ, p.Prime → p ∣ b → p ≤ z) →
    (∀ p : ℕ, p.Prime → p ∣ m → z < p) → (∀ p : ℕ, p.Prime → p ∣ r → z < p) →
    Nat.Coprime a b → b * m * n = a * r * s → b ∣ s ∧ a ∣ n)) := by
  constructor
  · intro a b N m n r s ha hb hab haN hbN h
    have key : ∀ p : ℕ, Nat.Prime p → p ∣ b → p ∣ s → False := by
      intro p hp hpb hps
      have hmod : b * m * n + a * N ≡ a * r * s + b * N [MOD p] := by rw [h]
      have hbmn : b * m * n ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact (hpb.mul_right m).mul_right n
      have hbN0 : b * N ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact hpb.mul_right N
      have hars : a * r * s ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]
        have h1 : p ∣ s * r := hps.mul_right r
        have h2 : p ∣ a * (s * r) := h1.mul_left a
        simpa [mul_comm, mul_left_comm, mul_assoc] using h2
      have hL : b * m * n + a * N ≡ 0 + a * N [MOD p] :=
        hbmn.add (Nat.ModEq.refl (a * N))
      have hR : a * r * s + b * N ≡ 0 + 0 [MOD p] :=
        hars.add hbN0
      have h3 : a * N ≡ 0 [MOD p] := by
        have h4 : 0 + a * N ≡ 0 + 0 [MOD p] := hL.symm.trans (hmod.trans hR)
        simpa using h4
      have hpaN : p ∣ a * N := Nat.modEq_zero_iff_dvd.mp h3
      rcases hp.dvd_mul.mp hpaN with hpa | hpN
      · have hg : Nat.gcd a b = 1 := Nat.coprime_iff_gcd_eq_one.mp hab
        have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
        rw [hg] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
      · have hg : Nat.gcd b N = 1 := Nat.coprime_iff_gcd_eq_one.mp hbN
        have hd : p ∣ Nat.gcd b N := Nat.dvd_gcd hpb hpN
        rw [hg] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
    have key2 : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∣ n → False := by
      intro p hp hpa hpn
      have hmod : b * m * n + a * N ≡ a * r * s + b * N [MOD p] := by rw [h]
      have hbmn : b * m * n ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]
        have h1 : p ∣ m * n := hpn.mul_left m
        have h2 : p ∣ b * (m * n) := h1.mul_left b
        simpa [mul_assoc] using h2
      have haN0 : a * N ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact hpa.mul_right N
      have hars : a * r * s ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact (hpa.mul_right r).mul_right s
      have hL : b * m * n + a * N ≡ 0 + 0 [MOD p] :=
        hbmn.add haN0
      have hR : a * r * s + b * N ≡ 0 + b * N [MOD p] :=
        hars.add (Nat.ModEq.refl (b * N))
      have h3 : b * N ≡ 0 [MOD p] := by
        have h4 : 0 + b * N ≡ 0 + 0 [MOD p] := hR.symm.trans (hmod.symm.trans hL)
        simpa using h4
      have hpbN : p ∣ b * N := Nat.modEq_zero_iff_dvd.mp h3
      rcases hp.dvd_mul.mp hpbN with hpb | hpN
      · have hg : Nat.gcd a b = 1 := Nat.coprime_iff_gcd_eq_one.mp hab
        have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
        rw [hg] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
      · have hg : Nat.gcd a N = 1 := Nat.coprime_iff_gcd_eq_one.mp haN
        have hd : p ∣ Nat.gcd a N := Nat.dvd_gcd hpa hpN
        rw [hg] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
    refine ⟨?_, ?_⟩
    · by_contra hc
      have hg : Nat.gcd b s ≠ 1 := fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1)
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      exact key p hp (hpg.trans (Nat.gcd_dvd_left b s)) (hpg.trans (Nat.gcd_dvd_right b s))
    · by_contra hc
      have hg : Nat.gcd a n ≠ 1 := fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1)
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      exact key2 p hp (hpg.trans (Nat.gcd_dvd_left a n)) (hpg.trans (Nat.gcd_dvd_right a n))
  · intro a b m n r s z hz ha_le hb_le hm_gt hr_gt hab h
    have hb_dvd : b ∣ a * r * s := ⟨m * n, by rw [← h]; ring⟩
    have hb_rs : b ∣ r * s := by
      have h1 : b ∣ a * (r * s) := by simpa [mul_assoc] using hb_dvd
      exact hab.symm.dvd_of_dvd_mul_left h1
    have hbr : Nat.Coprime b r := by
      by_contra hc
      have hg : Nat.gcd b r ≠ 1 := fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1)
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_left b r)
      have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_right b r)
      have h1 := hb_le p hp hpb
      have h2 := hr_gt p hp hpr
      omega
    have ha_dvd : a ∣ b * m * n := ⟨r * s, by rw [h]; ring⟩
    have ha_mn : a ∣ m * n := by
      have h1 : a ∣ b * (m * n) := by simpa [mul_assoc] using ha_dvd
      exact hab.dvd_of_dvd_mul_left h1
    have ham : Nat.Coprime a m := by
      by_contra hc
      have hg : Nat.gcd a m ≠ 1 := fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1)
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a m)
      have hpm : p ∣ m := hpg.trans (Nat.gcd_dvd_right a m)
      have h1 := ha_le p hp hpa
      have h2 := hm_gt p hp hpm
      omega
    exact ⟨hbr.dvd_of_dvd_mul_left hb_rs, ham.dvd_of_dvd_mul_left ha_mn⟩
