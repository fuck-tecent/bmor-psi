import Mathlib

namespace TtsAux

open ArithmeticFunction

theorem sig_eq (m : ℕ) : m.divisors.sum id = sigma 1 m := by
  rw [sigma_one_apply]
  rfl

theorem sig_mul {m k : ℕ} (h : Nat.Coprime m k) : sigma 1 (m * k) = sigma 1 m * sigma 1 k :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem sig_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

theorem sig_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]
  ring

theorem le_sig {m : ℕ} (hm : 0 < m) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')

theorem geom_bound (p e : ℕ) (hp : 3 ≤ p) :
    2 * (∑ i ∈ Finset.range (e+1), p^i) + 1 ≤ 3 * p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hsum : ∑ i ∈ Finset.range (e+1), p^(i+1) = p * ∑ i ∈ Finset.range (e+1), p^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum, pow_succ]
    have h2 := Nat.mul_le_mul_left p ih
    nlinarith

/-- A prime dividing the divisor sum of an odd number `s` is below `3s/2`. -/
theorem dvd_sig_bound {b s : ℕ} (hb : b.Prime) (hs : 0 < s) (hodd : Odd s)
    (hd : b ∣ sigma 1 s) : 2 * b < 3 * s := by
  rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hs.ne'] at hd
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsuppProd_iff hb.prime).mp hd
  have hp' : p ∈ s.primeFactors := by
    rw [← Nat.support_factorization]
    exact hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'
  have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hp'
  have hp3 : 3 ≤ p := by
    have h2 := hpp.two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · have hp2 : p = 2 := by omega
      rw [hp2] at hps
      exact absurd (even_iff_two_dvd.mpr hps) (Nat.not_even_iff_odd.mpr hodd)
    · exact h
  have hpe : p ^ (s.factorization p) ∣ s := Nat.ordProj_dvd s p
  have hle : p ^ (s.factorization p) ≤ s := Nat.le_of_dvd hs hpe
  have hsig := sigma_one_apply_prime_pow (i := s.factorization p) hpp
  have hpos : 0 < sigma 1 (p ^ (s.factorization p)) := by
    rw [hsig]
    exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) (by simp)
  have hbl : b ≤ sigma 1 (p ^ (s.factorization p)) := Nat.le_of_dvd hpos hdp
  have hg := geom_bound p (s.factorization p) hp3
  rw [← hsig] at hg
  omega

theorem ml {b c : ℕ} (hb : 5 ≤ b) (hbc : b < c) (h1 : c ∣ b^2+b+1) (h2 : b ∣ c+1) : False := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by
    by_contra h
    push_neg at h
    interval_cases k <;> omega
  have hm' : ((b:ℤ)^2 + b + 1) = c*m := by exact_mod_cast hm
  have hk' : ((c:ℤ) + 1) = b*k := by exact_mod_cast hk
  have hdiv : (b:ℤ) ∣ (m:ℤ) + 1 := ⟨(m:ℤ)*k - b - 1, by linear_combination (m:ℤ) * hk' + hm'⟩
  have hble : (b:ℤ) ≤ m + 1 := Int.le_of_dvd (by positivity) hdiv
  have hk2' : (2:ℤ) ≤ k := by exact_mod_cast hk2
  have hb5 : (5:ℤ) ≤ b := by exact_mod_cast hb
  have hc0 : (0:ℤ) ≤ c := by positivity
  have hcge : 2 * (b:ℤ) - 1 ≤ c := by nlinarith
  nlinarith [mul_nonneg (show (0:ℤ) ≤ m + 1 - b by linarith) hc0,
    mul_nonneg (show (0:ℤ) ≤ b - 1 by linarith) (show (0:ℤ) ≤ c - (2*b - 1) by linarith)]

theorem caseI {a b c s : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s) (hcle : c < 2 * s) :
    c^5 < 2^7*a^2*b^2*s^7 := by
  have h1 : c^5 < (2*s)^5 := Nat.pow_lt_pow_left hcle (by norm_num)
  have h2 : 1 ≤ a^2*b^2*s^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc c^5 < (2*s)^5 := h1
    _ = 32 * s^5 * 1 := by ring
    _ ≤ 128 * s^5 * (a^2*b^2*s^2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) h2
    _ = 2^7*a^2*b^2*s^7 := by ring

theorem quad4 {a : ℕ} (ha : 5 ≤ a) : 4 * (a^2+a+1) ≤ 5 * a^2 := by
  have h : 5 * a ≤ a^2 := by rw [pow_two]; exact Nat.mul_le_mul_right a ha
  omega

theorem caseII {a b c s : ℕ} (ha5 : 5 ≤ a) (hab : a < b) (hcleA : c ≤ a^2+a+1)
    (hb2s : b < 2 * s) : c^5 < 2^7*a^2*b^2*s^7 := by
  have hA4 := quad4 ha5
  have h1 : (4*c)^5 ≤ (5*a^2)^5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : a^7 < (2*s)^7 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : a^2 ≤ b^2 := Nat.pow_le_pow_left hab.le 2
  have h4 : a^2 * a^2 * a^7 < a^2 * b^2 * (2*s)^7 := by
    have : 0 < a^2 * a^2 := by positivity
    calc a^2 * a^2 * a^7 < a^2 * a^2 * (2*s)^7 := Nat.mul_lt_mul_of_pos_left h2 this
      _ ≤ a^2 * b^2 * (2*s)^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
  have h5 : 3125 * a^10 < 1024 * a^11 := by
    have : 0 < a^10 := by positivity
    have e : 1024 * a^11 = 1024 * a * a^10 := by ring
    rw [e]
    exact Nat.mul_lt_mul_of_pos_right (by omega) this
  have e1 : (4*c)^5 = 1024 * c^5 := by ring
  have e2 : (5*a^2)^5 = 3125 * a^10 := by ring
  have e3 : a^2 * a^2 * a^7 = a^11 := by ring
  have e4 : a^2 * b^2 * (2*s)^7 = 2^7*a^2*b^2*s^7 := by ring
  rw [e1, e2] at h1
  rw [e3, e4] at h4
  omega

theorem caseII_contra1 {a b c : ℕ} (hab : a < b) (hbc : b < c) (h : b * c ≤ a^2+a+1) : False := by
  have h1 : (a+1) * (a+2) ≤ b * c := Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [h1, h]

theorem caseII_contra2 {a b c : ℕ} (hab : a < b) (hcleA : c ≤ a^2+a+1) (h : b^2 ≤ c+1)
    (ha : 2 ≤ a) : False := by
  have h1 : (a+1)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith only [h1, h, hcleA, ha]

theorem sqA_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (h : b^2 ≤ a^2+a+1) : False := by
  have h1 : (a+1)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith only [h1, h, ha]

theorem caseIIIa {a b c s : ℕ} (ha5 : 5 ≤ a) (hab : a < b) (hcleB : c ≤ b^2+b+1)
    (hb2s : b^2 < 2 * s) : c^5 < 2^7*a^2*b^2*s^7 := by
  have hbb : b ≤ b^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left b (by omega)
  have hc4 : c < 4 * s := by omega
  have h1 : c^5 < (4*s)^5 := Nat.pow_lt_pow_left hc4 (by norm_num)
  have h2 : 8 ≤ a^2*b^2*s^2 := by
    have hs1 : 1 ≤ s^2 := Nat.one_le_iff_ne_zero.mpr (by have : 0 < s := (by omega); positivity)
    have ha2 : 25 ≤ a^2 := by
      have := Nat.pow_le_pow_left ha5 2
      simpa using this
    have hb2 : 25 ≤ b^2 := by
      have := Nat.pow_le_pow_left (show 5 ≤ b by omega) 2
      simpa using this
    calc 8 ≤ 25 * 25 * 1 := by norm_num
      _ ≤ a^2*b^2*s^2 := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) hs1
  calc c^5 < (4*s)^5 := h1
    _ = 128 * s^5 * 8 := by ring
    _ ≤ 128 * s^5 * (a^2*b^2*s^2) := Nat.mul_le_mul_left _ h2
    _ = 2^7*a^2*b^2*s^7 := by ring

theorem caseIIIb {a b c s : ℕ} (ha5 : 5 ≤ a) (hab : a < b) (hcleB : c ≤ b^2+b+1)
    (hbleA : b ≤ a^2+a+1) (h3s : 2 * b < 3 * s) : c^5 < 2^7*a^2*b^2*s^7 := by
  have hA4 := quad4 ha5
  have hB4 := quad4 (show 5 ≤ b by omega)
  have h1 : (4*c)^5 ≤ (5*b^2)^5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : (2*b)^7 < (3*s)^7 := Nat.pow_lt_pow_left h3s (by norm_num)
  have h4b : 4 * b ≤ 5 * a^2 := by omega
  have k1 : 1024 * c^5 ≤ 3125 * b^10 := by
    have e1 : (4*c)^5 = 1024 * c^5 := by ring
    have e2 : (5*b^2)^5 = 3125 * b^10 := by ring
    rw [e1, e2] at h1
    exact h1
  have k2 : 4 * b^10 ≤ 5 * a^2 * b^9 := by
    have e : 4 * b^10 = (4 * b) * b^9 := by ring
    rw [e]
    exact Nat.mul_le_mul_right (b^9) h4b
  have k3 : 128 * b^7 < 2187 * s^7 := by
    have e1 : (2*b)^7 = 128 * b^7 := by ring
    have e2 : (3*s)^7 = 2187 * s^7 := by ring
    rw [e1, e2] at h2
    exact h2
  have k4 : 128 * (a^2 * b^9) < 2187 * (a^2 * b^2 * s^7) := by
    have hp : 0 < a^2 * b^2 := by
      have : 0 < a := (by omega)
      have : 0 < b := (by omega)
      positivity
    have := Nat.mul_lt_mul_of_pos_left k3 hp
    have e1 : a^2 * b^2 * (128 * b^7) = 128 * (a^2 * b^9) := by ring
    have e2 : a^2 * b^2 * (2187 * s^7) = 2187 * (a^2 * b^2 * s^7) := by ring
    rw [e1, e2] at this
    exact this
  have e5 : 2^7*a^2*b^2*s^7 = 128 * (a^2 * b^2 * s^7) := by ring
  have e6 : 5 * a^2 * b^9 = 5 * (a^2 * b^9) := by ring
  rw [e6] at k2
  rw [e5]
  omega

theorem main (H s a b c : ℕ) (hH : 0<H) (hs : 0<s)
    (hHs : Nat.Coprime H s) (hHa : Nat.Coprime H a) (hHb : Nat.Coprime H b)
    (hHc : Nat.Coprime H c) (hsa : Nat.Coprime s a) (hsb : Nat.Coprime s b)
    (hsc : Nat.Coprime s c) (hab' : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc' : Nat.Coprime b c)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ha5 : 5≤a) (hab : a<b) (hbc : b<c)
    (hodd : Odd (H*s*a^2*b^2*c)) (hperf : (H*s*a^2*b^2*c).Perfect)
    (hbH : ¬ b ∣ sigma 1 H) (hcH : ¬ c ∣ sigma 1 H) :
    c^5 < 2^7*a^2*b^2*s^7 := by
  have hs_odd : Odd s := by
    have h := hodd
    simp only [Nat.odd_mul] at h
    exact h.1.1.1.2
  have hn0 : 0 < H*s*a^2*b^2*c := by
    have := ha.pos; have := hb.pos; have := hc.pos
    positivity
  have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).mp hperf
  rw [← sigma_one_apply] at hsum
  -- multiplicativity
  have c1 : Nat.Coprime (H*s*a^2*b^2) c :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left hHc hsc) (hac.pow_left 2)) (hbc'.pow_left 2)
  have c2 : Nat.Coprime (H*s*a^2) (b^2) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left hHb hsb) (hab'.pow_left 2)).pow_right 2
  have c3 : Nat.Coprime (H*s) (a^2) := (Nat.Coprime.mul_left hHa hsa).pow_right 2
  rw [sig_mul c1, sig_mul c2, sig_mul c3, sig_mul hHs, sig_sq ha, sig_sq hb, sig_prime hc] at hsum
  obtain ⟨SH, hSH⟩ : ∃ x, x = sigma 1 H := ⟨_, rfl⟩
  obtain ⟨SS, hSS⟩ : ∃ x, x = sigma 1 s := ⟨_, rfl⟩
  rw [← hSH, ← hSS] at hsum
  rw [← hSH] at hbH hcH
  have hHle : H ≤ SH := by rw [hSH]; exact le_sig hH
  have hsle : s ≤ SS := by rw [hSS]; exact le_sig hs
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  -- SS < 2 s
  have hSS2 : SS < 2 * s := by
    by_contra hcon
    push_neg at hcon
    have h1 : H * (2*s) * a^2 * b^2 * (c+1) ≤ SH * SS * (a^2+a+1) * (b^2+b+1) * (c+1) := by
      gcongr <;> omega
    have h2 : H * (2*s) * a^2 * b^2 * (c+1) = 2 * (H*s*a^2*b^2*c) + 2 * (H*s*a^2*b^2) := by ring
    have h3 : 0 < H*s*a^2*b^2 := by positivity
    nlinarith only [h1, h2, h3, hsum]
  -- c divides SS * A * B
  have hcn : c ∣ SH * SS * (a^2+a+1) * (b^2+b+1) * (c+1) := by
    rw [hsum]
    exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) 2
  have hcc1 : ¬ c ∣ c + 1 := by
    intro h
    have := (Nat.dvd_add_right (dvd_refl c)).mp h
    exact hc.one_lt.ne' (Nat.dvd_one.mp this)
  -- b^2 divides SS * A * (c+1)
  have hbB : ¬ b ∣ b^2+b+1 := by
    intro h
    have h' : b ∣ (b^2+b) + 1 := h
    have := (Nat.dvd_add_right (Dvd.dvd.add (Dvd.intro (b) (by ring)) (dvd_refl b))).mp h'
    exact hb.one_lt.ne' (Nat.dvd_one.mp this)
  have hbn : b^2 ∣ SH * (b^2+b+1) * (SS * (a^2+a+1) * (c+1)) := by
    have : b^2 ∣ SH * SS * (a^2+a+1) * (b^2+b+1) * (c+1) := by
      rw [hsum]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) c) 2
    have e : SH * (b^2+b+1) * (SS * (a^2+a+1) * (c+1)) = SH * SS * (a^2+a+1) * (b^2+b+1) * (c+1) := by
      ring
    rw [e]
    exact this
  have hcopb : Nat.Coprime (b^2) (SH * (b^2+b+1)) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hb).mpr hbH)
      ((Nat.Prime.coprime_iff_not_dvd hb).mpr hbB)
  have hb2n : b^2 ∣ SS * (a^2+a+1) * (c+1) := hcopb.dvd_of_dvd_mul_left hbn
  -- useful bounds
  -- case split on c
  have hcases : c ∣ SS ∨ c ∣ a^2+a+1 ∨ c ∣ b^2+b+1 := by
    rcases (Nat.Prime.dvd_mul hc).mp hcn with h | h
    · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
          · exact absurd h hcH
          · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact absurd h hcc1
  have hs1 : 1 ≤ s := hs
  rcases hcases with hcS | hcA | hcB
  · -- Case I: c ≤ SS < 2 s
    have hcle : c < 2 * s := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hcS) hSS2
    exact caseI (by omega) (by omega) hs1 hcle
  · -- Case II: c ∣ a^2+a+1
    have hcleA : c ≤ a^2+a+1 := Nat.le_of_dvd (by positivity) hcA
    by_cases hbS : b ∣ SS
    · have hb2s : b < 2 * s := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hbS) hSS2
      exact caseII ha5 hab hcleA hb2s
    · exfalso
      have hcopS : Nat.Coprime (b^2) SS :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hb).mpr hbS)
      have hbAc : b^2 ∣ (a^2+a+1) * (c+1) := by
        apply hcopS.dvd_of_dvd_mul_left
        have e : SS * ((a^2+a+1) * (c+1)) = SS * (a^2+a+1) * (c+1) := by ring
        rw [e]
        exact hb2n
      by_cases hbA : b ∣ a^2+a+1
      · have hbcA : b * c ∣ a^2+a+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hbc' hbA hcA
        exact caseII_contra1 hab hbc (Nat.le_of_dvd (by positivity) hbcA)
      · have hcopA : Nat.Coprime (b^2) (a^2+a+1) :=
          Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hb).mpr hbA)
        have hbc1 : b^2 ∣ c+1 := hcopA.dvd_of_dvd_mul_left hbAc
        exact caseII_contra2 hab hcleA (Nat.le_of_dvd (by omega) hbc1) (by omega)
  · -- Case III: c ∣ b^2+b+1
    have hcleB : c ≤ b^2+b+1 := Nat.le_of_dvd (by positivity) hcB
    have hnbc : ¬ b ∣ c+1 := fun h => ml (by omega) hbc hcB h
    have hcopc : Nat.Coprime (b^2) (c+1) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hb).mpr hnbc)
    have hbSA : b^2 ∣ SS * (a^2+a+1) := hcopc.dvd_of_dvd_mul_right hb2n
    have hnbA2 : ¬ b^2 ∣ a^2+a+1 := fun h => sqA_lt (by omega) hab (Nat.le_of_dvd (by positivity) h)
    by_cases hb2S : b^2 ∣ SS
    · have hb2s : b^2 < 2 * s := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hb2S) hSS2
      exact caseIIIa ha5 hab hcleB hb2s
    · by_cases hbS : b ∣ SS
      · -- b exactly divides SS, so b divides A
        obtain ⟨t, ht⟩ := hbS
        have hbt : ¬ b ∣ t := by
          rintro ⟨u, hu⟩
          apply hb2S
          exact ⟨u, by rw [ht, hu]; ring⟩
        have hbA : b ∣ a^2+a+1 := by
          have h1 : b * b ∣ b * (t * (a^2+a+1)) := by
            have e : b * (t * (a^2+a+1)) = SS * (a^2+a+1) := by rw [ht]; ring
            rw [e, ← pow_two]
            exact hbSA
          have h2 := Nat.dvd_of_mul_dvd_mul_left hb.pos h1
          rcases (Nat.Prime.dvd_mul hb).mp h2 with h | h
          · exact absurd h hbt
          · exact h
        have hbleA : b ≤ a^2+a+1 := Nat.le_of_dvd (by positivity) hbA
        have h3s : 2 * b < 3 * s := by
          apply dvd_sig_bound hb hs hs_odd
          rw [← hSS, ht]
          exact Dvd.intro t rfl
        exact caseIIIb ha5 hab hcleB hbleA h3s
      · exfalso
        have hcopS : Nat.Coprime (b^2) SS :=
          Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hb).mpr hbS)
        exact hnbA2 (hcopS.dvd_of_dvd_mul_left hbSA)

end TtsAux

open TtsAux in
theorem Conjectures.OddPerfect.RedBTopThreeSigmaAvoidingBranch : (by
  classical
  exact
    ∀ H s a b c : ℕ, 0<H → 0<s →
        ([H,s,a,b,c] : List ℕ).Pairwise Nat.Coprime →
        a.Prime → b.Prime → c.Prime → 5≤a → a<b → b<c →
        (∀ p ∈ s.primeFactors, p<a) →
        let n := H*s*a^2*b^2*c
        Odd n → n.Perfect → ¬ b ∣ H.divisors.sum id → ¬ c ∣ H.divisors.sum id →
        c^5 < 2^7*a^2*b^2*s^7) := by
  intro H s a b c hH hs hcop ha hb hc ha5 hab hbc _ n hodd hperf hbH hcH
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, List.not_mem_nil, false_imp_iff, imp_true_iff,
    and_true, IsEmpty.forall_iff, forall_const] at hcop
  obtain ⟨⟨hHs, hHa, hHb, hHc⟩, ⟨hsa, hsb, hsc⟩, ⟨hab', hac⟩, hbc'⟩ := hcop
  rw [sig_eq] at hbH hcH
  exact main H s a b c hH hs hHs hHa hHb hHc hsa hsb hsc hab' hac hbc' ha hb hc ha5 hab hbc
    hodd hperf hbH hcH
