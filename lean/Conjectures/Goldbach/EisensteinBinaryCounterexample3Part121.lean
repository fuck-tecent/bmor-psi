import Mathlib
private lemma e_norm_prime_of_re_le_two (z : QuadraticAlgebra ℤ (-1) 1)
    (hz : Prime z) (hre1 : 1 ≤ z.re) (hre2 : z.re ≤ 2) (him1 : 1 ≤ z.im) :
    (QuadraticAlgebra.norm z).natAbs.Prime := by
  have hnorm : ∀ a b : ℤ, QuadraticAlgebra.norm (⟨a, b⟩ : QuadraticAlgebra ℤ (-1) 1) = a ^ 2 + a * b + b ^ 2 := by
    intro a b; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ w : QuadraticAlgebra ℤ (-1) 1, 0 ≤ QuadraticAlgebra.norm w := by
    rintro ⟨a, b⟩; rw [hnorm]; nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have hconj : ∀ w : QuadraticAlgebra ℤ (-1) 1,
      w * (⟨w.re + w.im, -w.im⟩ : QuadraticAlgebra ℤ (-1) 1) = ⟨QuadraticAlgebra.norm w, 0⟩ := by
    rintro ⟨a, b⟩; ext <;> simp [QuadraticAlgebra.norm] <;> ring
  have hisUnit : ∀ w : QuadraticAlgebra ℤ (-1) 1, IsUnit w ↔ QuadraticAlgebra.norm w = 1 := by
    intro w; constructor
    · rintro ⟨⟨u, v, huv, _⟩, hwu⟩
      change u = w at hwu; subst hwu
      have h := congr_arg QuadraticAlgebra.norm huv
      rw [map_mul, map_one] at h
      have hu := hnn u; have hv := hnn v
      have hv1 : 1 ≤ QuadraticAlgebra.norm v := by
        by_contra hlt; have hv0 : QuadraticAlgebra.norm v = 0 := by omega
        rw [hv0, mul_zero] at h; omega
      nlinarith
    · intro h
      refine isUnit_iff_exists_inv.mpr ⟨⟨w.re + w.im, -w.im⟩, ?_⟩
      rcases w with ⟨a, b⟩; rw [hnorm] at h
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; linarith
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; ring
  have hzn : QuadraticAlgebra.norm z = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
    rcases z with ⟨a, b⟩; exact hnorm a b
  have hzn_ge3 : 3 ≤ QuadraticAlgebra.norm z := by nlinarith
  have hnu : (QuadraticAlgebra.norm z).natAbs ≠ 1 := by omega
  have hn0 : (QuadraticAlgebra.norm z).natAbs ≠ 0 := by omega
  have hdvd_nat : ∀ n : ℕ, n ≠ 0 → z ∣ (n : QuadraticAlgebra ℤ (-1) 1) →
      ∃ r : ℕ, r.Prime ∧ z ∣ (r : QuadraticAlgebra ℤ (-1) 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn_ne hzn'
      by_cases hn1 : n = 1
      · subst hn1; exfalso; exact hz.not_isUnit (isUnit_of_dvd_one (by simpa using hzn'))
      · set r := n.minFac
        have hr : r.Prime := Nat.minFac_prime hn1
        set m := n / r
        have hrm : n = r * m := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hrm; exact hn_ne hrm
        have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn_ne) hr.one_lt
        have hcast : (n : QuadraticAlgebra ℤ (-1) 1) = (r : QuadraticAlgebra ℤ (-1) 1) * (m : QuadraticAlgebra ℤ (-1) 1) := by
          rw [hrm, Nat.cast_mul]
        rw [hcast] at hzn'
        rcases hz.dvd_or_dvd hzn' with hzr | hzm
        · exact ⟨r, hr, hzr⟩
        · exact ih m hm_lt hm_ne hzm
  have hz_dvd_abs : z ∣ ((QuadraticAlgebra.norm z).natAbs : QuadraticAlgebra ℤ (-1) 1) := by
    refine ⟨⟨z.re + z.im, -z.im⟩, ?_⟩
    rw [hconj z]
    ext
    · change ((QuadraticAlgebra.norm z).natAbs : ℤ) = QuadraticAlgebra.norm z; omega
    · change (0 : ℤ) = 0; rfl
  obtain ⟨r, hr, ⟨w, hw⟩⟩ := hdvd_nat (QuadraticAlgebra.norm z).natAbs hn0 hz_dvd_abs
  have hcast : (r : QuadraticAlgebra ℤ (-1) 1) = ⟨(r : ℤ), 0⟩ := by ext <;> simp
  have hnr : QuadraticAlgebra.norm (r : QuadraticAlgebra ℤ (-1) 1) = (r : ℤ) ^ 2 := by
    rw [hcast, hnorm]; ring
  have hnat : r ^ 2 = (QuadraticAlgebra.norm z).natAbs * (QuadraticAlgebra.norm w).natAbs := by
    have hmul : (r : ℤ) ^ 2 = QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
      rw [← hnr, hw, map_mul]
    have := congr_arg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
    exact this
  have hdvd : (QuadraticAlgebra.norm z).natAbs ∣ r ^ 2 := ⟨(QuadraticAlgebra.norm w).natAbs, hnat⟩
  rw [Nat.dvd_prime_pow hr] at hdvd
  rcases hdvd with ⟨k, hk2, hkz⟩
  interval_cases k
  · simp at hkz; exact absurd hkz hnu
  · rw [hkz, pow_one]; exact hr
  · exfalso
    have hw1 : (QuadraticAlgebra.norm w).natAbs = 1 := by
      rw [hkz] at hnat; have := hr.pos; nlinarith
    have hwu : IsUnit w := (hisUnit w).mpr (by have := hnn w; omega)
    rcases hwu with ⟨uw, huw⟩
    have hz_eq : z = (r : QuadraticAlgebra ℤ (-1) 1) * ↑uw⁻¹ := by
      rw [hw, ← huw, mul_assoc, Units.mul_inv, mul_one]
    have hre_eq : z.re = (r : ℤ) * (↑uw⁻¹ : QuadraticAlgebra ℤ (-1) 1).re := by
      have := congr_arg QuadraticAlgebra.re hz_eq
      rw [hcast] at this
      simpa [QuadraticAlgebra.re_mul] using this
    have hrdvd : (r : ℤ) ∣ z.re := ⟨(↑uw⁻¹ : QuadraticAlgebra ℤ (-1) 1).re, hre_eq⟩
    have hrle : (r : ℤ) ≤ z.re := Int.le_of_dvd (by omega) hrdvd
    have hr2 : r = 2 := by have := hr.two_le; omega
    subst hr2
    have hzn4 : QuadraticAlgebra.norm z = 4 := by omega
    have hzre2 : z.re = 2 := by omega
    nlinarith


private def wits109 : List (Bool × ℕ) := [(true, 2), (true, 3), (true, 2), (false, 3), (true, 2), (true, 31), (false, 3), (true, 3), (false, 7), (false, 3), (false, 7), (true, 13), (false, 3), (true, 3), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (true, 3), (true, 2), (false, 3), (false, 7), (true, 7), (false, 3), (false, 19), (true, 2), (false, 3), (false, 13), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (false, 13), (false, 31), (false, 3), (true, 3), (false, 7), (false, 3), (true, 2), (false, 13), (false, 3), (false, 7), (false, 19), (false, 3), (false, 37), (false, 13), (false, 3), (true, 3), (false, 7), (false, 3), (false, 7), (true, 43), (false, 3), (false, 31), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (true, 3), (false, 37), (false, 3), (false, 7), (true, 7), (false, 3), (false, 13), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (true, 2), (true, 13), (false, 3), (true, 3), (false, 7), (false, 3), (false, 19), (false, 37), (false, 3), (false, 7), (false, 13), (false, 3), (true, 2), (true, 13), (false, 3), (false, 43), (false, 7), (false, 3), (false, 7), (false, 67), (false, 3), (false, 31), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (false, 67), (true, 2), (false, 3), (false, 7), (false, 61)]

private def wits121 : List (Bool × ℕ) := [(true, 2), (true, 3), (true, 2), (false, 3), (true, 2), (true, 43), (false, 3), (true, 3), (false, 7), (false, 3), (false, 7), (true, 7), (false, 3), (true, 3), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (true, 3), (true, 2), (false, 3), (false, 7), (true, 13), (false, 3), (false, 19), (true, 2), (false, 3), (false, 13), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (false, 13), (false, 31), (false, 3), (true, 3), (false, 7), (false, 3), (true, 2), (false, 13), (false, 3), (false, 7), (false, 19), (false, 3), (false, 37), (false, 13), (false, 3), (true, 3), (false, 7), (false, 3), (false, 7), (true, 7), (false, 3), (false, 31), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (true, 3), (false, 37), (false, 3), (false, 7), (true, 43), (false, 3), (false, 13), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (true, 2), (true, 7), (false, 3), (true, 3), (false, 7), (false, 3), (false, 19), (false, 37), (false, 3), (false, 7), (false, 13), (false, 3), (true, 2), (true, 13), (false, 3), (false, 43), (false, 7), (false, 3), (false, 7), (false, 67), (false, 3), (false, 31), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (false, 67), (true, 2), (false, 3), (false, 7), (false, 61), (false, 3), (true, 3), (true, 2), (false, 3), (false, 13), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (true, 2), (false, 13)]

private def checkList (B : ℕ) : ℕ → List (Bool × ℕ) → Bool
  | _, [] => true
  | b, (is2, d) :: rest =>
    let n1 := 1 + b + b * b
    let n2 := 4 + 2 * (B - b) + (B - b) * (B - b)
    let ok := if is2 then (2 ≤ d && d < n2 && n2 % d == 0) else (2 ≤ d && d < n1 && n1 % d == 0)
    ok && checkList B (b + 1) rest

private lemma wits109_len : wits109.length = 108 := by decide
private lemma wits109_ok : checkList 109 1 wits109 = true := by decide
private lemma wits121_len : wits121.length = 120 := by decide
private lemma wits121_ok : checkList 121 1 wits121 = true := by decide

private lemma checkList_spec (B : ℕ) : ∀ (start : ℕ) (L : List (Bool × ℕ)),
    checkList B start L = true →
    ∀ b, start ≤ b → b < start + L.length →
      ¬ ((1 + b + b * b).Prime ∧ (4 + 2 * (B - b) + (B - b) * (B - b)).Prime) := by
  intro start L
  induction L generalizing start with
  | nil => intro _ b h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨is2, d⟩
    intro hok b hb1 hb2 ⟨hp1, hp2⟩
    simp only [checkList, Bool.and_eq_true] at hok
    by_cases hbeq : b = start
    · subst hbeq
      cases is2
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        rcases hok.1 with ⟨⟨hd2, hdlt⟩, hdmod⟩
        have hdvd : d ∣ 1 + b + b * b := Nat.dvd_of_mod_eq_zero hdmod
        rcases hp1.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
      · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        rcases hok.1 with ⟨⟨hd2, hdlt⟩, hdmod⟩
        have hdvd : d ∣ 4 + 2 * (B - b) + (B - b) * (B - b) := Nat.dvd_of_mod_eq_zero hdmod
        rcases hp2.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
    · exact ih (start + 1) hok.2 b (by omega) (by simp at hb2; omega) ⟨hp1, hp2⟩

private lemma ce_of_wits (B : ℕ) (L : List (Bool × ℕ)) (hlen : L.length = B - 1) (hok : checkList B 1 L = true) :
    ¬ ∃ p q : QuadraticAlgebra ℤ (-1) 1, Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ p + q = ⟨3, (B : ℤ)⟩ := by
  rintro ⟨p, q, hp, hq, hpr, hpi, hqr, hqi, hsum⟩
  have hre : p.re + q.re = 3 := congr_arg QuadraticAlgebra.re hsum
  have him : p.im + q.im = (B : ℤ) := congr_arg QuadraticAlgebra.im hsum
  have hpn : (QuadraticAlgebra.norm p).natAbs.Prime :=
    e_norm_prime_of_re_le_two p hp (by omega) (by omega) (by omega)
  have hqn : (QuadraticAlgebra.norm q).natAbs.Prime :=
    e_norm_prime_of_re_le_two q hq (by omega) (by omega) (by omega)
  have hnorm_eq : ∀ z : QuadraticAlgebra ℤ (-1) 1, 0 < z.re → 0 < z.im →
      (QuadraticAlgebra.norm z).natAbs = z.re.toNat ^ 2 + z.re.toNat * z.im.toNat + z.im.toNat ^ 2 := by
    intro z h1 h2
    have hz : QuadraticAlgebra.norm z = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
      rcases z with ⟨a, b⟩; simp [QuadraticAlgebra.norm]; ring
    have ha : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by omega)
    have hb : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg (by omega)
    rw [hz, ← ha, ← hb]
    exact_mod_cast Int.natAbs_natCast (z.re.toNat ^ 2 + z.re.toNat * z.im.toNat + z.im.toNat ^ 2)
  rw [hnorm_eq p hpr hpi] at hpn
  rw [hnorm_eq q hqr hqi] at hqn
  have hall := checkList_spec B 1 L hok
  have hcases : (p.re.toNat = 1 ∧ q.re.toNat = 2) ∨ (p.re.toNat = 2 ∧ q.re.toNat = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · set b := p.im.toNat
    have hqb : q.im.toNat = B - b := by omega
    rw [h1] at hpn; rw [h2, hqb] at hqn
    have hp1 : (1 + b + b * b).Prime := by convert hpn using 1; ring
    have hp2 : (4 + 2 * (B - b) + (B - b) * (B - b)).Prime := by convert hqn using 1; ring
    exact hall b (by omega) (by omega) ⟨hp1, hp2⟩
  · set b := q.im.toNat
    have hpb : p.im.toNat = B - b := by omega
    rw [h1, hpb] at hpn; rw [h2] at hqn
    have hp1 : (1 + b + b * b).Prime := by convert hqn using 1; ring
    have hp2 : (4 + 2 * (B - b) + (B - b) * (B - b)).Prime := by convert hpn using 1; ring
    exact hall b (by omega) (by omega) ⟨hp1, hp2⟩


theorem Conjectures.Goldbach.EisensteinBinaryCounterexample3Part121 : (by
    classical
    exact ¬ ∃ p q : QuadraticAlgebra ℤ (-1) 1, Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ p + q = ⟨3, 121⟩) := by
  exact ce_of_wits 121 wits121 wits121_len wits121_ok

