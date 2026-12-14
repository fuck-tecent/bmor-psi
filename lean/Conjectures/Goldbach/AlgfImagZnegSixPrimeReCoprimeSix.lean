import Mathlib

namespace AlgfZnegSixAux

private lemma norm_eq (z : Zsqrtd (-6)) : z.norm = z.re ^ 2 + 6 * z.im ^ 2 := by
  simp [Zsqrtd.norm_def]
  ring

private lemma norm_nonneg (z : Zsqrtd (-6)) : 0 ≤ z.norm := by
  rw [norm_eq]
  positivity

private lemma norm_ne_zero_of_ne_zero {z : Zsqrtd (-6)} (hz : z ≠ 0) : z.norm ≠ 0 := by
  intro h
  rw [norm_eq] at h
  have h1 : z.re = 0 := by nlinarith
  have h2 : z.im = 0 := by nlinarith
  apply hz
  ext <;> simp [h1, h2]

private lemma isUnit_of_norm_eq_one {z : Zsqrtd (-6)} (h : z.norm = 1) : IsUnit z := by
  rw [norm_eq] at h
  have hy : z.im = 0 := by nlinarith
  have hx : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp (by nlinarith)
  rcases hx with hx1 | hx1
  · have : z = 1 := by ext <;> simp [hx1, hy]
    rw [this]; exact isUnit_one
  · have : z = -1 := by ext <;> simp [hx1, hy]
    rw [this]; exact isUnit_one.neg

private lemma not_prime_two : ¬ Prime (2 : Zsqrtd (-6)) := by
  intro hp
  have hd : (2 : Zsqrtd (-6)) ∣ (⟨0, 1⟩ : Zsqrtd (-6)) * ⟨0, 1⟩ := by
    refine ⟨(-3 : Zsqrtd (-6)), ?_⟩
    ext <;> norm_num
  rcases hp.dvd_or_dvd hd with h | h
  · rcases h with ⟨q, hq⟩
    have him := congrArg Zsqrtd.im hq
    simp at him
    omega
  · rcases h with ⟨q, hq⟩
    have him := congrArg Zsqrtd.im hq
    simp at him
    omega

private lemma not_prime_three : ¬ Prime (3 : Zsqrtd (-6)) := by
  intro hp
  have hd : (3 : Zsqrtd (-6)) ∣ (⟨0, 1⟩ : Zsqrtd (-6)) * ⟨0, 1⟩ := by
    refine ⟨(-2 : Zsqrtd (-6)), ?_⟩
    ext <;> norm_num
  rcases hp.dvd_or_dvd hd with h | h
  · rcases h with ⟨q, hq⟩
    have him := congrArg Zsqrtd.im hq
    simp at him
    omega
  · rcases h with ⟨q, hq⟩
    have him := congrArg Zsqrtd.im hq
    simp at him
    omega

private lemma prime_re_not_dvd_two {p : Zsqrtd (-6)} (hp : Prime p) : ¬ (2 ∣ p.re) := by
  rintro ⟨k, hk⟩
  let a : Zsqrtd (-6) := ⟨-3 * p.im, k⟩
  have hmul : (2 : Zsqrtd (-6)) * a = p * ⟨0, 1⟩ := by
    ext <;> simp [a, hk] <;> ring
  have hd : p ∣ (2 : Zsqrtd (-6)) * a := ⟨⟨0, 1⟩, hmul⟩
  rcases hp.dvd_or_dvd hd with h2 | ha
  · rcases h2 with ⟨q, hq⟩
    have hnorm : p.norm * q.norm = 4 := by
      have := congrArg Zsqrtd.norm hq
      simp only [Zsqrtd.norm_mul] at this
      have h2n : (2 : Zsqrtd (-6)).norm = 4 := by rw [norm_eq]; norm_num
      linarith
    have hpn_pos : 0 < p.norm := lt_of_le_of_ne (norm_nonneg p) (Ne.symm (norm_ne_zero_of_ne_zero hp.ne_zero))
    have hqn_nn : 0 ≤ q.norm := norm_nonneg q
    have hpn_ne1 : p.norm ≠ 1 := fun h1 => hp.not_isUnit (isUnit_of_norm_eq_one h1)
    have hpn_ne2 : p.norm ≠ 2 := by
      intro h2'
      rw [norm_eq] at h2'
      have hy : p.im = 0 := by nlinarith
      have : p.re ^ 2 = 2 := by nlinarith
      have : p.re ≤ 1 ∧ -1 ≤ p.re ∨ 2 ≤ p.re ∨ p.re ≤ -2 := by omega
      rcases this with ⟨h1, h2''⟩ | h3 | h4 <;> nlinarith
    have hqn_pos : 0 < q.norm := by nlinarith
    have hqn1 : q.norm = 1 := by
      have hle : p.norm ≤ 4 := by nlinarith
      have hp4 : p.norm = 4 := by
        have h3 : p.norm ≠ 3 := by intro h; rw [h] at hnorm; omega
        omega
      nlinarith
    have hqu : IsUnit q := isUnit_of_norm_eq_one hqn1
    have h2p : Prime (2 : Zsqrtd (-6)) :=
      (Associated.prime_iff ⟨hqu.unit, by rw [hq]; simp⟩).mp hp
    exact not_prime_two h2p
  · rcases ha with ⟨q, hq⟩
    have hnorm := congrArg Zsqrtd.norm hmul
    rw [hq] at hnorm
    simp only [Zsqrtd.norm_mul] at hnorm
    have h2n : (2 : Zsqrtd (-6)).norm = 4 := by rw [norm_eq]; norm_num
    have hs6 : (⟨0, 1⟩ : Zsqrtd (-6)).norm = 6 := by rw [norm_eq]; norm_num
    rw [h2n, hs6] at hnorm
    have hpn_ne0 : p.norm ≠ 0 := norm_ne_zero_of_ne_zero hp.ne_zero
    have h4q : 4 * q.norm = 6 := by
      have : p.norm * (4 * q.norm - 6) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpn_ne0
      · omega
    omega

private lemma prime_re_not_dvd_three {p : Zsqrtd (-6)} (hp : Prime p) : ¬ (3 ∣ p.re) := by
  rintro ⟨k, hk⟩
  let b : Zsqrtd (-6) := ⟨-2 * p.im, k⟩
  have hmul : (3 : Zsqrtd (-6)) * b = p * ⟨0, 1⟩ := by
    ext <;> simp [b, hk] <;> ring
  have hd : p ∣ (3 : Zsqrtd (-6)) * b := ⟨⟨0, 1⟩, hmul⟩
  rcases hp.dvd_or_dvd hd with h3 | hb
  · rcases h3 with ⟨q, hq⟩
    have hnorm : p.norm * q.norm = 9 := by
      have := congrArg Zsqrtd.norm hq
      simp only [Zsqrtd.norm_mul] at this
      have h3n : (3 : Zsqrtd (-6)).norm = 9 := by rw [norm_eq]; norm_num
      linarith
    have hpn_pos : 0 < p.norm := lt_of_le_of_ne (norm_nonneg p) (Ne.symm (norm_ne_zero_of_ne_zero hp.ne_zero))
    have hqn_nn : 0 ≤ q.norm := norm_nonneg q
    have hpn_ne1 : p.norm ≠ 1 := fun h1 => hp.not_isUnit (isUnit_of_norm_eq_one h1)
    have hpn_ne3 : p.norm ≠ 3 := by
      intro h3'
      rw [norm_eq] at h3'
      have hy : p.im = 0 := by nlinarith
      have : p.re ^ 2 = 3 := by nlinarith
      have : p.re ≤ 1 ∧ -1 ≤ p.re ∨ 2 ≤ p.re ∨ p.re ≤ -2 := by omega
      rcases this with ⟨h1, h2''⟩ | h3'' | h4 <;> nlinarith
    have hqn_pos : 0 < q.norm := by nlinarith
    have hqn1 : q.norm = 1 := by
      have hle : p.norm ≤ 9 := by nlinarith
      have hp9 : p.norm = 9 := by
        have h2 : p.norm ≠ 2 := by intro h; rw [h] at hnorm; omega
        have h4 : p.norm ≠ 4 := by intro h; rw [h] at hnorm; omega
        have h5 : p.norm ≠ 5 := by intro h; rw [h] at hnorm; omega
        have h6 : p.norm ≠ 6 := by intro h; rw [h] at hnorm; omega
        have h7 : p.norm ≠ 7 := by intro h; rw [h] at hnorm; omega
        have h8 : p.norm ≠ 8 := by intro h; rw [h] at hnorm; omega
        omega
      nlinarith
    have hqu : IsUnit q := isUnit_of_norm_eq_one hqn1
    have h3p : Prime (3 : Zsqrtd (-6)) :=
      (Associated.prime_iff ⟨hqu.unit, by rw [hq]; simp⟩).mp hp
    exact not_prime_three h3p
  · rcases hb with ⟨q, hq⟩
    have hnorm := congrArg Zsqrtd.norm hmul
    rw [hq] at hnorm
    simp only [Zsqrtd.norm_mul] at hnorm
    have h3n : (3 : Zsqrtd (-6)).norm = 9 := by rw [norm_eq]; norm_num
    have hs6 : (⟨0, 1⟩ : Zsqrtd (-6)).norm = 6 := by rw [norm_eq]; norm_num
    rw [h3n, hs6] at hnorm
    have hpn_ne0 : p.norm ≠ 0 := norm_ne_zero_of_ne_zero hp.ne_zero
    have h9q : 9 * q.norm = 6 := by
      have : p.norm * (9 * q.norm - 6) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpn_ne0
      · omega
    omega

end AlgfZnegSixAux

theorem Conjectures.Goldbach.AlgfImagZnegSixPrimeReCoprimeSix : (by
  classical
  exact (∀ p : Zsqrtd (-6), Prime p → Nat.Coprime p.re.natAbs 6) ∧
    (∀ z : Zsqrtd (-6), Odd z.re → ¬ ∃ p q : Zsqrtd (-6), Prime p ∧ Prime q ∧ p + q = z)) := by
  have hcop : ∀ p : Zsqrtd (-6), Prime p → Nat.Coprime p.re.natAbs 6 := by
    intro p hp
    have h2 : ¬ (2 ∣ p.re.natAbs) := by
      intro h
      exact AlgfZnegSixAux.prime_re_not_dvd_two hp (Int.natCast_dvd.mpr h)
    have h3 : ¬ (3 ∣ p.re.natAbs) := by
      intro h
      exact AlgfZnegSixAux.prime_re_not_dvd_three hp (Int.natCast_dvd.mpr h)
    have h2c : Nat.Coprime p.re.natAbs 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
    have h3c : Nat.Coprime p.re.natAbs 3 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
    exact h2c.mul_right h3c
  refine ⟨hcop, ?_⟩
  rintro z ⟨k, hzk⟩ ⟨p, q, hp, hq, hpq⟩
  have hre : p.re + q.re = z.re := by simpa using congrArg Zsqrtd.re hpq
  have hp2 : ¬ (2 ∣ p.re) := AlgfZnegSixAux.prime_re_not_dvd_two hp
  have hq2 : ¬ (2 ∣ q.re) := AlgfZnegSixAux.prime_re_not_dvd_two hq
  omega
