import Mathlib

open Finset
open scoped BigOperators

namespace KcRealCond

private lemma real_char_unit_sq_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) (u : (ZMod q)ˣ) : (χ (u : ZMod q)) ^ 2 = 1 := by
  have hpow : (χ (u : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hcard_pos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hnorm : ‖χ (u : ZMod q)‖ = 1 := by
    have h1 : ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = (1 : ℝ) ^ (Fintype.card (ZMod q)ˣ) := by
      simpa using hnorm_pow
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hcard_pos.ne').mp h1
  have hre : (χ (u : ZMod q)) = ((χ (u : ZMod q)).re : ℂ) :=
    Complex.ext rfl (by simp [hreal (u : ZMod q)])
  have habs : |(χ (u : ZMod q)).re| = 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hre]
    exact hnorm
  have hsq_re : ((χ (u : ZMod q)).re) ^ 2 = 1 := by
    rw [← sq_abs, habs, one_pow]
  rw [hre, ← Complex.ofReal_pow, hsq_re, Complex.ofReal_one]

private lemma real_char_sq_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) (a : ZMod q) (ha : IsUnit a) : (χ a) ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := ha
  exact real_char_unit_sq_eq_one χ hreal u

private lemma real_char_odd_pow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hreal : ∀ a : ZMod q, (χ a).im = 0) {u : (ZMod q)ˣ} {p : ℕ} (hp : Odd p) :
    (χ (u : ZMod q)) ^ p = χ (u : ZMod q) := by
  obtain ⟨k, rfl⟩ := hp
  rw [pow_add, pow_mul, real_char_unit_sq_eq_one χ hreal u, one_pow, one_mul, pow_one]

private lemma not_factorsThrough_lt {q d : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hdlt : d < q) (hfac : χ.FactorsThrough d) : False := by
  have hle : χ.conductor ≤ d := Nat.sInf_le hfac
  have hcond : χ.conductor = q := hprim
  omega

private lemma not_odd_prime_sq_dvd {q p : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hreal : ∀ a : ZMod q, (χ a).im = 0)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hsq : p ^ 2 ∣ q) : False := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hpdvd : p ∣ q := dvd_trans (dvd_pow_self p (by norm_num)) hsq
  let d := q / p
  have hpd : p * d = q := Nat.mul_div_cancel' hpdvd
  have hd_dvd : d ∣ q := ⟨p, by rw [mul_comm, hpd]⟩
  have hp_dvd_d : p ∣ d := by
    obtain ⟨m, hm⟩ := hsq
    refine ⟨m, ?_⟩
    have : p * (p * m) = p * d := by rw [← mul_assoc, ← sq, ← hm, hpd]
    exact mul_left_cancel₀ hp.ne_zero this.symm
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpd; exact hq0 hpd.symm
  have hdlt : d < q := by
    have h2 : 2 ≤ p := hp.two_le
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    nlinarith
  have hfac : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd_dvd).2
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have h1d : (((u : ZMod q).val : ℕ) : ZMod d) = 1 := by
      rw [← ZMod.cast_natCast hd_dvd, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hd_dvd, hu]
      rfl
    have hdiv_d : (d : ℤ) ∣ (((u : ZMod q).val : ℤ) - 1) := by
      have hz : ((((u : ZMod q).val : ℤ) - 1 : ℤ) : ZMod d) = 0 := by
        push_cast; rw [h1d, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
    obtain ⟨k, hk⟩ := hdiv_d
    have hu_eq : ((u : ZMod q).val : ℤ) = 1 + (d : ℤ) * k := by linarith
    have hpow_z : ((u : ZMod q).val : ℤ) ^ p = 1 +
        ∑ j ∈ Finset.Icc 1 p, (Nat.choose p j : ℤ) * ((d : ℤ) * k) ^ j := by
      rw [hu_eq, add_comm, add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [one_pow, mul_one, mul_comm]
    have hq_dvd_pow : (q : ℤ) ∣ (((u : ZMod q).val : ℤ) ^ p - 1) := by
      rw [hpow_z, show 1 + (∑ j ∈ Finset.Icc 1 p, (Nat.choose p j : ℤ) * ((d : ℤ) * k) ^ j) - 1 =
          ∑ j ∈ Finset.Icc 1 p, (Nat.choose p j : ℤ) * ((d : ℤ) * k) ^ j by ring]
      apply Finset.dvd_sum
      intro j hj
      simp only [Finset.mem_Icc] at hj
      by_cases hj1 : j = 1
      · subst hj1
        simp only [Nat.choose_one_right, pow_one]
        refine ⟨k, ?_⟩
        have hpdz : (q : ℤ) = (p : ℤ) * (d : ℤ) := by exact_mod_cast hpd.symm
        rw [hpdz]; ring
      · have hj2 : 2 ≤ j := by omega
        have hdd : (q : ℤ) ∣ (d : ℤ) ^ 2 := by
          obtain ⟨m, hm⟩ := hp_dvd_d
          refine ⟨(m : ℤ), ?_⟩
          have h1 : (q : ℤ) * (m : ℤ) = (d : ℤ) ^ 2 := by
            have hqeq : q * m = d * d := by
              calc q * m = (p * d) * m := by rw [hpd]
                _ = (p * m) * d := by ring
                _ = d * d := by rw [← hm]
            rw [sq]
            exact_mod_cast hqeq
          linarith
        have hdj : (d : ℤ) ^ 2 ∣ ((d : ℤ) * k) ^ j := by
          rw [mul_pow]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (d : ℤ) hj2) _
        exact dvd_mul_of_dvd_right (dvd_trans hdd hdj) _
    have hup : (u : ZMod q) ^ p = 1 := by
      have hz : ((((u : ZMod q).val : ℤ) ^ p - 1 : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_pow
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      exact sub_eq_zero.mp hz
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    calc χ (u : ZMod q) = (χ (u : ZMod q)) ^ p := (real_char_odd_pow χ hreal hp_odd).symm
      _ = χ ((u : ZMod q) ^ p) := (map_pow χ _ p).symm
      _ = χ 1 := by rw [hup]
      _ = 1 := map_one χ
  exact not_factorsThrough_lt hprim hdlt hfac

private lemma not_sixteen_dvd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hreal : ∀ a : ZMod q, (χ a).im = 0) (h16 : 16 ∣ q) : False := by
  have hq0 : q ≠ 0 := NeZero.ne q
  obtain ⟨m, hm⟩ := h16
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; exact hq0 hm
  let d := 8 * m
  have hd_dvd : d ∣ q := ⟨2, by dsimp [d]; omega⟩
  have hd0 : d ≠ 0 := by dsimp [d]; omega
  have hdlt : d < q := by dsimp [d]; omega
  have hfac : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd_dvd).2
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have h1d : (((u : ZMod q).val : ℕ) : ZMod d) = 1 := by
      rw [← ZMod.cast_natCast hd_dvd, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hd_dvd, hu]
      rfl
    have hdiv_d : (d : ℤ) ∣ (((u : ZMod q).val : ℤ) - 1) := by
      have hz : ((((u : ZMod q).val : ℤ) - 1 : ℤ) : ZMod d) = 0 := by
        push_cast; rw [h1d, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
    obtain ⟨k, hk⟩ := hdiv_d
    have hu_eq : ((u : ZMod q).val : ℤ) = 1 + (d : ℤ) * k := by linarith
    let w : ZMod q := ((1 + (4 * m : ℤ) * k : ℤ) : ZMod q)
    have hw2 : w ^ 2 = (u : ZMod q) := by
      have hdiff : (q : ℤ) ∣ ((1 + (4 * m : ℤ) * k) ^ 2 - ((u : ZMod q).val : ℤ)) := by
        rw [hu_eq]
        refine ⟨(m : ℤ) * k ^ 2, ?_⟩
        have hqz : (q : ℤ) = 16 * (m : ℤ) := by exact_mod_cast hm
        have hdz : (d : ℤ) = 8 * (m : ℤ) := by dsimp [d]
        rw [hqz, hdz]; ring
      have hz : (((1 + (4 * m : ℤ) * k) ^ 2 - ((u : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdiff
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      have : w ^ 2 - (u : ZMod q) = 0 := by
        dsimp [w]; push_cast; exact hz
      exact sub_eq_zero.mp this
    have hw_unit : IsUnit w := (isUnit_pow_iff two_ne_zero).mp (hw2.symm ▸ u.isUnit)
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one, ← hw2, map_pow]
    exact real_char_sq_eq_one χ hreal w hw_unit
  exact not_factorsThrough_lt hprim hdlt hfac

private lemma not_two_exact_dvd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (h2 : 2 ∣ q) (h4 : ¬ 4 ∣ q) : False := by
  have hq0 : q ≠ 0 := NeZero.ne q
  let d := q / 2
  have h2d : 2 * d = q := Nat.mul_div_cancel' h2
  have hd_dvd : d ∣ q := ⟨2, by rw [mul_comm, h2d]⟩
  have hd_odd : ¬ 2 ∣ d := by
    intro h2d'
    obtain ⟨m, hm⟩ := h2d'
    apply h4
    exact ⟨m, by omega⟩
  have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero] at h2d; exact hq0 h2d.symm
  have hdlt : d < q := by omega
  have hfac : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd_dvd).2
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have h1d : (((u : ZMod q).val : ℕ) : ZMod d) = 1 := by
      rw [← ZMod.cast_natCast hd_dvd, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hd_dvd, hu]
      rfl
    have hdiv_d : (d : ℤ) ∣ (((u : ZMod q).val : ℤ) - 1) := by
      have hz : ((((u : ZMod q).val : ℤ) - 1 : ℤ) : ZMod d) = 0 := by
        push_cast; rw [h1d, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
    obtain ⟨k, hk⟩ := hdiv_d
    have hu_eq : ((u : ZMod q).val : ℤ) = 1 + (d : ℤ) * k := by linarith
    have hk_even : (2 : ℤ) ∣ k := by
      by_contra hne
      have hu_cop : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      have h2u : 2 ∣ (u : ZMod q).val := by
        have h2z : (2 : ℤ) ∣ ((u : ZMod q).val : ℤ) := by
          rw [hu_eq]
          have hd_odd_nat : ∃ r : ℕ, d = 2 * r + 1 := by
            rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
            · exact absurd ⟨r, by omega⟩ hd_odd
            · exact ⟨r, hr⟩
          obtain ⟨r, hr⟩ := hd_odd_nat
          have hk_odd : ∃ s : ℤ, k = 2 * s + 1 := by
            rcases Int.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
            · exact absurd ⟨s, by linarith⟩ hne
            · exact ⟨s, hs⟩
          obtain ⟨s, hs⟩ := hk_odd
          refine ⟨(r : ℤ) + s + 2 * (r : ℤ) * s + 1, ?_⟩
          rw [hr, hs]; push_cast; ring
        exact Int.ofNat_dvd.mp h2z
      have h2g : 2 ∣ Nat.gcd (u : ZMod q).val q := Nat.dvd_gcd h2u h2
      rw [hu_cop.gcd_eq_one] at h2g
      omega
    obtain ⟨m, rfl⟩ := hk_even
    have hu1 : (u : ZMod q) = 1 := by
      have hq_dvd : (q : ℤ) ∣ (((u : ZMod q).val : ℤ) - 1) := by
        rw [hu_eq]
        refine ⟨m, ?_⟩
        have h2dz : (q : ℤ) = 2 * (d : ℤ) := by exact_mod_cast h2d.symm
        rw [h2dz]; ring
      have hz : ((((u : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      exact sub_eq_zero.mp hz
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one, hu1, map_one]
  exact not_factorsThrough_lt hprim hdlt hfac

end KcRealCond

open KcRealCond in
theorem Conjectures.Goldbach.KcRadicalRealPrimitiveConductor : (by
  classical
  exact
    ∀ q : ℕ, ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ a : ZMod q, (χ a).im = 0) →
      ∃ D : ℕ, Odd D ∧ Squarefree D ∧ (q = D ∨ q = 4 * D ∨ q = 8 * D)) := by
  classical
  intro q _ χ hprim hreal
  have hq0 : q ≠ 0 := NeZero.ne q
  let e := q.factorization 2
  let D := q / 2 ^ e
  have hpow_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
  have hq_eq : 2 ^ e * D = q := Nat.mul_div_cancel' hpow_dvd
  have hD_odd : Odd D := by
    rw [Nat.odd_iff]
    have hnot2 : ¬ 2 ∣ D := by
      intro h2D
      have hpow1 : 2 ^ (e + 1) ∣ q := by
        obtain ⟨m, hm⟩ := h2D
        refine ⟨m, ?_⟩
        rw [pow_succ, ← hq_eq, hm]; ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp hpow1
      omega
    omega
  have hD_sqf : Squarefree D := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpsq
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      have h2D : 2 ∣ D := dvd_trans (dvd_mul_left 2 2) hpsq
      obtain ⟨k, hk⟩ := hD_odd
      obtain ⟨m, hm⟩ := h2D
      omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    have hpsq_q : p ^ 2 ∣ q := by
      rw [sq]
      exact dvd_trans hpsq ⟨2 ^ e, by rw [mul_comm, hq_eq]⟩
    exact not_odd_prime_sq_dvd χ hprim hreal hp hp_odd hpsq_q
  have he_le3 : e ≤ 3 := by
    by_contra hgt
    have h4le : 4 ≤ e := by omega
    have h16 : 16 ∣ q := dvd_trans (pow_dvd_pow 2 h4le) hpow_dvd
    exact not_sixteen_dvd χ hprim hreal h16
  have he_ne1 : e ≠ 1 := by
    intro he1
    have h2 : 2 ∣ q := by
      have : 2 ^ 1 ∣ q := he1 ▸ hpow_dvd
      simpa using this
    have h4 : ¬ 4 ∣ q := by
      intro h4
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp
        (show 2 ^ 2 ∣ q by simpa using h4)
      omega
    exact not_two_exact_dvd χ hprim h2 h4
  refine ⟨D, hD_odd, hD_sqf, ?_⟩
  rcases (show e = 0 ∨ e = 2 ∨ e = 3 by omega) with he0 | he2 | he3
  · left
    rw [← hq_eq, he0, pow_zero, one_mul]
  · right; left
    rw [← hq_eq, he2]; norm_num
  · right; right
    rw [← hq_eq, he3]; norm_num
