import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma zsqrtd_norm_nonneg {d : ℤ} (hd : d ≤ 0) (z : Zsqrtd d) :
    0 ≤ Zsqrtd.norm z := by
  rw [Zsqrtd.norm_def]
  have h_assoc : d * z.im * z.im = d * (z.im * z.im) := mul_assoc d z.im z.im
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

private lemma zsqrtd_eq_zero_of_norm_eq_zero {d : ℤ} (hd : d < 0) {z : Zsqrtd d}
    (hz : Zsqrtd.norm z = 0) : z = 0 := by
  rw [Zsqrtd.norm_def] at hz
  have h_assoc : d * z.im * z.im = d * (z.im * z.im) := mul_assoc d z.im z.im
  have h1 : 0 ≤ z.re * z.re := mul_self_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
  have hre0 : z.re * z.re = 0 := by nlinarith
  have him0 : z.im * z.im = 0 := by nlinarith
  exact Zsqrtd.ext (mul_self_eq_zero.mp hre0) (mul_self_eq_zero.mp him0)

private lemma zsqrtd_mul_left_cancel {d : ℤ} (hd : d < 0) {a b c : Zsqrtd d}
    (ha : a ≠ 0) (habc : a * b = a * c) : b = c := by
  have hzero : a * (b - c) = 0 := by
    rw [mul_sub, habc, sub_self]
  have hnorm : Zsqrtd.norm a * Zsqrtd.norm (b - c) = 0 := by
    rw [← Zsqrtd.norm_mul, hzero]
    simp [Zsqrtd.norm_def]
  have ha_norm : Zsqrtd.norm a ≠ 0 := fun h => ha (zsqrtd_eq_zero_of_norm_eq_zero hd h)
  have hbc_norm : Zsqrtd.norm (b - c) = 0 := (mul_eq_zero.mp hnorm).resolve_left ha_norm
  exact sub_eq_zero.mp (zsqrtd_eq_zero_of_norm_eq_zero hd hbc_norm)

private lemma zsqrtd_isUnit_of_norm_eq_one {d : ℤ} {z : Zsqrtd d}
    (hz : Zsqrtd.norm z = 1) : IsUnit z := by
  rw [Zsqrtd.norm_def] at hz
  refine ⟨⟨z, ⟨z.re, -z.im⟩, ?_, ?_⟩, rfl⟩
  · apply Zsqrtd.ext <;> simp <;> linarith
  · apply Zsqrtd.ext <;> simp <;> linarith

private lemma zsqrtd_norm_eq_one_of_isUnit {d : ℤ} (hd : d ≤ 0) {z : Zsqrtd d}
    (hz : IsUnit z) : Zsqrtd.norm z = 1 := by
  rcases hz with ⟨u, rfl⟩
  have hmul : Zsqrtd.norm (u : Zsqrtd d) * Zsqrtd.norm (↑u⁻¹ : Zsqrtd d) = 1 := by
    rw [← Zsqrtd.norm_mul, Units.mul_inv]
    simp [Zsqrtd.norm_def]
  have h1 : 0 ≤ Zsqrtd.norm (u : Zsqrtd d) := zsqrtd_norm_nonneg hd _
  have h2 : 0 ≤ Zsqrtd.norm (↑u⁻¹ : Zsqrtd d) := zsqrtd_norm_nonneg hd _
  have h2_pos : 1 ≤ Zsqrtd.norm (↑u⁻¹ : Zsqrtd d) := by
    by_contra h
    have h0 : Zsqrtd.norm (↑u⁻¹ : Zsqrtd d) = 0 := by omega
    rw [h0] at hmul
    norm_num at hmul
  nlinarith

private lemma dyadic_excision {d : ℤ} (hd : d ≤ -8) (hd2 : ∃ m : ℤ, d = 2 * m) :
    Irreducible (⟨2, 0⟩ : Zsqrtd d) ∧
    ¬ Prime (⟨2, 0⟩ : Zsqrtd d) ∧
    ∀ π : Zsqrtd d, Prime π → Odd π.re := by
  have hd0 : d ≤ 0 := by linarith
  have hd_neg : d < 0 := by linarith
  have hnorm2 : Zsqrtd.norm (⟨2, 0⟩ : Zsqrtd d) = 4 := by
    simp [Zsqrtd.norm_def]
  have hnot_unit2 : ¬ IsUnit (⟨2, 0⟩ : Zsqrtd d) := by
    intro hu
    have h1 := zsqrtd_norm_eq_one_of_isUnit hd0 hu
    linarith
  have hirr2 : Irreducible (⟨2, 0⟩ : Zsqrtd d) := by
    refine ⟨hnot_unit2, ?_⟩
    intro a b hab
    have hmul : Zsqrtd.norm a * Zsqrtd.norm b = 4 := by
      rw [← Zsqrtd.norm_mul, ← hab, hnorm2]
    have ha0 : 0 ≤ Zsqrtd.norm a := zsqrtd_norm_nonneg hd0 a
    have hb0 : 0 ≤ Zsqrtd.norm b := zsqrtd_norm_nonneg hd0 b
    have hcases : Zsqrtd.norm a = 1 ∨ Zsqrtd.norm a = 2 ∨ Zsqrtd.norm b = 1 := by
      have ha_ne0 : Zsqrtd.norm a ≠ 0 := by intro h; rw [h] at hmul; norm_num at hmul
      have hb_ne0 : Zsqrtd.norm b ≠ 0 := by intro h; rw [h] at hmul; norm_num at hmul
      have hb_ge1 : 1 ≤ Zsqrtd.norm b := by omega
      have ha_le : Zsqrtd.norm a ≤ 4 := by nlinarith
      have : Zsqrtd.norm a = 1 ∨ Zsqrtd.norm a = 2 ∨ Zsqrtd.norm a = 3 ∨ Zsqrtd.norm a = 4 := by
        omega
      rcases this with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [h] at hmul; omega
      · rw [h] at hmul; exact Or.inr (Or.inr (by omega))
    rcases hcases with ha1 | ha2 | hb1
    · exact Or.inl (zsqrtd_isUnit_of_norm_eq_one ha1)
    · exfalso
      rw [Zsqrtd.norm_def] at ha2
      have him0 : a.im = 0 := by
        by_contra him
        have h_assoc : d * a.im * a.im = d * (a.im * a.im) := mul_assoc d a.im a.im
        have him_cases : a.im ≤ -1 ∨ 1 ≤ a.im := by omega
        have him2 : 1 ≤ a.im * a.im := by rcases him_cases with h | h <;> nlinarith
        nlinarith [mul_self_nonneg a.re]
      rw [him0] at ha2
      have hre2 : a.re * a.re = 2 := by linarith
      have hre_bound : -1 ≤ a.re ∧ a.re ≤ 1 := by
        constructor <;> nlinarith
      have : a.re = -1 ∨ a.re = 0 ∨ a.re = 1 := by omega
      rcases this with hr | hr | hr <;> rw [hr] at hre2 <;> norm_num at hre2
    · exact Or.inr (zsqrtd_isUnit_of_norm_eq_one hb1)
  have hnot_prime2 : ¬ Prime (⟨2, 0⟩ : Zsqrtd d) := by
    intro hp
    rcases hd2 with ⟨m, hm⟩
    have hdvd : (⟨2, 0⟩ : Zsqrtd d) ∣ (⟨0, 1⟩ : Zsqrtd d) * (⟨0, 1⟩ : Zsqrtd d) := by
      refine ⟨⟨m, 0⟩, ?_⟩
      apply Zsqrtd.ext <;> simp [hm]
    have hdvd1 : (⟨2, 0⟩ : Zsqrtd d) ∣ (⟨0, 1⟩ : Zsqrtd d) := by
      rcases hp.dvd_or_dvd hdvd with h | h <;> exact h
    rcases hdvd1 with ⟨c, hc⟩
    have him := congrArg Zsqrtd.im hc
    simp at him
    omega
  refine ⟨hirr2, hnot_prime2, ?_⟩
  intro π hπ
  rcases Int.even_or_odd π.re with ⟨k, hk⟩ | hodd
  · exfalso
    rcases hd2 with ⟨m, hm⟩
    let c : Zsqrtd d := ⟨2 * k * k + m * π.im * π.im, 2 * k * π.im⟩
    have hsq : π * π = (⟨2, 0⟩ : Zsqrtd d) * c := by
      apply Zsqrtd.ext
      · simp [c, hk, hm]
        ring
      · simp [c, hk]
        ring
    have hpi_dvd_two_c : π ∣ (⟨2, 0⟩ : Zsqrtd d) * c := ⟨π, hsq.symm⟩
    have h_absurd_of_dvd : π ∣ (⟨2, 0⟩ : Zsqrtd d) → False := by
      rintro ⟨u, hu⟩
      have hu_unit : IsUnit u := (hirr2.isUnit_or_isUnit hu).resolve_left hπ.not_isUnit
      rcases hu_unit with ⟨u', rfl⟩
      apply hnot_prime2
      refine ⟨?_, hnot_unit2, ?_⟩
      · intro h0
        have := congrArg Zsqrtd.re h0
        norm_num at this
      · intro x y hxy
        have hpi_dvd_xy : π ∣ x * y := dvd_trans ⟨(u' : Zsqrtd d), hu⟩ hxy
        have htwo_dvd_pi : (⟨2, 0⟩ : Zsqrtd d) ∣ π := by
          refine ⟨(↑u'⁻¹ : Zsqrtd d), ?_⟩
          rw [hu, mul_assoc, Units.mul_inv, mul_one]
        rcases hπ.dvd_or_dvd hpi_dvd_xy with hx | hy
        · exact Or.inl (dvd_trans htwo_dvd_pi hx)
        · exact Or.inr (dvd_trans htwo_dvd_pi hy)
    rcases hπ.dvd_or_dvd hpi_dvd_two_c with h1 | ⟨w, hw⟩
    · exact h_absurd_of_dvd h1
    · have hpi_eq : π = (⟨2, 0⟩ : Zsqrtd d) * w := by
        apply zsqrtd_mul_left_cancel hd_neg hπ.ne_zero
        calc
          π * π = (⟨2, 0⟩ : Zsqrtd d) * c := hsq
          _ = (⟨2, 0⟩ : Zsqrtd d) * (π * w) := by rw [hw]
          _ = π * ((⟨2, 0⟩ : Zsqrtd d) * w) := by ring
      have hpi_dvd_two_w : π ∣ (⟨2, 0⟩ : Zsqrtd d) * w := ⟨1, by rw [mul_one, hpi_eq]⟩
      rcases hπ.dvd_or_dvd hpi_dvd_two_w with h1 | ⟨t, ht⟩
      · exact h_absurd_of_dvd h1
      · have hone : (1 : Zsqrtd d) = (⟨2, 0⟩ : Zsqrtd d) * t := by
          apply zsqrtd_mul_left_cancel hd_neg hπ.ne_zero
          calc
            π * 1 = π := mul_one π
            _ = (⟨2, 0⟩ : Zsqrtd d) * w := hpi_eq
            _ = (⟨2, 0⟩ : Zsqrtd d) * (π * t) := by rw [ht]
            _ = π * ((⟨2, 0⟩ : Zsqrtd d) * t) := by ring
        apply hnot_unit2
        refine ⟨⟨⟨2, 0⟩, t, hone.symm, ?_⟩, rfl⟩
        rw [mul_comm, ← hone]
  · exact hodd

theorem Conjectures.Goldbach.AntoCondZnegSixteenAndEightDyadicExcision : (by
  classical
  exact
    (Irreducible (⟨2, 0⟩ : Zsqrtd (-8)) ∧ ¬ Prime (⟨2, 0⟩ : Zsqrtd (-8)) ∧
     ∀ π : Zsqrtd (-8), Prime π → Odd π.re) ∧
    (Irreducible (⟨2, 0⟩ : Zsqrtd (-16)) ∧ ¬ Prime (⟨2, 0⟩ : Zsqrtd (-16)) ∧
     ∀ π : Zsqrtd (-16), Prime π → Odd π.re)) := by
  exact ⟨dyadic_excision (by norm_num) ⟨-4, by norm_num⟩,
         dyadic_excision (by norm_num) ⟨-8, by norm_num⟩⟩
