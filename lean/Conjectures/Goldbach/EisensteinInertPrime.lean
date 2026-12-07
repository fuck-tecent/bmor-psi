import Mathlib

private lemma dvd_cast_iff_re_im (p : ℕ) (z : QuadraticAlgebra ℤ (-1) 1) :
    (p : QuadraticAlgebra ℤ (-1) 1) ∣ z ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w.re, ?_⟩, ⟨w.im, ?_⟩⟩
    · have := congrArg QuadraticAlgebra.re hw
      simpa using this
    · have := congrArg QuadraticAlgebra.im hw
      simpa using this
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp [hu, hv]

private lemma zmod_eisenstein_norm_zero {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (u v : ZMod p) (h : u ^ 2 + u * v + v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hv : v = 0
  · subst hv
    have hu2 : u ^ 2 = 0 := by simpa using h
    exact ⟨sq_eq_zero_iff.mp hu2, rfl⟩
  · exfalso
    set t : ZMod p := u * v⁻¹
    have ht : t ^ 2 + t + 1 = 0 := by
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
      have hmul : (t ^ 2 + t + 1) * v ^ 2 = u ^ 2 + u * v + v ^ 2 := by
        simp only [t]
        field_simp [hv]
      rw [h] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hv2
    have ht3 : t ^ 3 = 1 := by
      have hfac : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
      rw [ht, mul_zero] at hfac
      exact sub_eq_zero.mp hfac
    have ht_ne_one : t ≠ 1 := by
      intro h1
      rw [h1] at ht
      have h3 : ((3 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination ht
      have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3dvd
      have hp2 : 2 ≤ p := hp.two_le
      have hne2 : p ≠ 2 := by
        intro h2
        subst h2
        norm_num at h3dvd
      omega
    have ht_ne_zero : t ≠ 0 := by
      intro h0
      rw [h0] at ht3
      norm_num at ht3
    let x : (ZMod p)ˣ := Units.mk0 t ht_ne_zero
    have hx3 : x ^ 3 = 1 := by
      ext
      simpa [x] using ht3
    have hx_ne_one : x ≠ 1 := by
      intro hx1
      apply ht_ne_one
      simpa [x] using congrArg Units.val hx1
    have hord_dvd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
    have hord_ne_one : orderOf x ≠ 1 := by
      intro h1
      exact hx_ne_one (orderOf_eq_one_iff.mp h1)
    have hord : orderOf x = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd with h1 | h3
      · exact absurd h1 hord_ne_one
      · exact h3
    have hcard_dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [← hord]
      exact orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hcard_dvd
    have hp2 : 2 ≤ p := hp.two_le
    omega

theorem Conjectures.Goldbach.EisensteinInertPrime : (by
    classical
    exact ∀ p : ℕ, p.Prime → p % 3 = 2 →
      Prime (p : QuadraticAlgebra ℤ (-1) 1)) := by
  intro p hp hp3
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, Nat.cast_eq_zero] at hre
    exact hp.ne_zero hre
  · intro hu
    have hnu : IsUnit (QuadraticAlgebra.norm (p : QuadraticAlgebra ℤ (-1) 1)) :=
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
    rw [QuadraticAlgebra.norm_natCast] at hnu
    have hsq : ((p : ℤ) ^ 2).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hnu
    have hp2 : p ^ 2 = 1 := by
      simpa [Int.natAbs_pow, Int.natAbs_natCast] using hsq
    have : p ≥ 2 := hp.two_le
    nlinarith
  · intro x y hxy
    have hndvd : (p : ℤ) ^ 2 ∣ QuadraticAlgebra.norm x * QuadraticAlgebra.norm y := by
      rcases hxy with ⟨w, hw⟩
      have hn := congrArg QuadraticAlgebra.norm hw
      rw [map_mul, map_mul, QuadraticAlgebra.norm_natCast] at hn
      exact ⟨QuadraticAlgebra.norm w, hn⟩
    have hpdvd : (p : ℤ) ∣ QuadraticAlgebra.norm x * QuadraticAlgebra.norm y :=
      dvd_trans ⟨(p : ℤ), by ring⟩ hndvd
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hprimeZ.dvd_or_dvd hpdvd with hdx | hdy
    · left
      rw [dvd_cast_iff_re_im]
      have hz : ((x.re : ZMod p) ^ 2 + (x.re : ZMod p) * (x.im : ZMod p) +
          (x.im : ZMod p) ^ 2) = 0 := by
        have h0 : ((QuadraticAlgebra.norm x : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (QuadraticAlgebra.norm x) p).mpr hdx
        simpa [QuadraticAlgebra.norm_def, pow_two] using h0
      have ⟨hre0, him0⟩ := zmod_eisenstein_norm_zero hp hp3 (x.re : ZMod p) (x.im : ZMod p) hz
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x.re p).mp hre0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd x.im p).mp him0⟩
    · right
      rw [dvd_cast_iff_re_im]
      have hz : ((y.re : ZMod p) ^ 2 + (y.re : ZMod p) * (y.im : ZMod p) +
          (y.im : ZMod p) ^ 2) = 0 := by
        have h0 : ((QuadraticAlgebra.norm y : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (QuadraticAlgebra.norm y) p).mpr hdy
        simpa [QuadraticAlgebra.norm_def, pow_two] using h0
      have ⟨hre0, him0⟩ := zmod_eisenstein_norm_zero hp hp3 (y.re : ZMod p) (y.im : ZMod p) hz
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd y.re p).mp hre0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd y.im p).mp him0⟩
