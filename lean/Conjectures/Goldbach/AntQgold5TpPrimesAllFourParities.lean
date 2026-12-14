import Mathlib

private theorem fourParities_kernel (m a b r c d : ℤ)
    (hn : a * (a + b) - b ^ 2 = m)
    (h1 : b * d - a * c = -r) (h2 : (a + b) * d - b * c = 1)
    (h3 : a + r * b = m * d) (h4 : b + r * (a + b) = m * c) (x y : ℤ) :
    m ∣ x + r * y ↔ ∃ u v : ℤ, x = a * u + b * v ∧ y = b * u + (a + b) * v := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(a + b) * t - c * y, -b * t + d * y, ?_, ?_⟩
    · linear_combination ht - t * hn - y * h1
    · linear_combination -y * h2
  · rintro ⟨u, v, rfl, rfl⟩
    refine ⟨d * u + c * v, ?_⟩
    linear_combination u * h3 + v * h4

private theorem fourParities_primeAt (m : ℕ) [Fact (Nat.Prime m)] (a b r c d : ℤ)
    (hn : a * (a + b) - b ^ 2 = (m : ℤ))
    (hr : (r : ZMod m) ^ 2 = (r : ZMod m) + 1)
    (h1 : b * d - a * c = -r) (h2 : (a + b) * d - b * c = 1)
    (h3 : a + r * b = (m : ℤ) * d) (h4 : b + r * (a + b) = (m : ℤ) * c) :
    Prime (⟨a, b⟩ : QuadraticAlgebra ℤ 1 1) := by
  let p : QuadraticAlgebra ℤ 1 1 := ⟨a, b⟩
  let res (z : QuadraticAlgebra ℤ 1 1) : ZMod m := ↑(z.re + r * z.im)
  have res_mul (x y : QuadraticAlgebra ℤ 1 1) : res (x * y) = res x * res y := by
    simp only [res, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-(x.im : ZMod m) * (y.im : ZMod m)) * hr
  have res_zero (z : QuadraticAlgebra ℤ 1 1) : res z = 0 ↔ p ∣ z := by
    change ((↑(z.re + r * z.im) : ZMod m) = 0) ↔ p ∣ z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, fourParities_kernel _ _ _ _ _ _ hn h1 h2 h3 h4]
    constructor
    · rintro ⟨u, v, hu, hv⟩
      refine ⟨⟨u, v⟩, ?_⟩
      ext
      · simpa [p] using hu
      · change z.im = a * v + b * u + 1 * b * v
        linear_combination hv
    · rintro ⟨w, rfl⟩
      refine ⟨w.re, w.im, by simp [p], ?_⟩
      change a * w.im + b * w.re + 1 * b * w.im = b * w.re + (a + b) * w.im
      ring
  have hm : 2 ≤ m := (Fact.out : Nat.Prime m).two_le
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have ha := congrArg QuadraticAlgebra.re hz
    have hb := congrArg QuadraticAlgebra.im hz
    change a = 0 at ha
    change b = 0 at hb
    simp [ha, hb] at hn
    omega
  · intro hu
    have hup := hu.map (QuadraticAlgebra.norm : QuadraticAlgebra ℤ 1 1 →* ℤ)
    have hnorm : QuadraticAlgebra.norm p = (m : ℤ) := by
      rw [QuadraticAlgebra.norm_def]
      change a * a + 1 * a * b - 1 * b * b = (m : ℤ)
      linear_combination hn
    rw [hnorm, Int.isUnit_iff] at hup
    omega
  · intro x y hxy
    have hz := (res_zero (x * y)).mpr hxy
    rw [res_mul, mul_eq_zero] at hz
    exact hz.imp (res_zero x).mp (res_zero y).mp

/-
The modulo-two coordinate test follows the verified
AntQgold5FundUnitAndTwoInert.
-/
private theorem fourParities_twoPrime : Prime (⟨2, 0⟩ : QuadraticAlgebra ℤ 1 1) := by
  have hd (z : QuadraticAlgebra ℤ 1 1) :
      (⟨2, 0⟩ : QuadraticAlgebra ℤ 1 1) ∣ z ↔ (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by
    constructor
    · rintro ⟨c, rfl⟩
      simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
      exact ⟨⟨r, i⟩, by ext <;> simp [hr, hi, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]⟩
  have hz (x : ℤ) : (2 : ℤ) ∣ x ↔ ((x : ZMod 2) = 0) := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrArg QuadraticAlgebra.re h
    simp at h'
  · intro h
    have h' := h.map (QuadraticAlgebra.norm : QuadraticAlgebra ℤ 1 1 →* ℤ)
    rw [QuadraticAlgebra.norm_def, Int.isUnit_iff] at h'
    norm_num at h'
  · intro a b h
    rw [hd] at h
    rw [hd, hd]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hz] at h ⊢
    push_cast at h
    have hfinite : ∀ p q r s : ZMod 2, p * r + 1 * q * s = 0 →
        p * s + q * r + 1 * q * s = 0 → (p = 0 ∧ q = 0) ∨ (r = 0 ∧ s = 0) := by decide
    exact hfinite _ _ _ _ h.1 h.2

theorem Conjectures.Goldbach.AntQgold5TpPrimesAllFourParities : (by
  classical
  exact (Prime (⟨2, 0⟩ : QuadraticAlgebra ℤ 1 1) ∧
      0 < 2 * (2 : ℤ) + 0 ∧ 0 < QuadraticAlgebra.norm (⟨2, 0⟩ : QuadraticAlgebra ℤ 1 1)) ∧
    (Prime (⟨2, 1⟩ : QuadraticAlgebra ℤ 1 1) ∧
      0 < 2 * (2 : ℤ) + 1 ∧ 0 < QuadraticAlgebra.norm (⟨2, 1⟩ : QuadraticAlgebra ℤ 1 1)) ∧
    (Prime (⟨3, 2⟩ : QuadraticAlgebra ℤ 1 1) ∧
      0 < 2 * (3 : ℤ) + 2 ∧ 0 < QuadraticAlgebra.norm (⟨3, 2⟩ : QuadraticAlgebra ℤ 1 1)) ∧
    (Prime (⟨3, 1⟩ : QuadraticAlgebra ℤ 1 1) ∧
      0 < 2 * (3 : ℤ) + 1 ∧ 0 < QuadraticAlgebra.norm (⟨3, 1⟩ : QuadraticAlgebra ℤ 1 1))) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h5 := fourParities_primeAt 5 2 1 3 2 1
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11₁ := fourParities_primeAt 11 3 2 4 2 1
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11₂ := fourParities_primeAt 11 3 1 8 3 1
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨fourParities_twoPrime, ?_, ?_⟩, ⟨h5, ?_, ?_⟩, ⟨h11₁, ?_, ?_⟩, ⟨h11₂, ?_, ?_⟩⟩ <;>
    norm_num [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
