import Mathlib

theorem Conjectures.Goldbach.AlpogeWangLichtmanOddInversePhase : (by
  classical
  exact
    ∀ (r g l l' : ℕ), 0 < r → 0 < g → 0 < l → 0 < l' →
      Odd (r*g*l*l') →
      let m : ℕ := r*g*l*l'
      let m₁ : ℕ := r*g*l
      let m₂ : ℕ := r*g*l'
      ∀ (d f j j' : ℤ), Int.gcd d (m : ℤ) = 1 →
        let u := Int.gcdA d (m : ℤ)
        let u₁ := Int.gcdA d (m₁ : ℤ)
        let u₂ := Int.gcdA d (m₂ : ℤ)
        let v := Int.gcdA (2*d) (m : ℤ)
        let n := j'*(l : ℤ)-j*(l' : ℤ)
        Int.gcd (2*d) (m : ℤ) = 1 ∧
        Int.ModEq (m : ℤ) (f*(j'*(l : ℤ)*u₂-j*(l' : ℤ)*u₁)) (f*n*u) ∧
        Int.ModEq (m : ℤ) (2*f*n*v) (f*n*u)) := by
  classical
  intro r g l l' _ _ _ _ hodd m m₁ m₂ d f j j' hgcd u u₁ u₂ v n
  have h2m : Int.gcd 2 (m : ℤ) = 1 := by
    have hnat : Nat.Coprime 2 m := hodd.coprime_two_left
    exact_mod_cast hnat.gcd_eq_one
  have hgcd2d : Int.gcd (2 * d) (m : ℤ) = 1 := by
    have h1 : IsCoprime (2 : ℤ) (m : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr h2m
    have h2 : IsCoprime d (m : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    exact Int.isCoprime_iff_gcd_eq_one.mp (h1.mul_left h2)
  have hm1_eq : (m : ℤ) = (m₁ : ℤ) * (l' : ℤ) := by dsimp only [m, m₁]; push_cast; ring
  have hm2_eq : (m : ℤ) = (m₂ : ℤ) * (l : ℤ) := by dsimp only [m, m₂]; push_cast; ring
  have hm1_dvd : (m₁ : ℤ) ∣ (m : ℤ) := ⟨(l' : ℤ), hm1_eq⟩
  have hm2_dvd : (m₂ : ℤ) ∣ (m : ℤ) := ⟨(l : ℤ), hm2_eq⟩
  have hgcd1 : Int.gcd d (m₁ : ℤ) = 1 := by
    have h1 : IsCoprime d ((m₁ : ℤ) * (l' : ℤ)) := by
      rw [← hm1_eq]; exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    exact Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_left
  have hgcd2 : Int.gcd d (m₂ : ℤ) = 1 := by
    have h1 : IsCoprime d ((m₂ : ℤ) * (l : ℤ)) := by
      rw [← hm2_eq]; exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    exact Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_left
  have hdu : Int.ModEq (m : ℤ) (d * u) 1 := by
    have h := Int.gcd_eq_gcd_ab d (m : ℤ)
    rw [hgcd] at h
    push_cast at h
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdB d (m : ℤ), ?_⟩
    dsimp only [u]
    linarith
  have hdu1 : Int.ModEq (m₁ : ℤ) (d * u₁) 1 := by
    have h := Int.gcd_eq_gcd_ab d (m₁ : ℤ)
    rw [hgcd1] at h
    push_cast at h
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdB d (m₁ : ℤ), ?_⟩
    dsimp only [u₁]
    linarith
  have hdu2 : Int.ModEq (m₂ : ℤ) (d * u₂) 1 := by
    have h := Int.gcd_eq_gcd_ab d (m₂ : ℤ)
    rw [hgcd2] at h
    push_cast at h
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdB d (m₂ : ℤ), ?_⟩
    dsimp only [u₂]
    linarith
  have h2dv : Int.ModEq (m : ℤ) (2 * d * v) 1 := by
    have h := Int.gcd_eq_gcd_ab (2 * d) (m : ℤ)
    rw [hgcd2d] at h
    push_cast at h
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdB (2 * d) (m : ℤ), ?_⟩
    dsimp only [v]
    linarith
  have hu1_eq : Int.ModEq (m₁ : ℤ) u₁ u := by
    have hdu_m1 : Int.ModEq (m₁ : ℤ) (d * u) 1 := hdu.of_dvd hm1_dvd
    have h1 : Int.ModEq (m₁ : ℤ) (1 * u₁) ((d * u) * u₁) := hdu_m1.symm.mul_right u₁
    have h2 : Int.ModEq (m₁ : ℤ) (u * (d * u₁)) (u * 1) := hdu1.mul_left u
    have h3 : (d * u) * u₁ = u * (d * u₁) := by ring
    rw [h3] at h1
    simpa [one_mul, mul_one] using h1.trans h2
  have hu2_eq : Int.ModEq (m₂ : ℤ) u₂ u := by
    have hdu_m2 : Int.ModEq (m₂ : ℤ) (d * u) 1 := hdu.of_dvd hm2_dvd
    have h1 : Int.ModEq (m₂ : ℤ) (1 * u₂) ((d * u) * u₂) := hdu_m2.symm.mul_right u₂
    have h2 : Int.ModEq (m₂ : ℤ) (u * (d * u₂)) (u * 1) := hdu2.mul_left u
    have h3 : (d * u) * u₂ = u * (d * u₂) := by ring
    rw [h3] at h1
    simpa [one_mul, mul_one] using h1.trans h2
  have hl1 : Int.ModEq (m : ℤ) ((l' : ℤ) * u₁) ((l' : ℤ) * u) := by
    rw [Int.modEq_iff_dvd] at hu1_eq ⊢
    rcases hu1_eq with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hm_eq : (m : ℤ) = (m₁ : ℤ) * (l' : ℤ) := by dsimp only [m, m₁]; push_cast; ring
    rw [hm_eq]
    linear_combination (l' : ℤ) * hk
  have hl2 : Int.ModEq (m : ℤ) ((l : ℤ) * u₂) ((l : ℤ) * u) := by
    rw [Int.modEq_iff_dvd] at hu2_eq ⊢
    rcases hu2_eq with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hm_eq : (m : ℤ) = (m₂ : ℤ) * (l : ℤ) := by dsimp only [m, m₂]; push_cast; ring
    rw [hm_eq]
    linear_combination (l : ℤ) * hk
  have hpart2 : Int.ModEq (m : ℤ) (f * (j' * (l : ℤ) * u₂ - j * (l' : ℤ) * u₁)) (f * n * u) := by
    have h1 : Int.ModEq (m : ℤ) (j' * ((l : ℤ) * u₂)) (j' * ((l : ℤ) * u)) :=
      hl2.mul_left j'
    have h2 : Int.ModEq (m : ℤ) (j * ((l' : ℤ) * u₁)) (j * ((l' : ℤ) * u)) :=
      hl1.mul_left j
    have hsub := (h1.sub h2).mul_left f
    have hL : f * (j' * ((l : ℤ) * u₂) - j * ((l' : ℤ) * u₁)) =
        f * (j' * (l : ℤ) * u₂ - j * (l' : ℤ) * u₁) := by ring
    have hR : f * (j' * ((l : ℤ) * u) - j * ((l' : ℤ) * u)) = f * n * u := by
      dsimp only [n]; ring
    rwa [hL, hR] at hsub
  have hpart3 : Int.ModEq (m : ℤ) (2 * f * n * v) (f * n * u) := by
    have h2vu : Int.ModEq (m : ℤ) (2 * v) u := by
      have h1 : Int.ModEq (m : ℤ) (1 * (2 * v)) ((d * u) * (2 * v)) := hdu.symm.mul_right (2 * v)
      have h2 : Int.ModEq (m : ℤ) (u * (2 * d * v)) (u * 1) := h2dv.mul_left u
      have h3 : (d * u) * (2 * v) = u * (2 * d * v) := by ring
      rw [h3] at h1
      simpa [one_mul, mul_one] using h1.trans h2
    have hscaled := h2vu.mul_left (f * n)
    have hL : f * n * (2 * v) = 2 * f * n * v := by ring
    rwa [hL] at hscaled
  exact ⟨hgcd2d, hpart2, hpart3⟩
