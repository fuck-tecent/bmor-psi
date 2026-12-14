import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Dispersion3

open scoped BigOperators FourierTransform
open Real MeasureTheory Filter Topology

namespace Conjectures.Goldbach.Maynard11over21

section DispersionSimplify




























lemma norm_eC_sub_one_le (θ : ℝ) : ‖SwitchSqrt.eC θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have hsq : ‖SwitchSqrt.eC θ - 1‖ ^ 2 ≤ (2 * Real.pi * |θ|) ^ 2 := by
    have hnormSq : ‖SwitchSqrt.eC θ - 1‖ ^ 2 =
        (Real.cos (2 * Real.pi * θ) - 1) ^ 2 + (Real.sin (2 * Real.pi * θ)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold SwitchSqrt.eC
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
      ring
    rw [hnormSq]
    have htrig : (Real.cos (2 * Real.pi * θ) - 1) ^ 2 + (Real.sin (2 * Real.pi * θ)) ^ 2 =
        4 * (Real.sin (Real.pi * θ)) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
      have h2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
        have hc := Real.cos_two_mul (Real.pi * θ)
        have hcs := Real.cos_sq_add_sin_sq (Real.pi * θ)
        have heq : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
        rw [heq] at hc
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (Real.pi * θ)| ≤ |Real.pi * θ| := Real.abs_sin_le_abs (x := Real.pi * θ)
    have hsin2 : (Real.sin (Real.pi * θ)) ^ 2 ≤ (Real.pi * |θ|) ^ 2 := by
      have h1 : |Real.sin (Real.pi * θ)| ^ 2 ≤ |Real.pi * θ| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin 2
      rw [sq_abs, sq_abs] at h1
      simpa [mul_pow, sq_abs] using h1
    calc 4 * (Real.sin (Real.pi * θ)) ^ 2
        ≤ 4 * (Real.pi * |θ|) ^ 2 := by linarith
      _ = (2 * Real.pi * |θ|) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)


lemma norm_bumpHat_le_two (t : ℝ) : ‖SwitchSqrt.bumpHat t‖ ≤ 2 := by
  have h1 : SwitchSqrt.bumpHat t = 𝓕 SwitchSqrt.bumpC t := rfl
  rw [h1, SwitchSqrt.fourier_real_eq_eC]
  have hle : ‖∫ x : ℝ, SwitchSqrt.eC (-(x * t)) * SwitchSqrt.bumpC x‖ ≤
      ∫ x : ℝ, SwitchSqrt.bumpFun x := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [norm_mul, SwitchSqrt.norm_eC, one_mul]
    dsimp only [SwitchSqrt.bumpC]
    rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg x)]
  refine hle.trans ?_
  obtain ⟨c₀, _, hc₀_le, hbh0⟩ := SwitchSqrt.bumpHat_zero_real
  have hbh0_eq : SwitchSqrt.bumpHat 0 = ((∫ x : ℝ, SwitchSqrt.bumpFun x : ℝ) : ℂ) := by
    change 𝓕 SwitchSqrt.bumpC 0 = _
    rw [SwitchSqrt.fourier_real_eq_eC]
    simp only [mul_zero, neg_zero, SwitchSqrt.eC_zero, one_mul]
    dsimp only [SwitchSqrt.bumpC]
    exact integral_ofReal
  have hreal_eq : (∫ x : ℝ, SwitchSqrt.bumpFun x) = c₀ := by
    have h := hbh0_eq.symm.trans hbh0
    exact_mod_cast h
  rw [hreal_eq]
  exact hc₀_le





private lemma bezout_dispersion_zmod_core
    {q r₁ r₂ n₁ n₂ : ℕ}
    (_hq : 1 ≤ q) (_hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hn₁ : 1 ≤ n₁) (_hn₂ : 1 ≤ n₂)
    (hr₁r₂ : Nat.Coprime r₁ r₂) (hr₂q : Nat.Coprime r₂ q)
    (hn₁qr₁ : Nat.Coprime n₁ (q * r₁)) (hn₂qr₂ : Nat.Coprime n₂ (q * r₂)) :
    let _ : NeZero r₂ := ⟨by omega⟩
    let _ : NeZero (n₁ * r₂) := ⟨by positivity⟩
    let u : ℕ := (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val
    let v : ℕ := (((q * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
    ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
      (((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂))) =
      (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod (n₁ * r₂)) := by
  have : NeZero r₂ := ⟨by omega⟩
  have : NeZero (n₁ * r₂) := ⟨by positivity⟩
  set u : ℕ := (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val
  set v : ℕ := (((q * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  have hn₂r₂ : Nat.Coprime n₂ r₂ := hn₂qr₂.coprime_dvd_right (dvd_mul_left r₂ q)
  have hcop_u : Nat.Coprime (n₂ * q * r₁) r₂ := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨hn₂r₂, hr₂q.symm⟩, hr₁r₂⟩
  have hcop_v : Nat.Coprime (q * r₁) (n₁ * r₂) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨hn₁qr₁.symm, ?_⟩
    rw [Nat.coprime_mul_iff_left]
    exact ⟨hr₂q.symm, hr₁r₂⟩
  have hu_mod : ((u * (n₂ * q * r₁) : ℕ) : ZMod r₂) = 1 := by
    have hunit : IsUnit (((n₂ * q * r₁ : ℕ) : ZMod r₂)) :=
      (ZMod.isUnit_iff_coprime (n₂ * q * r₁) r₂).mpr hcop_u
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
    exact ZMod.mul_inv_of_unit _ hunit
  have hu_dvd : (r₂ : ℤ) ∣ ((u * (n₂ * q * r₁) : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, hu_mod, sub_self]
  have hnu_dvd : ((n₁ * r₂ : ℕ) : ℤ) ∣ (((n₁ * u : ℕ) * (n₂ * q * r₁) : ℕ) : ℤ) - (n₁ : ℤ) := by
    obtain ⟨t, ht⟩ := hu_dvd
    refine ⟨t, ?_⟩
    push_cast at ht ⊢
    calc (n₁ : ℤ) * (u : ℤ) * ((n₂ : ℤ) * (q : ℤ) * (r₁ : ℤ)) - (n₁ : ℤ)
        = (n₁ : ℤ) * ((u : ℤ) * ((n₂ : ℤ) * (q : ℤ) * (r₁ : ℤ)) - 1) := by ring
      _ = (n₁ : ℤ) * ((r₂ : ℤ) * t) := by rw [ht]
      _ = (n₁ : ℤ) * (r₂ : ℤ) * t := by ring
  have hnu_mod : ((n₁ * u : ℕ) : ZMod (n₁ * r₂)) * ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) =
      (n₁ : ZMod (n₁ * r₂)) := by
    have hz : (((((n₁ * u : ℕ) * (n₂ * q * r₁) : ℕ) : ℤ) - (n₁ : ℤ) : ℤ) : ZMod (n₁ * r₂)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnu_dvd
    simp only [Int.cast_sub, Int.cast_natCast, Nat.cast_mul] at hz
    have hz' : ((n₁ * u : ℕ) : ZMod (n₁ * r₂)) * ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) -
        (n₁ : ZMod (n₁ * r₂)) = 0 := by
      simpa [Nat.cast_mul] using hz
    exact sub_eq_zero.mp hz'
  have hv_mod : (v : ZMod (n₁ * r₂)) * ((q * r₁ : ℕ) : ZMod (n₁ * r₂)) = 1 := by
    have hunit : IsUnit (((q * r₁ : ℕ) : ZMod (n₁ * r₂))) :=
      (ZMod.isUnit_iff_coprime (q * r₁) (n₁ * r₂)).mpr hcop_v
    rw [mul_comm (v : ZMod (n₁ * r₂)), ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hvn2_mod : (v : ZMod (n₁ * r₂)) * ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) =
      (n₂ : ZMod (n₁ * r₂)) := by
    have hre : ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) =
        (n₂ : ZMod (n₁ * r₂)) * ((q * r₁ : ℕ) : ZMod (n₁ * r₂)) := by push_cast; ring
    rw [hre, mul_left_comm, hv_mod, mul_one]
  push_cast
  calc (((n₁ : ZMod (n₁ * r₂)) * (u : ZMod (n₁ * r₂)) - (v : ZMod (n₁ * r₂))) *
          ((n₂ : ZMod (n₁ * r₂)) * (q : ZMod (n₁ * r₂)) * (r₁ : ZMod (n₁ * r₂))))
      = ((n₁ * u : ℕ) : ZMod (n₁ * r₂)) * ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) -
        (v : ZMod (n₁ * r₂)) * ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) := by push_cast; ring
    _ = (n₁ : ZMod (n₁ * r₂)) - (n₂ : ZMod (n₁ * r₂)) := by rw [hnu_mod, hvn2_mod]



private lemma bezout_reciprocity_eC_local {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (h : ℤ) :
    let _ : NeZero a := ⟨by omega⟩
    let _ : NeZero b := ⟨by omega⟩
    SwitchSqrt.eC (((h : ℝ) * (((a : ZMod b)⁻¹).val : ℝ)) / (b : ℝ)) =
      SwitchSqrt.eC (((-h : ℝ) * (((b : ZMod a)⁻¹).val : ℝ)) / (a : ℝ)) *
        SwitchSqrt.eC ((h : ℝ) / ((a : ℝ) * (b : ℝ))) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  set u : ℕ := ((a : ZMod b)⁻¹).val
  set v : ℕ := ((b : ZMod a)⁻¹).val
  have hu_mod : ((a * u : ℕ) : ZMod b) = 1 := by
    have hunit : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hv_mod : ((b * v : ℕ) : ZMod a) = 1 := by
    have hunit : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hb_dvd : (b : ℤ) ∣ ((a : ℤ) * (u : ℤ) + (b : ℤ) * (v : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ← Nat.cast_mul, hu_mod, sub_self]
  have ha_dvd : (a : ℤ) ∣ ((a : ℤ) * (u : ℤ) + (b : ℤ) * (v : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ← Nat.cast_mul, hv_mod, sub_self]
  have hab_dvd : ((a * b : ℕ) : ℤ) ∣ ((a : ℤ) * (u : ℤ) + (b : ℤ) * (v : ℤ) - 1) := by
    have h1 : (a : ℤ) * (b : ℤ) ∣ ((a : ℤ) * (u : ℤ) + (b : ℤ) * (v : ℤ) - 1) :=
      IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) ha_dvd hb_dvd
    simpa [Nat.cast_mul] using h1
  obtain ⟨k, hk⟩ := hab_dvd
  rw [← SwitchSqrt.eC_add]
  refine SwitchSqrt.eC_eq_of_int_sub (k := h * k) ?_
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hkR : (a : ℝ) * (u : ℝ) + (b : ℝ) * (v : ℝ) - 1 = (a : ℝ) * (b : ℝ) * (k : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at this ⊢
    linarith
  push_cast
  field_simp [ha0, hb0]
  linear_combination (h : ℝ) * hkR



private lemma bezout_dispersion_phase_step
    {q r₁ r₂ n₁ n₂ : ℕ} {a h : ℤ}
    (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hn₁ : 1 ≤ n₁)
    (hr₁r₂ : Nat.Coprime r₁ r₂) (hr₂q : Nat.Coprime r₂ q)
    (hn₁qr₁ : Nat.Coprime n₁ (q * r₁)) :
    let _ : NeZero r₂ := ⟨by omega⟩
    let _ : NeZero (n₁ * r₂) := ⟨by positivity⟩
    let u : ℕ := (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val
    let v : ℕ := (((q * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
    SwitchSqrt.eC (
      ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
      ((a : ℝ) * (h : ℝ) * (u : ℝ)) / (r₂ : ℝ)) =
    SwitchSqrt.eC (
      ((a : ℝ) * (h : ℝ) * ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) *
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) := by
  have : NeZero r₂ := ⟨by omega⟩
  have : NeZero (n₁ * r₂) := ⟨by positivity⟩
  set u : ℕ := (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val
  set v : ℕ := (((q * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  have hcop : Nat.Coprime (n₁ * r₂) (q * r₁) := by
    rw [Nat.coprime_mul_iff_left]
    refine ⟨hn₁qr₁, ?_⟩
    rw [Nat.coprime_mul_iff_right]
    exact ⟨hr₂q, hr₁r₂.symm⟩
  have hbez := bezout_reciprocity_eC_local (a := n₁ * r₂) (b := q * r₁)
    (by nlinarith) (by nlinarith) hcop (a * h)
  dsimp only
  rw [SwitchSqrt.eC_add]
  have hcast_ah : (((a * h : ℤ) : ℝ)) = (a : ℝ) * (h : ℝ) := by push_cast; ring
  have h1 : SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) /
      ((q * r₁ : ℕ) : ℝ)) =
      SwitchSqrt.eC (((-(a * h : ℤ) : ℝ) * (v : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) *
      SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / (((n₁ * r₂ : ℕ) : ℝ) * ((q * r₁ : ℕ) : ℝ))) := by
    simpa [hcast_ah, v] using hbez
  rw [h1]
  have hden_eq : (((n₁ * r₂ : ℕ) : ℝ) * ((q * r₁ : ℕ) : ℝ)) = ((q * r₁ * r₂ * n₁ : ℕ) : ℝ) := by
    push_cast; ring
  rw [hden_eq, mul_right_comm, ← SwitchSqrt.eC_add]
  congr 2
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := by positivity
  have hr₂_ne : (r₂ : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn₁_ne, hr₂_ne]
  ring





lemma bezout_dispersion_phase_small_divisor
    {q r₁ r₂ n₁ n₂ : ℕ} {a h : ℤ}
    (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hr₁r₂ : Nat.Coprime r₁ r₂) (hr₂q : Nat.Coprime r₂ q)
    (hn₁qr₁ : Nat.Coprime n₁ (q * r₁)) (hn₂qr₂ : Nat.Coprime n₂ (q * r₂))
    (hn₁n₂ : Nat.Coprime n₁ n₂) :
    SwitchSqrt.eC (
      ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
      ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ)) =
    SwitchSqrt.eC (
      ((a : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
        ((((q * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) *
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) := by
  have : NeZero r₂ := ⟨by omega⟩
  have : NeZero (n₁ * r₂) := ⟨by positivity⟩
  rw [bezout_dispersion_phase_step hq hr₁ hr₂ hn₁ hr₁r₂ hr₂q hn₁qr₁]
  congr 1
  set u : ℕ := (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val
  set v : ℕ := (((q * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  set w : ℕ := (((q * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  have hcore := bezout_dispersion_zmod_core hq hr₁ hr₂ hn₁ hn₂ hr₁r₂ hr₂q hn₁qr₁ hn₂qr₂
  have hcop_qnr : Nat.Coprime (q * n₂ * r₁) (n₁ * r₂) := by
    have hn₂r₂ : Nat.Coprime n₂ r₂ := hn₂qr₂.coprime_dvd_right (dvd_mul_left r₂ q)
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨(hn₁qr₁.coprime_dvd_right (dvd_mul_right q r₁)).symm, hr₂q.symm⟩,
      ⟨hn₁n₂.symm, hn₂r₂⟩⟩,
      ⟨(hn₁qr₁.coprime_dvd_right (dvd_mul_left r₁ q)).symm, hr₁r₂⟩⟩
  have hw_mod : ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂)) = 1 := by
    have hunit : IsUnit (((q * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))) :=
      (ZMod.isUnit_iff_coprime (q * n₂ * r₁) (n₁ * r₂)).mpr hcop_qnr
    have hcomm : ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) = ((q * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) := by
      push_cast; ring
    rw [hcomm, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hcong : ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) =
      (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂)) := by
    calc ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂))
        = ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
            (((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂))) := by rw [hw_mod, mul_one]
      _ = (((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
            ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂))) * (w : ZMod (n₁ * r₂)) := by ring
      _ = (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂)) := by rw [hcore]
  have hdvd : ((n₁ * r₂ : ℕ) : ℤ) ∣
      a * h * (((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - a * h * ((n₁ : ℤ) - (n₂ : ℤ)) * (w : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (((((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - ((n₁ : ℤ) - (n₂ : ℤ)) * (w : ℤ) : ℤ) :
        ZMod (n₁ * r₂)) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hcong, sub_self]
    have h2 : a * h * (((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - a * h * ((n₁ : ℤ) - (n₂ : ℤ)) * (w : ℤ) =
        a * h * ((((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - ((n₁ : ℤ) - (n₂ : ℤ)) * (w : ℤ)) := by ring
    rw [h2, Int.cast_mul, h1, mul_zero]
  obtain ⟨m, hm⟩ := hdvd
  refine SwitchSqrt.eC_eq_of_int_sub (k := m) ?_
  have hden_ne : ((n₁ * r₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hmR : ((a : ℝ) * (h : ℝ) * ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ℝ)) -
      ((a : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * (w : ℝ)) =
      ((n₁ * r₂ : ℕ) : ℝ) * (m : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at this ⊢
    linarith
  rw [← sub_div, hmR, mul_div_cancel_left₀ _ hden_ne]





lemma bezout_dispersion_phase_fouvry
    {q r₁ r₂ n₁ n₂ : ℕ} {a h k : ℤ}
    (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hr₁r₂ : Nat.Coprime r₁ r₂) (hr₂q : Nat.Coprime r₂ q)
    (hn₁qr₁ : Nat.Coprime n₁ (q * r₁)) (hn₂qr₂ : Nat.Coprime n₂ (q * r₂))
    (hn₁n₂ : Nat.Coprime n₁ n₂)
    (hk : (n₂ : ℤ) - (n₁ : ℤ) = k * (q : ℤ)) :
    SwitchSqrt.eC (
      ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
      ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ)) =
    SwitchSqrt.eC (
      (-((a : ℝ) * (h : ℝ) * (k : ℝ)) *
        ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) *
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) := by
  have : NeZero r₂ := ⟨by omega⟩
  have : NeZero (n₁ * r₂) := ⟨by positivity⟩
  rw [bezout_dispersion_phase_step hq hr₁ hr₂ hn₁ hr₁r₂ hr₂q hn₁qr₁]
  congr 1
  set u : ℕ := (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val
  set v : ℕ := (((q * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  set w : ℕ := (((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  have hcore := bezout_dispersion_zmod_core hq hr₁ hr₂ hn₁ hn₂ hr₁r₂ hr₂q hn₁qr₁ hn₂qr₂
  have hcop_q : Nat.Coprime q (n₁ * r₂) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨(hn₁qr₁.coprime_dvd_right (dvd_mul_right q r₁)).symm, hr₂q.symm⟩
  have hcop_nr : Nat.Coprime (n₂ * r₁) (n₁ * r₂) := by
    have hn₂r₂ : Nat.Coprime n₂ r₂ := hn₂qr₂.coprime_dvd_right (dvd_mul_left r₂ q)
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hn₁n₂.symm, hn₂r₂⟩, ⟨(hn₁qr₁.coprime_dvd_right (dvd_mul_left r₁ q)).symm, hr₁r₂⟩⟩
  have hq_unit : IsUnit ((q : ZMod (n₁ * r₂))) := (ZMod.isUnit_iff_coprime q (n₁ * r₂)).mpr hcop_q
  have hw_mod : ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂)) = 1 := by
    have hunit : IsUnit (((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))) :=
      (ZMod.isUnit_iff_coprime (n₂ * r₁) (n₁ * r₂)).mpr hcop_nr
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hk_neg : (n₁ : ℤ) - (n₂ : ℤ) = (-k) * (q : ℤ) := by linarith
  have hcore_q : ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
      ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) * (q : ZMod (n₁ * r₂)) =
      ((-k : ℤ) : ZMod (n₁ * r₂)) * (q : ZMod (n₁ * r₂)) := by
    have hL : ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
        ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) * (q : ZMod (n₁ * r₂)) =
        ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
          ((n₂ * q * r₁ : ℕ) : ZMod (n₁ * r₂)) := by push_cast; ring
    have hR : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod (n₁ * r₂)) =
        ((-k : ℤ) : ZMod (n₁ * r₂)) * (q : ZMod (n₁ * r₂)) := by
      rw [hk_neg]; push_cast; ring
    rw [hL, hcore, hR]
  have hcancel_q : ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
      ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) = ((-k : ℤ) : ZMod (n₁ * r₂)) :=
    hq_unit.mul_right_cancel hcore_q
  have hcong : ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) =
      ((-k : ℤ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂)) := by
    calc ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂))
        = ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
            (((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂))) := by rw [hw_mod, mul_one]
      _ = (((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ZMod (n₁ * r₂)) *
            ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))) * (w : ZMod (n₁ * r₂)) := by ring
      _ = ((-k : ℤ) : ZMod (n₁ * r₂)) * (w : ZMod (n₁ * r₂)) := by rw [hcancel_q]
  have hdvd : ((n₁ * r₂ : ℕ) : ℤ) ∣
      a * h * (((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - (-(a * h * k)) * (w : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (((((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - (-k) * (w : ℤ) : ℤ) : ZMod (n₁ * r₂)) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hcong, sub_self]
    have h2 : a * h * (((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - (-(a * h * k)) * (w : ℤ) =
        a * h * ((((n₁ * u : ℕ) : ℤ) - (v : ℤ)) - (-k) * (w : ℤ)) := by ring
    rw [h2, Int.cast_mul, h1, mul_zero]
  obtain ⟨m, hm⟩ := hdvd
  refine SwitchSqrt.eC_eq_of_int_sub (k := m) ?_
  have hden_ne : ((n₁ * r₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hmR : ((a : ℝ) * (h : ℝ) * ((((n₁ * u : ℕ) : ℤ) - (v : ℤ) : ℤ) : ℝ)) -
      (-((a : ℝ) * (h : ℝ) * (k : ℝ)) * (w : ℝ)) = ((n₁ * r₂ : ℕ) : ℝ) * (m : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at this ⊢
    linarith
  rw [← sub_div, hmR, mul_div_cancel_left₀ _ hden_ne]






noncomputable def bumpHatExpCut (s U u : ℝ) : ℂ :=
  SwitchSqrt.bumpHat (s * Real.exp u) *
    ((SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2) : ℝ) : ℂ)

private lemma bumpHat_weighted_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧
      (∀ t : ℝ, ‖SwitchSqrt.bumpHat t‖ ≤ M) ∧
      (∀ t : ℝ, |t| * ‖deriv SwitchSqrt.bumpHat t‖ ≤ M) ∧
      (∀ t : ℝ, |t| ^ 2 * ‖deriv (deriv SwitchSqrt.bumpHat) t‖ ≤ M) := by
  obtain ⟨C₀, hC₀, h0⟩ := SwitchSqrt.bumpHatSchwartz.decay 0 0
  obtain ⟨C₁, hC₁, h1⟩ := SwitchSqrt.bumpHatSchwartz.decay 1 1
  obtain ⟨C₂, hC₂, h2⟩ := SwitchSqrt.bumpHatSchwartz.decay 2 2
  refine ⟨max 1 (max C₀ (max C₁ C₂)), by positivity, ?_, ?_, ?_⟩
  · intro t
    have ht := h0 t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at ht
    exact ht.trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro t
    have ht := h1 t
    simp only [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_one] at ht
    exact ht.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · intro t
    have ht := h2 t
    simp only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_succ] at ht
    exact ht.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma bumpHat_exp_c2_bounds :
    ∃ M_h : ℝ, 0 < M_h ∧
      ∀ s : ℝ,
        ContDiff ℝ 2 (fun u : ℝ => SwitchSqrt.bumpHat (s * Real.exp u)) ∧
        (∀ u : ℝ, ‖SwitchSqrt.bumpHat (s * Real.exp u)‖ ≤ M_h) ∧
        (∀ u : ℝ, ‖deriv (fun u : ℝ => SwitchSqrt.bumpHat (s * Real.exp u)) u‖ ≤ M_h) ∧
        (∀ u : ℝ, ‖deriv (deriv (fun u : ℝ => SwitchSqrt.bumpHat (s * Real.exp u))) u‖ ≤ 2 * M_h) := by
  obtain ⟨M_h, hMh, hbh0, hbh1, hbh2⟩ := bumpHat_weighted_deriv_bounds
  obtain ⟨_, _, hbh_cd, _, _, _⟩ := SwitchSqrt.bumpHat_deriv_bounds
  have hbh_d1 : ∀ t : ℝ, HasDerivAt SwitchSqrt.bumpHat (deriv SwitchSqrt.bumpHat t) t := fun t =>
    (hbh_cd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hbh_cd1 : ContDiff ℝ 1 (deriv SwitchSqrt.bumpHat) := hbh_cd.deriv' (n := 1)
  have hbh_d2 : ∀ t : ℝ, HasDerivAt (deriv SwitchSqrt.bumpHat)
      (deriv (deriv SwitchSqrt.bumpHat) t) t := fun t =>
    (hbh_cd1.differentiable (by decide)).differentiableAt.hasDerivAt
  refine ⟨M_h, hMh, fun s => ?_⟩
  let f : ℝ → ℂ := fun u => SwitchSqrt.bumpHat (s * Real.exp u)
  have hf_cd : ContDiff ℝ 2 f :=
    hbh_cd.comp (contDiff_const.mul (Real.contDiff_exp.of_le le_top))
  have hf_d1 : ∀ u : ℝ, HasDerivAt f
      (((s * Real.exp u : ℝ) : ℂ) * deriv SwitchSqrt.bumpHat (s * Real.exp u)) u := fun u =>
    ((hbh_d1 (s * Real.exp u)).scomp u ((Real.hasDerivAt_exp u).const_mul s)).congr_deriv Complex.real_smul
  have hf_deriv_eq : deriv f = fun u : ℝ =>
      ((s * Real.exp u : ℝ) : ℂ) * deriv SwitchSqrt.bumpHat (s * Real.exp u) :=
    funext fun u => (hf_d1 u).deriv
  have hf_d2 : ∀ u : ℝ, HasDerivAt (deriv f)
      (((s * Real.exp u : ℝ) : ℂ) * deriv SwitchSqrt.bumpHat (s * Real.exp u) +
        ((s * Real.exp u : ℝ) : ℂ) *
          (((s * Real.exp u : ℝ) : ℂ) * deriv (deriv SwitchSqrt.bumpHat) (s * Real.exp u))) u := by
    intro u
    rw [hf_deriv_eq]
    have h1 : HasDerivAt (fun x : ℝ => ((s * Real.exp x : ℝ) : ℂ)) ((s * Real.exp u : ℝ) : ℂ) u :=
      ((Real.hasDerivAt_exp u).const_mul s).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => deriv SwitchSqrt.bumpHat (s * Real.exp x))
        (((s * Real.exp u : ℝ) : ℂ) * deriv (deriv SwitchSqrt.bumpHat) (s * Real.exp u)) u := by
      have h2' := ((hbh_d2 (s * Real.exp u)).scomp u ((Real.hasDerivAt_exp u).const_mul s)).congr_deriv
        Complex.real_smul
      exact h2'
    exact h1.mul h2
  refine ⟨hf_cd, fun u => hbh0 _, fun u => ?_, fun u => ?_⟩
  · rw [hf_deriv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbh1 _
  · rw [(hf_d2 u).deriv]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖((s * Real.exp u : ℝ) : ℂ) * deriv SwitchSqrt.bumpHat (s * Real.exp u)‖ ≤ M_h := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbh1 _
    have ht2 : ‖((s * Real.exp u : ℝ) : ℂ) *
        (((s * Real.exp u : ℝ) : ℂ) * deriv (deriv SwitchSqrt.bumpHat) (s * Real.exp u))‖ ≤ M_h := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← sq]; exact hbh2 _
    linarith

private lemma bumpFun_cut_real_c2_bounds :
    ∃ M_b : ℝ, 0 < M_b ∧
      ∀ U : ℝ, 1 ≤ U →
        ContDiff ℝ 2 (fun u : ℝ => SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2)) ∧
        (∀ u : ℝ, |deriv (fun u : ℝ => SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2)) u| ≤ M_b) ∧
        (∀ u : ℝ, |deriv (deriv (fun u : ℝ => SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2))) u| ≤ M_b) := by
  obtain ⟨M_b, hMb, hbf_cd, hbf1, hbf2⟩ := SwitchSqrt.bumpFun_deriv_bounds
  have hbf_d1 : ∀ t : ℝ, HasDerivAt SwitchSqrt.bumpFun (deriv SwitchSqrt.bumpFun t) t := fun t =>
    (hbf_cd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hbf_cd1 : ContDiff ℝ 1 (deriv SwitchSqrt.bumpFun) := hbf_cd.deriv' (n := 1)
  have hbf_d2 : ∀ t : ℝ, HasDerivAt (deriv SwitchSqrt.bumpFun)
      (deriv (deriv SwitchSqrt.bumpFun) t) t := fun t =>
    (hbf_cd1.differentiable (by decide)).differentiableAt.hasDerivAt
  refine ⟨M_b, hMb, fun U hU => ?_⟩
  let g : ℝ → ℝ := fun u => u / (2 * U) + 3 / 2
  have hg_cd : ContDiff ℝ 2 g := (contDiff_id.div_const (2 * U)).add contDiff_const
  have hwR_cd : ContDiff ℝ 2 (fun u : ℝ => SwitchSqrt.bumpFun (g u)) := hbf_cd.comp hg_cd
  have hg_d : ∀ u : ℝ, HasDerivAt g (1 / (2 * U)) u := fun u =>
    ((hasDerivAt_id u).div_const (2 * U)).add_const ((3 : ℝ) / 2)
  have hd1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => SwitchSqrt.bumpFun (g x))
      (deriv SwitchSqrt.bumpFun (g u) * (1 / (2 * U))) u := fun u =>
    (hbf_d1 (g u)).comp u (hg_d u)
  have hd1_eq : deriv (fun x : ℝ => SwitchSqrt.bumpFun (g x)) =
      fun u => deriv SwitchSqrt.bumpFun (g u) * (1 / (2 * U)) :=
    funext fun u => (hd1 u).deriv
  have hd2 : ∀ u : ℝ, HasDerivAt (deriv (fun x : ℝ => SwitchSqrt.bumpFun (g x)))
      (deriv (deriv SwitchSqrt.bumpFun) (g u) * (1 / (2 * U)) * (1 / (2 * U))) u := by
    intro u; rw [hd1_eq]
    exact ((hbf_d2 (g u)).comp u (hg_d u)).mul_const (1 / (2 * U))
  have hinv_pos : 0 < 1 / (2 * U) := by positivity
  have hinv_le1 : 1 / (2 * U) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨hwR_cd, fun u => ?_, fun u => ?_⟩
  · rw [hd1_eq, abs_mul, abs_of_pos hinv_pos]
    exact (mul_le_mul (hbf1 _) hinv_le1 hinv_pos.le hMb.le).trans_eq (mul_one _)
  · rw [(hd2 u).deriv, abs_mul, abs_mul, abs_of_pos hinv_pos]
    have hsq : (1 / (2 * U)) * (1 / (2 * U)) ≤ 1 := by nlinarith
    calc |deriv (deriv SwitchSqrt.bumpFun) (g u)| * (1 / (2 * U)) * (1 / (2 * U))
        = |deriv (deriv SwitchSqrt.bumpFun) (g u)| * ((1 / (2 * U)) * (1 / (2 * U))) := by ring
      _ ≤ M_b * 1 := mul_le_mul (hbf2 _) hsq (by positivity) hMb.le
      _ = M_b := mul_one _

private lemma deriv_ofReal_comp_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun u : ℝ => ((f u : ℝ) : ℂ)) = fun u : ℝ => ((deriv f u : ℝ) : ℂ) :=
  funext fun u => (hf u).hasDerivAt.ofReal_comp.deriv

private lemma bumpFun_cut_c2_bounds :
    ∃ M_b : ℝ, 0 < M_b ∧
      ∀ U : ℝ, 1 ≤ U →
        ContDiff ℝ 2 (fun u : ℝ => ((SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2) : ℝ) : ℂ)) ∧
        (∀ u : ℝ, ‖((SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2) : ℝ) : ℂ)‖ ≤ 1) ∧
        (∀ u : ℝ, ‖deriv (fun u : ℝ => ((SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2) : ℝ) : ℂ)) u‖ ≤ M_b) ∧
        (∀ u : ℝ, ‖deriv (deriv (fun u : ℝ => ((SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2) : ℝ) : ℂ))) u‖ ≤ M_b) := by
  obtain ⟨M_b, hMb, hR⟩ := bumpFun_cut_real_c2_bounds
  refine ⟨M_b, hMb, fun U hU => ?_⟩
  obtain ⟨hcdR, hd1R, hd2R⟩ := hR U hU
  let wR : ℝ → ℝ := fun u => SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2)
  have hw_cd : ContDiff ℝ 2 (fun u : ℝ => ((wR u : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp hcdR
  have hdiff1 : Differentiable ℝ wR := hcdR.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (deriv wR) := (hcdR.deriv' (n := 1)).differentiable (by decide)
  have heq1 : deriv (fun u : ℝ => ((wR u : ℝ) : ℂ)) = fun u : ℝ => ((deriv wR u : ℝ) : ℂ) :=
    deriv_ofReal_comp_eq hdiff1
  have heq2 : deriv (deriv (fun u : ℝ => ((wR u : ℝ) : ℂ))) =
      fun u : ℝ => ((deriv (deriv wR) u : ℝ) : ℂ) := by
    rw [heq1]; exact deriv_ofReal_comp_eq hdiff2
  refine ⟨hw_cd, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    exact SwitchSqrt.bumpFun_le_one _
  · rw [heq1, Complex.norm_real, Real.norm_eq_abs]; exact hd1R u
  · rw [heq2, Complex.norm_real, Real.norm_eq_abs]; exact hd2R u

private lemma bumpHatExpCut_c2_bounds :
    ∃ M₀ M₂ : ℝ, 0 < M₀ ∧ 0 < M₂ ∧
      ∀ (s U : ℝ), |s| = 1 → 1 ≤ U →
        ContDiff ℝ 2 (bumpHatExpCut s U) ∧
        (∀ u : ℝ, ‖bumpHatExpCut s U u‖ ≤ M₀) ∧
        (∀ u : ℝ, ‖deriv (deriv (bumpHatExpCut s U)) u‖ ≤ M₂) := by
  obtain ⟨M_h, hMh, hf_all⟩ := bumpHat_exp_c2_bounds
  obtain ⟨M_b, hMb, hw_all⟩ := bumpFun_cut_c2_bounds
  refine ⟨M_h, 2 * M_h + 2 * M_h * M_b + M_h * M_b, hMh, by positivity, ?_⟩
  intro s U _hs hU
  let f : ℝ → ℂ := fun u => SwitchSqrt.bumpHat (s * Real.exp u)
  let w : ℝ → ℂ := fun u => ((SwitchSqrt.bumpFun (u / (2 * U) + 3 / 2) : ℝ) : ℂ)
  obtain ⟨hf_cd, hf0, hf1, hf2⟩ := hf_all s
  obtain ⟨hw_cd, hw0, hw1, hw2⟩ := hw_all U hU
  have hG_cd : ContDiff ℝ 2 (bumpHatExpCut s U) := hf_cd.mul hw_cd
  have hfd_at : ∀ u : ℝ, HasDerivAt f (deriv f u) u := fun u =>
    (hf_cd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hwd_at : ∀ u : ℝ, HasDerivAt w (deriv w u) u := fun u =>
    (hw_cd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hfd2_at : ∀ u : ℝ, HasDerivAt (deriv f) (deriv (deriv f) u) u := fun u =>
    ((hf_cd.deriv' (n := 1)).differentiable (by decide)).differentiableAt.hasDerivAt
  have hwd2_at : ∀ u : ℝ, HasDerivAt (deriv w) (deriv (deriv w) u) u := fun u =>
    ((hw_cd.deriv' (n := 1)).differentiable (by decide)).differentiableAt.hasDerivAt
  have hG_deriv_eq : deriv (bumpHatExpCut s U) = fun u => deriv f u * w u + f u * deriv w u :=
    funext fun u => ((hfd_at u).mul (hwd_at u)).deriv
  have hG_d2 : ∀ u : ℝ, HasDerivAt (deriv (bumpHatExpCut s U))
      (deriv (deriv f) u * w u + deriv f u * deriv w u +
        (deriv f u * deriv w u + f u * deriv (deriv w) u)) u := by
    intro u; rw [hG_deriv_eq]
    exact ((hfd2_at u).mul (hwd_at u)).add ((hfd_at u).mul (hwd2_at u))
  refine ⟨hG_cd, fun u => ?_, fun u => ?_⟩
  · dsimp only [bumpHatExpCut]
    rw [norm_mul]
    exact (mul_le_mul (hf0 u) (hw0 u) (norm_nonneg _) hMh.le).trans_eq (mul_one _)
  · rw [(hG_d2 u).deriv]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
    have t1 : ‖deriv (deriv f) u * w u‖ ≤ 2 * M_h := by
      rw [norm_mul]; exact (mul_le_mul (hf2 u) (hw0 u) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have t2 : ‖deriv f u * deriv w u‖ ≤ M_h * M_b := by
      rw [norm_mul]; exact mul_le_mul (hf1 u) (hw1 u) (norm_nonneg _) hMh.le
    have t3 : ‖f u * deriv (deriv w) u‖ ≤ M_h * M_b := by
      rw [norm_mul]; exact mul_le_mul (hf0 u) (hw2 u) (norm_nonneg _) hMh.le
    linarith





theorem bumpHat_exp_fourier_separation :
    ∃ C_ft : ℝ, 0 < C_ft ∧
      ∀ (s U : ℝ), |s| = 1 → 1 ≤ U →
        Integrable (𝓕 (bumpHatExpCut s U)) ∧
        (∫ ξ : ℝ, ‖𝓕 (bumpHatExpCut s U) ξ‖) ≤ C_ft * U ∧
        (∀ u : ℝ, |u| ≤ U →
          SwitchSqrt.bumpHat (s * Real.exp u) =
            ∫ ξ : ℝ, 𝓕 (bumpHatExpCut s U) ξ * SwitchSqrt.eC (ξ * u)) := by
  obtain ⟨M₀, M₂, hM₀, hM₂, hbd⟩ := bumpHatExpCut_c2_bounds
  refine ⟨4 * (6 * M₀ + 6 * M₂), by positivity, ?_⟩
  intro s U hs hU
  let G := bumpHatExpCut s U
  obtain ⟨hG_cd, hG0, hG2⟩ := hbd s U hs hU
  have hG_cont : Continuous G := hG_cd.continuous
  have hG_zero_le : ∀ {u : ℝ}, u ≤ -2 * U → G u = 0 := by
    intro u hu
    dsimp only [G, bumpHatExpCut]
    have harg : u / (2 * U) + 3 / 2 ≤ 1 / 2 := by
      have : u / (2 * U) ≤ -1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * U)).mpr (by linarith)
      linarith
    rw [SwitchSqrt.bumpFun_eq_zero_of_le harg]; simp
  have hG_zero_ge : ∀ {u : ℝ}, 2 * U ≤ u → G u = 0 := by
    intro u hu
    dsimp only [G, bumpHatExpCut]
    have harg : 5 / 2 ≤ u / (2 * U) + 3 / 2 := by
      have : 1 ≤ u / (2 * U) := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * U)).mpr (by linarith)
      linarith
    rw [SwitchSqrt.bumpFun_eq_zero_of_ge harg]; simp
  have hG_supp : ∀ u : ℝ, u ∉ Set.Icc (-3 * U) (3 * U) → G u = 0 := by
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hlt | hgt
    · exact hG_zero_le (by linarith)
    · exact hG_zero_ge (by linarith)
  have hG_cs : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun u hu => by
      by_contra hnot; exact hu (hG_supp u hnot))
  have hG_int : Integrable G := hG_cont.integrable_of_hasCompactSupport hG_cs
  have hGhat_int : ∀ ξ : ℝ, 𝓕 G ξ = ∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * G u := by
    intro ξ
    rw [SwitchSqrt.fourier_real_eq_eC, intervalIntegral.integral_of_le (by linarith : -3 * U ≤ 3 * U)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-3 * U) (3 * U))]
    intro u hu
    have hnot : u ∉ Set.Icc (-3 * U) (3 * U) ∨ u = -3 * U := by
      simp only [Set.mem_Ioc, Set.mem_Icc] at hu ⊢
      by_cases h0 : u = -3 * U
      · right; exact h0
      · left; intro ⟨h1, h2⟩; exact hu ⟨lt_of_le_of_ne h1 (Ne.symm h0), h2⟩
    rcases hnot with hnot | rfl
    · rw [hG_supp u hnot, mul_zero]
    · rw [hG_zero_le (by linarith), mul_zero]
  have hbd_small : ∀ ξ : ℝ, ‖𝓕 G ξ‖ ≤ 6 * M₀ * U := by
    intro ξ
    rw [hGhat_int ξ]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -3 * U) (b := 3 * U)
      (C := M₀) (f := fun u => SwitchSqrt.eC (-(u * ξ)) * G u) (fun u _ => by
        rw [norm_mul, SwitchSqrt.norm_eC, one_mul]; exact hG0 u)
    have habs : |3 * U - -3 * U| = 6 * U := by
      rw [show 3 * U - -3 * U = 6 * U by ring, abs_of_pos (by positivity)]
    rw [habs] at hle
    exact hle.trans_eq (by ring)
  have hbd_large : ∀ ξ : ℝ, ξ ≠ 0 → ‖𝓕 G ξ‖ ≤ 6 * M₂ * U / ξ ^ 2 := by
    intro ξ hξ
    rw [hGhat_int ξ]
    let c : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hξ
    have hev_deriv : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => (1 / c) * SwitchSqrt.eC (-(x * ξ))) (SwitchSqrt.eC (-(u * ξ))) u := by
      intro u
      have hr : HasDerivAt (fun x : ℝ => 2 * Real.pi * (-(x * ξ))) (-2 * Real.pi * ξ) u := by
        have h1 : HasDerivAt (fun x : ℝ => -(x * ξ)) (-ξ) u := by
          simpa using ((hasDerivAt_id u).mul_const ξ).fun_neg
        exact (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
      have harg : HasDerivAt (fun x : ℝ => ((2 * Real.pi * (-(x * ξ)) : ℝ) : ℂ) * Complex.I) c u :=
        hr.ofReal_comp.mul_const Complex.I
      have hexp := harg.cexp.const_mul (1 / c)
      refine hexp.congr_deriv ?_
      unfold SwitchSqrt.eC
      field_simp [hc_ne]
    have hGL : G (-3 * U) = 0 := hG_zero_le (by linarith)
    have hGR : G (3 * U) = 0 := hG_zero_ge (by linarith)
    have hdGL : deriv G (-3 * U) = 0 := by
      have hev : G =ᶠ[nhds (-3 * U)] (fun _ => (0 : ℂ)) := by
        filter_upwards [Iio_mem_nhds (by linarith : -3 * U < -2 * U)] with u hu
        exact hG_zero_le (Set.mem_Iio.mp hu).le
      rw [hev.deriv_eq]; simp
    have hdGR : deriv G (3 * U) = 0 := by
      have hev : G =ᶠ[nhds (3 * U)] (fun _ => (0 : ℂ)) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 2 * U < 3 * U)] with u hu
        exact hG_zero_ge (Set.mem_Ioi.mp hu).le
      rw [hev.deriv_eq]; simp
    have hG_d1 : ∀ x ∈ Set.uIcc (-3 * U) (3 * U), HasDerivAt G (deriv G x) x := fun x _ =>
      (hG_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hG_cd1 : ContDiff ℝ 1 (deriv G) := hG_cd.deriv' (n := 1)
    have hG_d2 : ∀ x ∈ Set.uIcc (-3 * U) (3 * U), HasDerivAt (deriv G) (deriv (deriv G) x) x := fun x _ =>
      (hG_cd1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd1_cont : Continuous (deriv G) := hG_cd1.continuous
    have hd2_cont : Continuous (deriv (deriv G)) := (hG_cd1.deriv' (n := 0)).continuous
    have heC_cont : Continuous (fun u : ℝ => SwitchSqrt.eC (-(u * ξ))) := by
      unfold SwitchSqrt.eC; fun_prop
    have hibp1 : (∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * G u) =
        -(1 / c) * ∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv G u := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := G) (u' := deriv G)
        (v := fun x => (1 / c) * SwitchSqrt.eC (-(x * ξ))) (v' := fun x => SwitchSqrt.eC (-(x * ξ)))
        hG_d1 (fun x _ => hev_deriv x)
        (hd1_cont.intervalIntegrable _ _) (heC_cont.intervalIntegrable _ _)
      rw [hGR, hGL, zero_mul, zero_mul, sub_zero, zero_sub] at h1
      have hcomm : (∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * G u) =
          ∫ u in (-3 * U)..(3 * U), G u * SwitchSqrt.eC (-(u * ξ)) := by
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hcomm, h1]
      have hpull : (∫ u in (-3 * U)..(3 * U), deriv G u * ((1 / c) * SwitchSqrt.eC (-(u * ξ)))) =
          (1 / c) * ∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv G u := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hpull]; ring
    have hibp2 : (∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv G u) =
        -(1 / c) * ∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv (deriv G) u := by
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := deriv G) (u' := deriv (deriv G))
        (v := fun x => (1 / c) * SwitchSqrt.eC (-(x * ξ))) (v' := fun x => SwitchSqrt.eC (-(x * ξ)))
        hG_d2 (fun x _ => hev_deriv x)
        (hd2_cont.intervalIntegrable _ _) (heC_cont.intervalIntegrable _ _)
      rw [hdGR, hdGL, zero_mul, zero_mul, sub_zero, zero_sub] at h2
      have hcomm : (∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv G u) =
          ∫ u in (-3 * U)..(3 * U), deriv G u * SwitchSqrt.eC (-(u * ξ)) := by
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hcomm, h2]
      have hpull : (∫ u in (-3 * U)..(3 * U),
          deriv (deriv G) u * ((1 / c) * SwitchSqrt.eC (-(u * ξ)))) =
          (1 / c) * ∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv (deriv G) u := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hpull]; ring
    rw [hibp1, hibp2, norm_mul, norm_mul, norm_neg]
    have hcnorm : ‖(1 : ℂ) / c‖ = 1 / (2 * Real.pi * |ξ|) := by
      rw [one_div, norm_inv, one_div]
      dsimp only [c]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    rw [hcnorm]
    have hint_le : ‖∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv (deriv G) u‖ ≤
        6 * M₂ * U := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -3 * U) (b := 3 * U)
        (C := M₂) (f := fun u => SwitchSqrt.eC (-(u * ξ)) * deriv (deriv G) u)
        (fun u _ => by rw [norm_mul, SwitchSqrt.norm_eC, one_mul]; exact hG2 u)
      have habs : |3 * U - -3 * U| = 6 * U := by
        rw [show 3 * U - -3 * U = 6 * U by ring, abs_of_pos (by positivity)]
      rw [habs] at hle
      exact hle.trans_eq (by ring)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by have := Real.pi_gt_three; nlinarith
    calc (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) *
            ‖∫ u in (-3 * U)..(3 * U), SwitchSqrt.eC (-(u * ξ)) * deriv (deriv G) u‖)
        ≤ (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) * (6 * M₂ * U)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      _ = 6 * M₂ * U / (4 * Real.pi ^ 2 * ξ ^ 2) := by
          rw [← sq_abs ξ]
          field_simp [Real.pi_pos.ne', (abs_pos.mpr hξ).ne']
          ring
      _ ≤ 6 * M₂ * U / (1 * ξ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hpi (sq_nonneg ξ))
      _ = 6 * M₂ * U / ξ ^ 2 := by rw [one_mul]
  have hpt_le : ∀ ξ : ℝ, ‖𝓕 G ξ‖ ≤ ((6 * M₀ + 6 * M₂) * U) * SwitchSqrt.fourierMajorant ξ := by
    intro ξ
    unfold SwitchSqrt.fourierMajorant
    split_ifs with h1
    · rw [mul_one]
      exact (hbd_small ξ).trans (by nlinarith)
    · have hne : ξ ≠ 0 := by intro hz; rw [hz, abs_zero] at h1; linarith
      calc ‖𝓕 G ξ‖ ≤ 6 * M₂ * U / ξ ^ 2 := hbd_large ξ hne
        _ = (6 * M₂ * U) * (1 / ξ ^ 2) := by ring
        _ ≤ ((6 * M₀ + 6 * M₂) * U) * (1 / ξ ^ 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hGhat_cont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hG_int
  obtain ⟨hmaj_int, hmaj_val⟩ := SwitchSqrt.fourierMajorant_integrable_and_integral
  have hGhat_integrable : Integrable (𝓕 G) :=
    (hmaj_int.const_mul ((6 * M₀ + 6 * M₂) * U)).mono'
      hGhat_cont.aestronglyMeasurable (Filter.Eventually.of_forall hpt_le)
  have hL1_le : (∫ ξ : ℝ, ‖𝓕 G ξ‖) ≤ (4 * (6 * M₀ + 6 * M₂)) * U := by
    calc (∫ ξ : ℝ, ‖𝓕 G ξ‖)
        ≤ ∫ ξ : ℝ, ((6 * M₀ + 6 * M₂) * U) * SwitchSqrt.fourierMajorant ξ :=
          integral_mono hGhat_integrable.norm (hmaj_int.const_mul _) hpt_le
      _ = ((6 * M₀ + 6 * M₂) * U) * ∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ :=
          integral_const_mul _ _
      _ = ((6 * M₀ + 6 * M₂) * U) * 4 := by rw [hmaj_val]
      _ = (4 * (6 * M₀ + 6 * M₂)) * U := by ring
  refine ⟨hGhat_integrable, hL1_le, ?_⟩
  intro u hu
  have hG_eq : G u = SwitchSqrt.bumpHat (s * Real.exp u) := by
    dsimp only [G, bumpHatExpCut]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hu
    have h1 : 1 ≤ u / (2 * U) + 3 / 2 := by
      have : -(1 : ℝ) / 2 ≤ u / (2 * U) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * U)).mpr (by linarith)
      linarith
    have h2 : u / (2 * U) + 3 / 2 ≤ 2 := by
      have : u / (2 * U) ≤ 1 / 2 :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * U)).mpr (by linarith)
      linarith
    rw [SwitchSqrt.bumpFun_eq_one h1 h2]; simp
  rw [← hG_eq]
  have hinv := hG_cont.fourierInv_fourier_eq hG_int hGhat_integrable
  have hval := congrFun hinv u
  change G u = _
  rw [← hval, SwitchSqrt.fourierInv_real_eq_eC]
  apply integral_congr_ae
  filter_upwards with ξ
  ring




private lemma abs_log_dispersionE2_arg_le
    {x Q R M : ℝ} {q r₁ r₂ : ℕ} {h : ℤ}
    (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hM : 1 ≤ M)
    (hQx : Q ≤ x) (hRx : R ≤ x) (hMx : M ≤ x)
    (hq_lo : Q / 2 < (q : ℝ)) (hq_hi : (q : ℝ) ≤ 3 * Q + 1)
    (hr₁_lo : R < (r₁ : ℝ)) (hr₁_hi : (r₁ : ℝ) ≤ 2 * R)
    (hr₂_lo : R < (r₂ : ℝ)) (hr₂_hi : (r₂ : ℝ) ≤ 2 * R)
    (hh_lo : (1 : ℝ) ≤ |(h : ℝ)|) (hh_hi : |(h : ℝ)| ≤ x ^ 4) :
    |Real.log (|(h : ℝ)| * M / ((q * r₁ * r₂ : ℕ) : ℝ))| ≤ 6 * Real.log x + 1 := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by linarith
  have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < ((q * r₁ * r₂ : ℕ) : ℝ) := by push_cast; positivity
  rw [abs_le]
  constructor
  · have hq_ub : (q : ℝ) ≤ 4 * x := by linarith
    have hr₁_ub : (r₁ : ℝ) ≤ 2 * x := by linarith
    have hr₂_ub : (r₂ : ℝ) ≤ 2 * x := by linarith
    have hden_ub : ((q * r₁ * r₂ : ℕ) : ℝ) ≤ x ^ 4 := by
      push_cast
      calc (q : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)
          ≤ (4 * x) * (2 * x) * (2 * x) := by
            have h1 := mul_le_mul hq_ub hr₁_ub hr₁_pos.le (by positivity)
            exact mul_le_mul h1 hr₂_ub hr₂_pos.le (by positivity)
        _ = 16 * x ^ 3 := by ring
        _ ≤ x * x ^ 3 := by nlinarith [pow_nonneg hx_pos.le 3]
        _ = x ^ 4 := by ring
    have hratio_ge : (x ^ 4)⁻¹ ≤ |(h : ℝ)| * M / ((q * r₁ * r₂ : ℕ) : ℝ) := by
      rw [inv_eq_one_div]
      calc (1 : ℝ) / x ^ 4
          ≤ 1 / ((q * r₁ * r₂ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hden_pos hden_ub
        _ ≤ (|(h : ℝ)| * M) / ((q * r₁ * r₂ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
    have hlog_ge : -(4 * Real.log x) ≤ Real.log (|(h : ℝ)| * M / ((q * r₁ * r₂ : ℕ) : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hratio_ge
      rw [Real.log_inv, Real.log_pow] at h1
      simpa using h1
    linarith
  · have hden_lb : (1 : ℝ) / 16 ≤ ((q * r₁ * r₂ : ℕ) : ℝ) := by
      push_cast
      have h1 : (1 : ℝ) / 4 ≤ (q : ℝ) := by linarith
      have h2 : (1 : ℝ) / 2 ≤ (r₁ : ℝ) := by linarith
      have h3 : (1 : ℝ) / 2 ≤ (r₂ : ℝ) := by linarith
      have h12 : (1 : ℝ) / 8 ≤ (q : ℝ) * (r₁ : ℝ) := by nlinarith
      nlinarith
    have hratio_le : |(h : ℝ)| * M / ((q * r₁ * r₂ : ℕ) : ℝ) ≤ x ^ 6 := by
      calc |(h : ℝ)| * M / ((q * r₁ * r₂ : ℕ) : ℝ)
          ≤ (x ^ 4 * x) / ((1 : ℝ) / 16) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hh_hi hMx (by positivity) (by positivity))
              (by norm_num) hden_lb
        _ = 16 * x ^ 5 := by ring
        _ ≤ x * x ^ 5 := by nlinarith [pow_nonneg hx_pos.le 5]
        _ = x ^ 6 := by ring
    have hlog_le : Real.log (|(h : ℝ)| * M / ((q * r₁ * r₂ : ℕ) : ℝ)) ≤ 6 * Real.log x := by
      have h1 := Real.log_le_log (by positivity) hratio_le
      rw [Real.log_pow] at h1
      simpa using h1
    linarith



private lemma sum_Icc_erase_zero_split (H₂ : ℕ) (g : ℤ → ℂ) :
    ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0, g h =
      (∑ h ∈ Finset.Icc 1 H₂, g ((1 : ℤ) * (h : ℤ))) +
      (∑ h ∈ Finset.Icc 1 H₂, g ((-1 : ℤ) * (h : ℤ))) := by
  let Spos : Finset ℤ := (Finset.Icc 1 H₂).image (fun h : ℕ => (h : ℤ))
  let Sneg : Finset ℤ := (Finset.Icc 1 H₂).image (fun h : ℕ => -(h : ℤ))
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨n₂, hn₂, hEq⟩ := Finset.mem_image.mp hz2
    have h1 := (Finset.mem_Icc.mp hn₁).1
    have h2 := (Finset.mem_Icc.mp hn₂).1
    omega
  have heq_set : (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0 = Spos ∪ Sneg := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Spos, Sneg]
    constructor
    · intro ⟨hz0, hlo, hhi⟩
      by_cases hpos : 0 < z
      · left; refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
      · right; refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
  rw [heq_set, Finset.sum_union hdisj]
  have h1 : ∑ z ∈ Spos, g z = ∑ h ∈ Finset.Icc 1 H₂, g ((1 : ℤ) * (h : ℤ)) := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    apply Finset.sum_congr rfl; intro h _; simp
  have h2 : ∑ z ∈ Sneg, g z = ∑ h ∈ Finset.Icc 1 H₂, g ((-1 : ℤ) * (h : ℤ)) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    apply Finset.sum_congr rfl; intro h _; simp
  rw [h1, h2]


private lemma integrable_mul_of_cont_bdd {g f : ℝ → ℂ} {M : ℝ}
    (hg : Integrable g) (hf_cont : Continuous f) (hf_bdd : ∀ ξ : ℝ, ‖f ξ‖ ≤ M) :
    Integrable (fun ξ => g ξ * f ξ) := by
  refine (hg.norm.mul_const (max 0 M)).mono'
    (hg.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hf_bdd ξ).trans (le_max_right _ _)) (norm_nonneg _)

private lemma continuous_eC_mul (c : ℝ) : Continuous (fun ξ : ℝ => SwitchSqrt.eC (ξ * c)) := by
  unfold SwitchSqrt.eC
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_id.mul continuous_const)))).mul continuous_const)

private lemma continuous_eC_neg_mul (c : ℝ) : Continuous (fun ξ : ℝ => SwitchSqrt.eC (-(ξ * c))) := by
  unfold SwitchSqrt.eC
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.mul continuous_const).neg)).mul continuous_const)

private lemma integrable_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun ξ : ℝ => ∑ i ∈ s, f i ξ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ ξ : ℝ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ : ℝ, f i ξ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ξ => ∑ i ∈ t, f i ξ) :=
      integrable_sum_finset t f hft
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hsum_int, ih hft]

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ξ : ℝ => ∑ i ∈ s, f i ξ) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))


private lemma eC_mul_log_ratio_split (ξ M : ℝ) {q r₁ r₂ h : ℕ}
    (hM : 0 < M) (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hh : 1 ≤ h) :
    SwitchSqrt.eC (ξ * Real.log ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ))) =
      SwitchSqrt.eC (ξ * Real.log M) *
      SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
      SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
      SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) *
      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hr₁0 : (r₁ : ℝ) ≠ 0 := by positivity
  have hr₂0 : (r₂ : ℝ) ≠ 0 := by positivity
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  have hM0 : M ≠ 0 := hM.ne'
  rw [← SwitchSqrt.eC_add, ← SwitchSqrt.eC_add, ← SwitchSqrt.eC_add, ← SwitchSqrt.eC_add]
  congr 1
  push_cast
  rw [Real.log_div (mul_ne_zero hh0 hM0) (mul_ne_zero (mul_ne_zero hq0 hr₁0) hr₂0),
    Real.log_mul hh0 hM0, Real.log_mul (mul_ne_zero hq0 hr₁0) hr₂0, Real.log_mul hq0 hr₁0]
  ring





private theorem dispersionE2_simplify_core :
    ∃ C_simp : ℝ, 0 < C_simp ∧
      ∀ (φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℝ)
        (a : ℤ) (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (B : ℝ),
        16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
        Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₂ : ℝ) ≤ x ^ 4 → 0 ≤ B →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        (∀ q r₁ r₂ n₁ n₂ : ℕ, ∀ h : ℤ,
          1 ≤ q → 1 ≤ r₁ → 1 ≤ r₂ → 1 ≤ n₁ → 1 ≤ n₂ →
          Nat.Coprime r₁ r₂ → Nat.Coprime r₂ q →
          Nat.Coprime n₁ (q * r₁) → Nat.Coprime n₂ (q * r₂) → Nat.Coprime n₁ n₂ →
          (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) →
          SwitchSqrt.eC (
            ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
            ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ)) =
          SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ))) →
        (∀ (ξ : ℝ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
          ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
            ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
              ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                  Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
                (lam q r₁ * starRingEnd ℂ (lam q r₂) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
                ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
                  ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                      (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Finset.Icc 1 H₂,
                      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                      SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))‖ ≤ B) →
        ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
          C_simp * (6 * Real.log x + 1) * B +
          (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
  obtain ⟨C_ft, hCft, hft⟩ := bumpHat_exp_fourier_separation
  refine ⟨2 * C_ft, by positivity, ?_⟩
  intro φ a x Q R M N Δ H₂ lam α B hx hQ hR hM hN hQx hRx hMx hNx hH₂ hB hlam hα hphase hB_unif
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set X_q : ℕ := ⌊3 * Q⌋₊ + 1
  set Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  set Rset₁ := (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs)
  set Rset₂ := fun q r₁ => (dyadicIoc R).filter (fun r₂ =>
      Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q)
  set Nset₁ := fun q r₁ => (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁))
  set Nset₂ := fun q r₂ n₁ => (dyadicIoc N).filter (fun n₂ =>
      Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
      (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  let S_main : ℂ :=
    ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
          α n₁ * starRingEnd ℂ (α n₂) *
          ∑ h ∈ Hset,
            SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
            SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h)

  have htaylor : ‖dispersionE2 a Q R M N Δ H₂ lam α - S_main‖ ≤
      (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
    have hdiff : dispersionE2 a Q R M N Δ H₂ lam α - S_main =
        ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
          ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
            ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Hset,
                SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1) := by
      unfold dispersionE2
      dsimp only [S_main]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro q hq
      rw [← mul_sub]; apply congrArg (fun z : ℂ => ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * z)
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r₁ hr₁
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r₂ hr₂
      rw [← mul_sub]
      apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) * z)
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n₁ hn₁
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n₂ hn₂
      rw [← mul_sub]
      apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro h _
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1; omega
      have hr₂1 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1; omega
      have hn₁1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1).1; omega
      have hn₂1 : 1 ≤ n₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1; omega
      have hr₂p := (Finset.mem_filter.mp hr₂).2
      have hn₁p := (Finset.mem_filter.mp hn₁).2
      have hn₂p := (Finset.mem_filter.mp hn₂).2
      rw [hphase q r₁ r₂ n₁ n₂ h hq1 hr₁1 hr₂1 hn₁1 hn₂1 hr₂p.2.1 hr₂p.2.2 hn₁p hn₂p.1 hn₂p.2.1 hn₂p.2.2.1]
      ring
    rw [hdiff]
    have hcard_Q : (Qset.card : ℝ) ≤ 7 * Q := by
      have h1 : Qset.card ≤ X_q := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have h2 : (X_q : ℝ) ≤ 3 * Q + 1 := by
        dsimp only [X_q]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q)]
      exact (Nat.cast_le.mpr h1).trans (by linarith)
    have hcard_R_dy : ((dyadicIoc R).card : ℝ) ≤ 2 * R := by
      unfold dyadicIoc; rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    have hcard_N_dy : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
      unfold dyadicIoc; rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    have hcard_H : (Hset.card : ℝ) ≤ 2 * (H₂ : ℝ) := by
      have hle : Hset.card ≤ 2 * H₂ := by
        have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ) := by
          rw [Finset.mem_Icc]; constructor <;> omega
        rw [Finset.card_erase_of_mem hmem0, Int.card_Icc]; omega
      exact_mod_cast hle
    refine (norm_sum_le _ _).trans ?_
    have hper_q : ∀ q ∈ Qset,
        ‖((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
          ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
            ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Hset,
                SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
        (256 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 2) := by
      intro q hq
      by_cases hql : Q / 2 < (q : ℝ)
      · have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
        refine (mul_le_mul_of_nonneg_right (SwitchSqrt.bumpFun_le_one _) (norm_nonneg _)).trans ?_
        rw [one_mul]
        refine (norm_sum_le _ _).trans ?_
        have hper_r1 : ∀ r₁ ∈ Rset₁,
            ‖∑ r₂ ∈ Rset₂ q r₁,
              (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
              ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Hset,
                  SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                  (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
            (128 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 3) := by
          intro r₁ hr₁
          have hr₁_dy := (Finset.mem_filter.mp hr₁).1
          have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁_dy).1; omega
          have hr₁_gt : R < (r₁ : ℝ) := by
            have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁_dy).1
            linarith [Nat.lt_floor_add_one R]
          refine (norm_sum_le _ _).trans ?_
          have hper_r2 : ∀ r₂ ∈ Rset₂ q r₁,
              ‖(lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
                ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
                  α n₁ * starRingEnd ℂ (α n₂) *
                  ∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                    SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                    (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
              (64 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 4) := by
            intro r₂ hr₂
            have hr₂_dy := (Finset.mem_filter.mp hr₂).1
            have hr₂1 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp hr₂_dy).1; omega
            have hr₂_gt : R < (r₂ : ℝ) := by
              have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₂_dy).1
              linarith [Nat.lt_floor_add_one R]
            have hqrr_lb : Q * R ^ 2 / 2 ≤ ((q * r₁ * r₂ : ℕ) : ℝ) := by
              push_cast
              have h1 : Q / 2 * R ≤ (q : ℝ) * (r₁ : ℝ) :=
                mul_le_mul hql.le hr₁_gt.le hR_pos.le (by positivity)
              have h2 : (Q / 2 * R) * R ≤ ((q : ℝ) * (r₁ : ℝ)) * (r₂ : ℝ) :=
                mul_le_mul h1 hr₂_gt.le hR_pos.le (by positivity)
              linarith
            rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
            have hcoeff : ‖lam q r₁‖ * ‖lam q r₂‖ / ((q * r₁ * r₂ : ℕ) : ℝ) ≤ 2 / (Q * R ^ 2) := by
              have hnum : ‖lam q r₁‖ * ‖lam q r₂‖ ≤ 1 :=
                (mul_le_mul (hlam q r₁ hq1 hr₁1) (hlam q r₂ hq1 hr₂1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              calc ‖lam q r₁‖ * ‖lam q r₂‖ / ((q * r₁ * r₂ : ℕ) : ℝ)
                  ≤ 1 / (Q * R ^ 2 / 2) := div_le_div₀ zero_le_one hnum (by positivity) hqrr_lb
                _ = 2 / (Q * R ^ 2) := by field_simp [hQ_pos.ne', hR_pos.ne']
            have hinner : ‖∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
                  α n₁ * starRingEnd ℂ (α n₂) *
                  ∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                    SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                    (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
                (32 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
              refine (norm_sum_le _ _).trans ?_
              have hper_n1 : ∀ n₁ ∈ Nset₁ q r₁,
                  ‖∑ n₂ ∈ Nset₂ q r₂ n₁,
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Hset,
                      SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                      SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                      (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
                  (16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2 * N) := by
                intro n₁ hn₁
                have hn₁_dy := (Finset.mem_filter.mp hn₁).1
                have hn₁1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn₁_dy).1; omega
                have hn₁_gt : N < (n₁ : ℝ) := by
                  have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁_dy).1
                  linarith [Nat.lt_floor_add_one N]
                have hcard_N2 : ((Nset₂ q r₂ n₁).card : ℝ) ≤ 4 * N / Q + 1 := by
                  have hsub : Nset₂ q r₂ n₁ ⊆
                      (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))) := by
                    intro n₂ hn₂
                    obtain ⟨hdy, _, _, hdvd, _⟩ := Finset.mem_filter.mp hn₂
                    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hdy
                    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ?_⟩
                    obtain ⟨t, ht⟩ := hdvd
                    exact ⟨-t, by linarith⟩
                  have h1 : ((Nset₂ q r₂ n₁).card : ℝ) ≤ ((⌊2 * N⌋₊ / q : ℕ) : ℝ) + 1 := by
                    exact_mod_cast (Finset.card_le_card hsub).trans
                      (disp_card_ap_Icc_le ⌊2 * N⌋₊ q hq1 (n₁ : ℤ))
                  have hdiv : ((⌊2 * N⌋₊ / q : ℕ) : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) / (q : ℝ) :=
                    Nat.cast_div_le
                  have h2 : ((⌊2 * N⌋₊ : ℕ) : ℝ) / (q : ℝ) ≤ 2 * N / (Q / 2) :=
                    div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hql.le
                  have h3 : 2 * N / (Q / 2) = 4 * N / Q := by field_simp [hQ_pos.ne']; ring
                  linarith
                refine (norm_sum_le _ _).trans ?_
                have hper_n2 : ∀ n₂ ∈ Nset₂ q r₂ n₁,
                    ‖α n₁ * starRingEnd ℂ (α n₂) *
                      ∑ h ∈ Hset,
                        SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                        SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                        (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
                    (16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2) / (Q * R ^ 2 * N) := by
                  intro n₂ hn₂
                  have hn₂1 : 1 ≤ n₂ := by
                    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1; omega
                  rw [norm_mul, norm_mul, Complex.norm_conj]
                  have hα12 : ‖α n₁‖ * ‖α n₂‖ ≤ 1 :=
                    (mul_le_mul (hα n₁ hn₁1) (hα n₂ hn₂1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                  refine (mul_le_mul_of_nonneg_right hα12 (norm_nonneg _)).trans ?_
                  rw [one_mul]
                  refine (norm_sum_le _ _).trans ?_
                  have hper_h : ∀ h ∈ Hset,
                      ‖SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                        SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h) *
                        (SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1)‖ ≤
                      (8 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ)) / (Q * R ^ 2 * N) := by
                    intro h hh
                    rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
                    have hh_abs : |(h : ℝ)| ≤ (H₂ : ℝ) := by
                      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp hh).2
                      rw [abs_le]
                      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
                    have hden_lb : Q * R ^ 2 * N / 2 ≤ ((q * r₁ * r₂ * n₁ : ℕ) : ℝ) := by
                      have hcast : ((q * r₁ * r₂ * n₁ : ℕ) : ℝ) = ((q * r₁ * r₂ : ℕ) : ℝ) * (n₁ : ℝ) := by
                        push_cast; ring
                      rw [hcast]
                      have hm := mul_le_mul hqrr_lb hn₁_gt.le hN_pos.le (by positivity)
                      linarith
                    have htheta : |((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)| ≤
                        2 * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * R ^ 2 * N) := by
                      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((q * r₁ * r₂ * n₁ : ℕ) : ℝ))]
                      have ha_abs : |(a : ℝ)| = (a.natAbs : ℝ) := by
                        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                      rw [ha_abs]
                      calc (a.natAbs : ℝ) * |(h : ℝ)| / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)
                          ≤ ((a.natAbs : ℝ) * (H₂ : ℝ)) / (Q * R ^ 2 * N / 2) :=
                            div_le_div₀ (by positivity)
                              (mul_le_mul_of_nonneg_left hh_abs (Nat.cast_nonneg _))
                              (by positivity) hden_lb
                        _ = 2 * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * R ^ 2 * N) := by
                            field_simp [hQ_pos.ne', hR_pos.ne', hN_pos.ne']
                    have hsub := (norm_eC_sub_one_le _).trans
                      (mul_le_mul_of_nonneg_left htheta (by positivity))
                    calc ‖SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ))‖ *
                            ‖SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q * r₁ * r₂ * n₁ : ℕ) : ℝ)) - 1‖
                        ≤ 2 * (2 * Real.pi * (2 * (a.natAbs : ℝ) * (H₂ : ℝ) / (Q * R ^ 2 * N))) :=
                          mul_le_mul (norm_bumpHat_le_two _) hsub (norm_nonneg _) (by norm_num)
                      _ = (8 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ)) / (Q * R ^ 2 * N) := by ring
                  calc ∑ h ∈ Hset, ‖_‖
                      ≤ ∑ _h ∈ Hset, (8 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ)) / (Q * R ^ 2 * N) :=
                        Finset.sum_le_sum hper_h
                    _ = (Hset.card : ℝ) * ((8 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ)) / (Q * R ^ 2 * N)) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (2 * (H₂ : ℝ)) * ((8 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ)) / (Q * R ^ 2 * N)) :=
                        mul_le_mul_of_nonneg_right hcard_H (by positivity)
                    _ = (16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2) / (Q * R ^ 2 * N) := by ring
                calc ∑ n₂ ∈ Nset₂ q r₂ n₁, ‖_‖
                    ≤ ∑ _n₂ ∈ Nset₂ q r₂ n₁, (16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2) / (Q * R ^ 2 * N) :=
                      Finset.sum_le_sum hper_n2
                  _ = ((Nset₂ q r₂ n₁).card : ℝ) * ((16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2) / (Q * R ^ 2 * N)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (4 * N / Q + 1) * ((16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2) / (Q * R ^ 2 * N)) :=
                      mul_le_mul_of_nonneg_right hcard_N2 (by positivity)
                  _ = (16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2 * N) := by ring
              have hcard_N1 : ((Nset₁ q r₁).card : ℝ) ≤ 2 * N :=
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard_N_dy
              calc ∑ n₁ ∈ Nset₁ q r₁, ‖_‖
                  ≤ ∑ _n₁ ∈ Nset₁ q r₁,
                      (16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2 * N) :=
                    Finset.sum_le_sum hper_n1
                _ = ((Nset₁ q r₁).card : ℝ) *
                      ((16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2 * N)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * N) *
                      ((16 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2 * N)) :=
                    mul_le_mul_of_nonneg_right hcard_N1 (by positivity)
                _ = (32 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
                    field_simp [hN_pos.ne']
                    ring
            calc ‖lam q r₁‖ * ‖lam q r₂‖ / ((q * r₁ * r₂ : ℕ) : ℝ) * ‖_‖
                ≤ (2 / (Q * R ^ 2)) *
                    ((32 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2)) :=
                  mul_le_mul hcoeff hinner (norm_nonneg _) (by positivity)
              _ = (64 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 4) := by ring
          have hcard_R2 : ((Rset₂ q r₁).card : ℝ) ≤ 2 * R :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard_R_dy
          calc ∑ r₂ ∈ Rset₂ q r₁, ‖_‖
              ≤ ∑ _r₂ ∈ Rset₂ q r₁,
                  (64 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 4) :=
                Finset.sum_le_sum hper_r2
            _ = ((Rset₂ q r₁).card : ℝ) *
                  ((64 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 4)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * R) *
                  ((64 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 4)) :=
                mul_le_mul_of_nonneg_right hcard_R2 (by positivity)
            _ = (128 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 3) := by
                field_simp [hR_pos.ne']
                ring
        have hcard_R1 : (Rset₁.card : ℝ) ≤ 2 * R :=
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard_R_dy
        calc ∑ r₁ ∈ Rset₁, ‖_‖
            ≤ ∑ _r₁ ∈ Rset₁,
                (128 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 3) :=
              Finset.sum_le_sum hper_r1
          _ = (Rset₁.card : ℝ) *
                ((128 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * R) *
                ((128 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 3)) :=
              mul_le_mul_of_nonneg_right hcard_R1 (by positivity)
          _ = (256 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 2) := by
              field_simp [hR_pos.ne']
              ring
      · have hbf0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 := by
          apply SwitchSqrt.bumpFun_eq_zero_of_le
          rw [div_le_iff₀ hQ_pos]; linarith
        rw [hbf0]; simp
        positivity
    calc ∑ q ∈ Qset, ‖_‖
        ≤ ∑ _q ∈ Qset,
            (256 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 2) :=
          Finset.sum_le_sum hper_q
      _ = (Qset.card : ℝ) *
            ((256 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 * Q) *
            ((256 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q ^ 2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_Q (by positivity)
      _ = (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
          field_simp [hQ_pos.ne']
          ring

  let S_sign : ℤ → ℂ := fun σ =>
    ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
          α n₁ * starRingEnd ℂ (α n₂) *
          ∑ h ∈ Finset.Icc 1 H₂,
            SwitchSqrt.bumpHat ((((σ * (h : ℤ) : ℤ) : ℝ)) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
            SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))
  have hS_split : S_main = S_sign 1 + S_sign (-1) := by
    dsimp only [S_main, S_sign]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [← mul_add]; apply congrArg (fun z : ℂ => ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * z)
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₁ _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_add]
    apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) * z)
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₁ _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n₂ _
    rw [← mul_add]
    apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
    exact sum_Icc_erase_zero_split H₂ (fun h =>
      SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
      SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ h))
  have hbound_sign : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ‖S_sign σ‖ ≤ C_ft * (6 * Real.log x + 1) * B := by
    intro σ hσ
    let U : ℝ := 6 * Real.log x + 1
    have hU : 1 ≤ U := by dsimp only [U]; linarith
    have hs : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨hG_int, hG_L1, hG_inv⟩ := hft (σ : ℝ) U hs hU
    let g : ℝ → ℂ := fun ξ => 𝓕 (bumpHatExpCut (σ : ℝ) U) ξ * SwitchSqrt.eC (ξ * Real.log M)
    have hg_int : Integrable g :=
      integrable_mul_of_cont_bdd hG_int (continuous_eC_mul (Real.log M)) (fun ξ => by
        rw [SwitchSqrt.norm_eC])
    let F : ℝ → ℂ := fun ξ =>
      ∑ q ∈ Qset,
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
        ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) *
            SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
          ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ Finset.Icc 1 H₂,
              SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
              SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))

    have hS_eq_int : S_sign σ = ∫ ξ : ℝ, g ξ * F ξ := by
      let T_h : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ := fun q r₁ r₂ n₁ n₂ h ξ =>
        (((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
          (α n₁ * starRingEnd ℂ (α n₂)) *
          SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))) *
        (SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) *
          SwitchSqrt.eC (ξ * Real.log (h : ℝ)))
      have hTh_int : ∀ q r₁ r₂ n₁ n₂ h, Integrable (fun ξ => g ξ * T_h q r₁ r₂ n₁ n₂ h ξ) := by
        intro q r₁ r₂ n₁ n₂ h
        refine integrable_mul_of_cont_bdd
          (M := ‖((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
            (α n₁ * starRingEnd ℂ (α n₂)) *
            SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))‖) hg_int ?_ (fun ξ => ?_)
        · dsimp only [T_h]
          exact continuous_const.mul
            ((((continuous_eC_neg_mul _).mul (continuous_eC_neg_mul _)).mul
              (continuous_eC_neg_mul _)).mul (continuous_eC_mul _))
        · dsimp only [T_h]
          rw [norm_mul]
          simp only [norm_mul, SwitchSqrt.norm_eC, mul_one, le_refl]
      have hgF_eq : ∀ ξ : ℝ, g ξ * F ξ =
          ∑ q ∈ Qset, ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁, ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
            ∑ h ∈ Finset.Icc 1 H₂, g ξ * T_h q r₁ r₂ n₁ n₂ h ξ := by
        intro ξ
        dsimp only [F, T_h]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
        rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₂ _
        rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ _
        rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
        ring
      have hS_flat : S_sign σ =
          ∑ q ∈ Qset, ∑ r₁ ∈ Rset₁, ∑ r₂ ∈ Rset₂ q r₁, ∑ n₁ ∈ Nset₁ q r₁, ∑ n₂ ∈ Nset₂ q r₂ n₁,
            ∑ h ∈ Finset.Icc 1 H₂, ∫ ξ : ℝ, g ξ * T_h q r₁ r₂ n₁ n₂ h ξ := by
        dsimp only [S_sign]
        apply Finset.sum_congr rfl; intro q hq
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₁ hr₁
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₂ hr₂
        rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₁ hn₁
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ hn₂
        rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h hh
        by_cases hql : Q / 2 < (q : ℝ)
        · have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          have hq_hi : (q : ℝ) ≤ 3 * Q + 1 := by
            have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
            have h1 : (q : ℝ) ≤ (X_q : ℝ) := by exact_mod_cast hle
            dsimp only [X_q] at h1; push_cast at h1
            linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q)]
          have hr₁_dy := (Finset.mem_filter.mp hr₁).1
          have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁_dy).1; omega
          have hr₁_gt : R < (r₁ : ℝ) := by
            have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁_dy).1
            linarith [Nat.lt_floor_add_one R]
          have hr₁_le : (r₁ : ℝ) ≤ 2 * R :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁_dy).2).trans (Nat.floor_le (by positivity))
          have hr₂_dy := (Finset.mem_filter.mp hr₂).1
          have hr₂1 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp hr₂_dy).1; omega
          have hr₂_gt : R < (r₂ : ℝ) := by
            have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₂_dy).1
            linarith [Nat.lt_floor_add_one R]
          have hr₂_le : (r₂ : ℝ) ≤ 2 * R :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂_dy).2).trans (Nat.floor_le (by positivity))
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          have hh_le : (h : ℝ) ≤ x ^ 4 :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2).trans hH₂
          let u : ℝ := Real.log ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ))
          have hu_le : |u| ≤ U := by
            have h1 := abs_log_dispersionE2_arg_le (h := (h : ℤ)) hx hQ hR hM hQx hRx hMx
              hql hq_hi hr₁_gt hr₁_le hr₂_gt hr₂_le
              (by rw [Int.cast_natCast, abs_of_pos (by positivity)]; exact_mod_cast hh1)
              (by rw [Int.cast_natCast, abs_of_pos (by positivity)]; exact hh_le)
            simpa [u, U, Int.cast_natCast, abs_of_pos (by positivity : (0 : ℝ) < (h : ℝ))] using h1
          have hexp_u : (σ : ℝ) * Real.exp u =
              (((σ * (h : ℤ) : ℤ) : ℝ)) * M / ((q * r₁ * r₂ : ℕ) : ℝ) := by
            dsimp only [u]
            rw [Real.exp_log (by positivity)]
            push_cast; ring
          have hbh_eq := hG_inv u hu_le
          rw [hexp_u] at hbh_eq
          let C₀ : ℂ := ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
            (α n₁ * starRingEnd ℂ (α n₂)) *
            SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))
          have hlhs : ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
              (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
              (α n₁ * starRingEnd ℂ (α n₂)) *
              (SwitchSqrt.bumpHat ((((σ * (h : ℤ) : ℤ) : ℝ)) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                SwitchSqrt.eC (φ q r₁ r₂ n₁ n₂ (σ * (h : ℤ)))) =
              C₀ * SwitchSqrt.bumpHat ((((σ * (h : ℤ) : ℤ) : ℝ)) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) := by
            dsimp only [C₀]; ring
          rw [hlhs, hbh_eq, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with ξ
          dsimp only [g, T_h, C₀]
          rw [eC_mul_log_ratio_split ξ M hM_pos hq1 hr₁1 hr₂1 hh1]
          ring
        · have hbf0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 := by
            apply SwitchSqrt.bumpFun_eq_zero_of_le
            rw [div_le_iff₀ hQ_pos]; linarith
          dsimp only [T_h]
          simp [hbf0]
      rw [hS_flat]
      simp_rw [hgF_eq]
      rw [integral_sum_finset _ _ (fun q _ => integrable_sum_finset _ _ fun r₁ _ =>
        integrable_sum_finset _ _ fun r₂ _ => integrable_sum_finset _ _ fun n₁ _ =>
        integrable_sum_finset _ _ fun n₂ _ => integrable_sum_finset _ _ fun h _ => hTh_int q r₁ r₂ n₁ n₂ h)]
      apply Finset.sum_congr rfl; intro q _
      rw [integral_sum_finset _ _ (fun r₁ _ =>
        integrable_sum_finset _ _ fun r₂ _ => integrable_sum_finset _ _ fun n₁ _ =>
        integrable_sum_finset _ _ fun n₂ _ => integrable_sum_finset _ _ fun h _ => hTh_int q r₁ r₂ n₁ n₂ h)]
      apply Finset.sum_congr rfl; intro r₁ _
      rw [integral_sum_finset _ _ (fun r₂ _ => integrable_sum_finset _ _ fun n₁ _ =>
        integrable_sum_finset _ _ fun n₂ _ => integrable_sum_finset _ _ fun h _ => hTh_int q r₁ r₂ n₁ n₂ h)]
      apply Finset.sum_congr rfl; intro r₂ _
      rw [integral_sum_finset _ _ (fun n₁ _ =>
        integrable_sum_finset _ _ fun n₂ _ => integrable_sum_finset _ _ fun h _ => hTh_int q r₁ r₂ n₁ n₂ h)]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [integral_sum_finset _ _ (fun n₂ _ => integrable_sum_finset _ _ fun h _ => hTh_int q r₁ r₂ n₁ n₂ h)]
      apply Finset.sum_congr rfl; intro n₂ _
      exact (integral_sum_finset _ _ (fun h _ => hTh_int q r₁ r₂ n₁ n₂ h)).symm
    rw [hS_eq_int]
    have hF_cont : Continuous F := by
      dsimp only [F]
      refine continuous_sum_finset _ _ fun q _ => ?_
      refine (continuous_const.mul (continuous_eC_neg_mul _)).mul ?_
      refine continuous_sum_finset _ _ fun r₁ _ => continuous_sum_finset _ _ fun r₂ _ => ?_
      refine (((continuous_const.mul (continuous_eC_neg_mul _)).mul
        (continuous_eC_neg_mul _)).div_const _).mul ?_
      refine continuous_sum_finset _ _ fun n₁ _ => continuous_sum_finset _ _ fun n₂ _ => ?_
      refine continuous_const.mul (continuous_sum_finset _ _ fun h _ => ?_)
      exact (continuous_eC_mul _).mul continuous_const
    have hF_norm : ∀ ξ : ℝ, ‖F ξ‖ ≤ B := fun ξ => by
      dsimp only [F, Rset₂, Nset₁, Nset₂]
      exact hB_unif ξ σ hσ
    have hgF_int : Integrable (fun ξ => g ξ * F ξ) :=
      integrable_mul_of_cont_bdd hg_int hF_cont hF_norm
    calc ‖∫ ξ : ℝ, g ξ * F ξ‖
        ≤ ∫ ξ : ℝ, ‖g ξ * F ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, ‖𝓕 (bumpHatExpCut (σ : ℝ) U) ξ‖ * B := by
          refine integral_mono hgF_int.norm (hG_int.norm.mul_const B) (fun ξ => ?_)
          dsimp only [g]
          rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
          exact mul_le_mul_of_nonneg_left (hF_norm ξ) (norm_nonneg _)
      _ = (∫ ξ : ℝ, ‖𝓕 (bumpHatExpCut (σ : ℝ) U) ξ‖) * B := integral_mul_const _ _
      _ ≤ (C_ft * U) * B := mul_le_mul_of_nonneg_right hG_L1 hB
      _ = C_ft * (6 * Real.log x + 1) * B := rfl

  have hS_norm : ‖S_main‖ ≤ 2 * C_ft * (6 * Real.log x + 1) * B := by
    rw [hS_split]
    have h1 := hbound_sign 1 (Or.inl rfl)
    have h2 := hbound_sign (-1) (Or.inr rfl)
    linarith [norm_add_le (S_sign 1) (S_sign (-1))]
  have htri : ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
      ‖dispersionE2 a Q R M N Δ H₂ lam α - S_main‖ + ‖S_main‖ := by
    have h := norm_add_le (dispersionE2 a Q R M N Δ H₂ lam α - S_main) S_main
    simpa only [sub_add_cancel] using h
  linarith





theorem dispersionE2_simplify_small_divisor :
    ∃ C_simp : ℝ, 0 < C_simp ∧
      ∀ (a : ℤ) (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (B : ℝ),
        16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
        Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₂ : ℝ) ≤ x ^ 4 → 0 ≤ B →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        (∀ (ξ : ℝ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
          ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
            ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
              ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                  Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
                (lam q r₁ * starRingEnd ℂ (lam q r₂) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
                ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
                  ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                      (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Finset.Icc 1 H₂,
                      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                      SwitchSqrt.eC (
                        ((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                          ((((q * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                        ((n₁ * r₂ : ℕ) : ℝ))‖ ≤ B) →
        ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
          C_simp * (6 * Real.log x + 1) * B +
          (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
  obtain ⟨C_simp, hCsimp, hcore⟩ := dispersionE2_simplify_core
  refine ⟨C_simp, hCsimp, fun a x Q R M N Δ H₂ lam α B hx hQ hR hM hN hQx hRx hMx hNx hH₂ hB hlam hα hB_unif => ?_⟩
  refine hcore (fun q r₁ r₂ n₁ n₂ h =>
      ((a : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
        ((((q * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ))
    a x Q R M N Δ H₂ lam α B hx hQ hR hM hN hQx hRx hMx hNx hH₂ hB hlam hα ?_ hB_unif
  intro q r₁ r₂ n₁ n₂ h hq hr₁ hr₂ hn₁ hn₂ hr₁r₂ hr₂q hn₁qr₁ hn₂qr₂ hn₁n₂ _
  exact bezout_dispersion_phase_small_divisor hq hr₁ hr₂ hn₁ hn₂ hr₁r₂ hr₂q hn₁qr₁ hn₂qr₂ hn₁n₂






theorem dispersionE2_simplify_fouvry :
    ∃ C_simp : ℝ, 0 < C_simp ∧
      ∀ (a : ℤ) (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (B : ℝ),
        16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
        Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₂ : ℝ) ≤ x ^ 4 → 0 ≤ B →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        (∀ (ξ : ℝ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
          ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
            ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
              ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                  Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
                (lam q r₁ * starRingEnd ℂ (lam q r₂) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
                ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
                  ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                      (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Finset.Icc 1 H₂,
                      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                      SwitchSqrt.eC (
                        (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                            ((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)) *
                          ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                        ((n₁ * r₂ : ℕ) : ℝ))‖ ≤ B) →
        ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
          C_simp * (6 * Real.log x + 1) * B +
          (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) := by
  obtain ⟨C_simp, hCsimp, hcore⟩ := dispersionE2_simplify_core
  refine ⟨C_simp, hCsimp, fun a x Q R M N Δ H₂ lam α B hx hQ hR hM hN hQx hRx hMx hNx hH₂ hB hlam hα hB_unif => ?_⟩
  refine hcore (fun q r₁ r₂ n₁ n₂ h =>
      (-((a : ℝ) * (h : ℝ) * ((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)) *
        ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ))
    a x Q R M N Δ H₂ lam α B hx hQ hR hM hN hQx hRx hMx hNx hH₂ hB hlam hα ?_ hB_unif
  intro q r₁ r₂ n₁ n₂ h hq hr₁ hr₂ hn₁ hn₂ hr₁r₂ hr₂q hn₁qr₁ hn₂qr₂ hn₁n₂ hqdvd
  have hqdvd' : (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) := by
    obtain ⟨t, ht⟩ := hqdvd
    exact ⟨-t, by linarith⟩
  have hk : (n₂ : ℤ) - (n₁ : ℤ) = (((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)) * (q : ℤ) :=
    (Int.ediv_mul_cancel hqdvd').symm
  exact bezout_dispersion_phase_fouvry hq hr₁ hr₂ hn₁ hn₂ hr₁r₂ hr₂q hn₁qr₁ hn₂qr₂ hn₁n₂ hk








theorem fouvry_partition_rough_pairs {ε : ℝ} (hε : 0 < ε) :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ (x X : ℝ) (S : Finset (ℕ × ℕ)),
        16 ≤ x → 1 ≤ X → X ≤ x →
        (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ ⌊2 * X⌋₊ ∧ 1 ≤ p.2 ∧ p.2 ≤ ⌊2 * X⌋₊ ∧
          Nat.Coprime p.1 p.2 ∧ IsRoughGt (z0Param x) p.1 ∧ IsRoughGt (z0Param x) p.2) →
        ∃ (J : ℕ) (parts : Fin J → Finset (ℕ × ℕ)),
          (J : ℝ) ≤ C_f * x ^ ε ∧
          (∀ p ∈ S, ∃! j : Fin J, p ∈ parts j) ∧
          (∀ j : Fin J, parts j ⊆ S) ∧
          (∀ j : Fin J, ∀ p ∈ parts j, ∀ q ∈ parts j,
            Nat.Coprime p.1 q.2 ∧ Nat.Coprime q.1 p.2) := by
  obtain ⟨C_f, hCf, hcard_rpow⟩ := fouvry_partition_card_le_rpow (C_exp := 2) hε (by norm_num)
  refine ⟨C_f, hCf, ?_⟩
  intro x X S hx hX hXx hS
  set K : ℕ := ⌊(2 : ℝ) * (Real.log (Real.log x)) ^ 3⌋₊
  have hx2 : 2 * X ≤ x ^ (2 : ℝ) := by
    have h1 : (2 : ℝ) * X ≤ 2 * x := by linarith
    have h2 : (2 : ℝ) * x ≤ x ^ 2 := by nlinarith
    have hpow : x ^ (2 : ℝ) = x ^ 2 := by rw [← Real.rpow_natCast]; norm_num
    rw [hpow]; linarith
  have hS_hyp : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 ∧
      p.1.primeFactors.card ≤ K ∧ p.2.primeFactors.card ≤ K := by
    intro p hp
    obtain ⟨h1lo, h1hi, h2lo, h2hi, hcop, hr1, hr2⟩ := hS p hp
    have h1x : (p.1 : ℝ) ≤ x ^ (2 : ℝ) :=
      ((Nat.cast_le.mpr h1hi).trans (Nat.floor_le (by positivity))).trans hx2
    have h2x : (p.2 : ℝ) ≤ x ^ (2 : ℝ) :=
      ((Nat.cast_le.mpr h2hi).trans (Nat.floor_le (by positivity))).trans hx2
    have hge1 : IsRoughGe (z0Param x) p.1 := fun q hq hd => (hr1 q hq hd).le
    have hge2 : IsRoughGe (z0Param x) p.2 := fun q hq hd => (hr2 q hq hd).le
    exact ⟨h1lo, h2lo, hcop,
      omega_le_of_rough hx (by norm_num) h1lo h1x hge1,
      omega_le_of_rough hx (by norm_num) h2lo h2x hge2⟩
  obtain ⟨J, parts, hJ_le, hunique, hsub, hcross⟩ := fouvry_coprime_partition S K hS_hyp
  refine ⟨J, parts, ?_, hunique, hsub, hcross⟩
  have hS_card : S.card ≤ ⌊x ^ (2 * (2 : ℝ))⌋₊ := by
    have hsub_box : S ⊆ Finset.Icc 1 ⌊2 * X⌋₊ ×ˢ Finset.Icc 1 ⌊2 * X⌋₊ := by
      intro p hp
      obtain ⟨h1lo, h1hi, h2lo, h2hi, _⟩ := hS p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1lo, h1hi⟩, Finset.mem_Icc.mpr ⟨h2lo, h2hi⟩⟩
    have hc1 : S.card ≤ ⌊2 * X⌋₊ * ⌊2 * X⌋₊ := by
      have := Finset.card_le_card hsub_box
      simpa [Finset.card_product] using this
    have hc2 : ((⌊2 * X⌋₊ * ⌊2 * X⌋₊ : ℕ) : ℝ) ≤ x ^ (2 * (2 : ℝ)) := by
      push_cast
      have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
      have h2 : (⌊2 * X⌋₊ : ℝ) * (⌊2 * X⌋₊ : ℝ) ≤ (2 * X) * (2 * X) :=
        mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      have h3 : (2 * X) * (2 * X) ≤ x ^ 4 := by
        have : (2 * X) ≤ 2 * x := by linarith
        have h4 : (2 * X) * (2 * X) ≤ 4 * x ^ 2 := by nlinarith
        have hx2_ge16 : 16 ≤ x ^ 2 := by nlinarith
        have h4' : 4 * x ^ 2 ≤ x ^ 2 * x ^ 2 := by nlinarith
        calc (2 * X) * (2 * X) ≤ 4 * x ^ 2 := h4
          _ ≤ x ^ 2 * x ^ 2 := h4'
          _ = x ^ 4 := by ring
      have hpow : x ^ (2 * (2 : ℝ)) = x ^ 4 := by
        rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow]; linarith
    exact hc1.trans (Nat.le_floor hc2)
  have hclog_mono : Nat.clog 2 (S.card + 1) ≤ Nat.clog 2 (⌊x ^ (2 * (2 : ℝ))⌋₊ + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hJ_nat : J ≤ 2 ^ (2 * K) * (Nat.clog 2 (⌊x ^ (2 * (2 : ℝ))⌋₊ + 1) + 1) :=
    hJ_le.trans (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.cast_le.mpr hJ_nat).trans (hcard_rpow x hx)







theorem bilinearDisc_small_x_bound
    {X₀ A B₀ c₂ : ℝ} (hX₀ : 16 ≤ X₀) (hA : 0 < A) (hB₀ : 1 ≤ B₀) (hc₂ : 0 < c₂) :
    ∃ C_small : ℝ, 0 < C_small ∧
      ∀ (a : ℤ) (x N M Q₁ Q₂ : ℝ) (α β : ℕ → ℂ),
        16 ≤ x → x ≤ X₀ →
        (1 : ℝ) / 2 ≤ Q₁ → (1 : ℝ) / 2 ≤ Q₂ → 1 ≤ N → 1 ≤ M →
        Q₁ * Q₂ ≤ x → N * M ≤ c₂ * x →
        DivisorBounded B₀ α → DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
          C_small * x / (Real.log x) ^ A := by
  have hX₀_pos : 0 < X₀ := by linarith
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  let C_small : ℝ :=
    32 * c₂ * X₀ * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ * (Real.log X₀) ^ A
  refine ⟨C_small, by positivity, ?_⟩
  intro a x N M Q₁ Q₂ α β hx hxX₀ hQ₁ hQ₂ hN hM hQQ hNM hα hβ
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hN_le_X₀ : N ≤ c₂ * X₀ := by nlinarith
  have hM_le_X₀ : M ≤ c₂ * X₀ := by nlinarith
  have hcard_dy : ∀ Y : ℝ, 0 ≤ Y → ((dyadicIoc Y).card : ℝ) ≤ 2 * Y := fun Y hY => by
    unfold dyadicIoc; rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hdisc_bd : ∀ q : ℕ, 1 ≤ q →
      ‖bilinearDisc a q M N α β‖ ≤
        2 * (∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ dyadicIoc N, ‖α n‖) := by
    intro q hq
    unfold bilinearDisc
    refine (norm_sum_le _ _).trans ?_
    have hper_m : ∀ m ∈ dyadicIoc M,
        ‖∑ n ∈ dyadicIoc N, α n * β m * apWeightC a q (m * n)‖ ≤
          2 * ‖β m‖ * (∑ n ∈ dyadicIoc N, ‖α n‖) := by
      intro m _
      refine (norm_sum_le _ _).trans ?_
      have hper_n : ∀ n ∈ dyadicIoc N,
          ‖α n * β m * apWeightC a q (m * n)‖ ≤ 2 * ‖β m‖ * ‖α n‖ := by
        intro n _
        rw [norm_mul, norm_mul]
        have hap : ‖apWeightC a q (m * n)‖ ≤ 2 := by
          unfold apWeightC
          rw [Complex.norm_real, Real.norm_eq_abs]
          unfold apWeightR
          refine (abs_sub _ _).trans ?_
          have h1 : |if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0| ≤ 1 := by
            split_ifs <;> simp
          have h2 : |if Nat.Coprime (m * n) q then (1 : ℝ) / (q.totient : ℝ) else 0| ≤ 1 := by
            split_ifs
            · rw [abs_of_nonneg (by positivity)]
              have hphi : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
              exact div_le_one_of_le₀ hphi (by positivity)
            · simp
          linarith
        calc ‖α n‖ * ‖β m‖ * ‖apWeightC a q (m * n)‖
            ≤ ‖α n‖ * ‖β m‖ * 2 := mul_le_mul_of_nonneg_left hap (by positivity)
          _ = 2 * ‖β m‖ * ‖α n‖ := by ring
      calc ∑ n ∈ dyadicIoc N, ‖α n * β m * apWeightC a q (m * n)‖
          ≤ ∑ n ∈ dyadicIoc N, 2 * ‖β m‖ * ‖α n‖ := Finset.sum_le_sum hper_n
        _ = 2 * ‖β m‖ * (∑ n ∈ dyadicIoc N, ‖α n‖) := (Finset.mul_sum _ _ _).symm
    calc ∑ m ∈ dyadicIoc M, ‖∑ n ∈ dyadicIoc N, α n * β m * apWeightC a q (m * n)‖
        ≤ ∑ m ∈ dyadicIoc M, 2 * ‖β m‖ * (∑ n ∈ dyadicIoc N, ‖α n‖) := Finset.sum_le_sum hper_m
      _ = 2 * (∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ dyadicIoc N, ‖α n‖) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_db : ∀ (Y : ℝ) (f : ℕ → ℂ), 1 ≤ Y → Y ≤ c₂ * X₀ → DivisorBounded B₀ f →
      ∑ n ∈ dyadicIoc Y, ‖f n‖ ≤ 2 * Y * (2 * c₂ * X₀) ^ B₀ := by
    intro Y f hY hYX hf
    have hper : ∀ n ∈ dyadicIoc Y, ‖f n‖ ≤ (2 * c₂ * X₀) ^ B₀ := fun n hn => by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hle : (n : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
      have hd_le : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
        have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
          have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      exact (hf n hn1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (hd_le.trans (hle.trans (by nlinarith))) (by linarith))
    calc ∑ n ∈ dyadicIoc Y, ‖f n‖
        ≤ ∑ _n ∈ dyadicIoc Y, (2 * c₂ * X₀) ^ B₀ := Finset.sum_le_sum hper
      _ = ((dyadicIoc Y).card : ℝ) * (2 * c₂ * X₀) ^ B₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Y) * (2 * c₂ * X₀) ^ B₀ := mul_le_mul_of_nonneg_right (hcard_dy Y (by linarith)) (by positivity)
  have hsum_α := hsum_db N α hN hN_le_X₀ hα
  have hsum_β := hsum_db M β hM hM_le_X₀ hβ
  have hdisc_unif : ∀ q : ℕ, 1 ≤ q →
      ‖bilinearDisc a q M N α β‖ ≤ 8 * c₂ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by
    intro q hq
    refine (hdisc_bd q hq).trans ?_
    have hmul := mul_le_mul hsum_β hsum_α (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc 2 * (∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ dyadicIoc N, ‖α n‖)
        = 2 * ((∑ m ∈ dyadicIoc M, ‖β m‖) * (∑ n ∈ dyadicIoc N, ‖α n‖)) := by ring
      _ ≤ 2 * ((2 * M * (2 * c₂ * X₀) ^ B₀) * (2 * N * (2 * c₂ * X₀) ^ B₀)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 8 * (N * M) * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by ring
      _ ≤ 8 * (c₂ * x) * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by
          have hnn : 0 ≤ (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by positivity
          have h1 : 8 * (N * M) ≤ 8 * (c₂ * x) := by linarith
          calc 8 * (N * M) * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀
              = (8 * (N * M)) * ((2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀) := by ring
            _ ≤ (8 * (c₂ * x)) * ((2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀) :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = _ := by ring
      _ = 8 * c₂ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by ring
  have hcard_Q1 : (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) ≤ 2 * Q₁ :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (hcard_dy Q₁ (by linarith))
  have hcard_Q2 : (((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) ≤ 2 * Q₂ :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (hcard_dy Q₂ (by linarith))
  have hlog_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hxX₀) hA.le
  calc ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M N α β‖
      ≤ ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          8 * c₂ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by
        refine Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => ?_
        have hq₁1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega
        have hq₂1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega
        exact hdisc_unif (q₁ * q₂) (by nlinarith)
    _ = (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) *
        ((((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) *
          (8 * c₂ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q₁) * ((2 * Q₂) * (8 * c₂ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀)) := by
        refine mul_le_mul hcard_Q1 (mul_le_mul_of_nonneg_right hcard_Q2 (by positivity))
          (by positivity) (by positivity)
    _ = 32 * c₂ * (Q₁ * Q₂) * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by ring
    _ ≤ 32 * c₂ * X₀ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by
        have hQQ_X₀ : Q₁ * Q₂ ≤ X₀ := hQQ.trans hxX₀
        have hrest : 0 ≤ x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by positivity
        have h1 : 32 * c₂ * (Q₁ * Q₂) ≤ 32 * c₂ * X₀ :=
          mul_le_mul_of_nonneg_left hQQ_X₀ (by positivity)
        calc 32 * c₂ * (Q₁ * Q₂) * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀
            = (32 * c₂ * (Q₁ * Q₂)) * (x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀) := by ring
          _ ≤ (32 * c₂ * X₀) * (x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀) :=
              mul_le_mul_of_nonneg_right h1 hrest
          _ = _ := by ring
    _ ≤ C_small * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
        dsimp only [C_small]
        have hrest : 0 ≤ 32 * c₂ * X₀ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀ := by positivity
        calc (32 * c₂ * X₀ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀) * (Real.log x) ^ A
            ≤ (32 * c₂ * X₀ * x * (2 * c₂ * X₀) ^ B₀ * (2 * c₂ * X₀) ^ B₀) * (Real.log X₀) ^ A :=
              mul_le_mul_of_nonneg_left hlog_le hrest
          _ = _ := by ring

end DispersionSimplify

end Conjectures.Goldbach.Maynard11over21
