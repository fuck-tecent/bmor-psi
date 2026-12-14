import Mathlib

theorem Conjectures.Tfc.CriticalProjectedInverse : (by
    classical
    exact
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (n : ℕ) (K : X →L[ℝ] X) (U : (Fin n → ℝ) →L[ℝ] X) (V : X →L[ℝ] (Fin n → ℝ))
      (φ b : X →L[ℝ] ℝ) (Z : X) (σ η : ℝ),
    0 < σ → 0 ≤ η → K Z = Z → b Z ≠ 0 →
    (∀ w, σ * ‖w‖ ≤ ‖w - V (U w)‖) →
    (∀ x, ‖K x - φ x • Z - U (V x)‖ ≤ η * ‖x‖) →
    let A := 1 + ‖U‖ * ‖V‖ / σ;
    η * A < 1 →
    let C := A / (1-η*A) * (1+‖Z‖*‖b‖/|b Z|) + ‖Z‖/|b Z|;
    (∀ x, ‖x‖ ≤ C * (‖x - K x‖ + |b x|))) := by
  intro X _ _ n K U V φ b Z σ η hσ _hη hK hb hVU herr A hsmall C x
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hd : 0 < 1 - η * A := sub_pos.mpr hsmall
  have lower : ∀ t : X, ‖t‖ ≤ A / (1 - η * A) * ‖t - K t + φ t • Z‖ := by
    intro t
    have hv : ‖V t‖ ≤ ‖V‖ * ‖t - U (V t)‖ / σ := by
      apply (le_div_iff₀ hσ).2
      rw [mul_comm _ σ]
      apply (hVU (V t)).trans
      simpa only [map_sub] using V.le_opNorm (t - U (V t))
    have hu : ‖t‖ ≤ A * ‖t - U (V t)‖ := by
      calc
        ‖t‖ = ‖t - U (V t) + U (V t)‖ := by rw [sub_add_cancel]
        _ ≤ ‖t - U (V t)‖ + ‖U (V t)‖ := norm_add_le _ _
        _ ≤ ‖t - U (V t)‖ + ‖U‖ * (‖V‖ * ‖t - U (V t)‖ / σ) := add_le_add le_rfl ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg U)))
        _ = A * ‖t - U (V t)‖ := by
          dsimp only [A]
          ring
    have he : ‖t - U (V t)‖ ≤ ‖t - K t + φ t • Z‖ + η * ‖t‖ := by
      calc
        ‖t - U (V t)‖ = ‖(t - K t + φ t • Z) + (K t - φ t • Z - U (V t))‖ := by
          congr 1
          abel
        _ ≤ ‖t - K t + φ t • Z‖ + ‖K t - φ t • Z - U (V t)‖ := norm_add_le _ _
        _ ≤ ‖t - K t + φ t • Z‖ + η * ‖t‖ := add_le_add le_rfl (herr t)
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hd).2
    calc
      ‖t‖ * (1 - η * A) = ‖t‖ - A * (η * ‖t‖) := by ring
      _ ≤ A * ‖t - K t + φ t • Z‖ := by
        apply sub_le_iff_le_add.mpr
        rw [← mul_add]
        exact hu.trans (mul_le_mul_of_nonneg_left he hA)
  have hφ : φ Z ≠ 0 := by
    intro hz
    have h := lower Z
    rw [hK, sub_self, hz, zero_smul, add_zero, norm_zero, mul_zero] at h
    exact hb (by rw [norm_le_zero_iff.mp h, map_zero])
  let t := φ x / φ Z
  let y := x - t • Z
  have hyφ : φ y = 0 := by
    dsimp only [y, t]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ, sub_self]
  have hyK : y - K y + φ y • Z = x - K x := by
    rw [hyφ, zero_smul, add_zero]
    dsimp only [y]
    rw [map_sub, map_smul, hK]
    abel
  let D := ‖x - K x‖ + |b x|
  have hy : ‖y‖ ≤ A / (1 - η * A) * D := by
    have h := lower y
    rw [hyK] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (b x)))
      (div_nonneg hA hd.le))
  have ht : |t| ≤ (|b x| + ‖b‖ * ‖y‖) / |b Z| := by
    apply (le_div_iff₀ (abs_pos.mpr hb)).2
    have he : t * b Z = b x - b y := by
      dsimp only [y]
      rw [map_sub, map_smul, smul_eq_mul, sub_sub_self]
    rw [← abs_mul, he]
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    simpa only [Real.norm_eq_abs] using b.le_opNorm y
  calc
    ‖x‖ = ‖y + t • Z‖ := by rw [show y + t • Z = x from sub_add_cancel _ _]
    _ ≤ ‖y‖ + ‖t • Z‖ := norm_add_le _ _
    _ = ‖y‖ + |t| * ‖Z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖y‖ + ((|b x| + ‖b‖ * ‖y‖) / |b Z|) * ‖Z‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg Z))
    _ = ‖y‖ * (1 + ‖Z‖ * ‖b‖ / |b Z|) + ‖Z‖ / |b Z| * |b x| := by ring
    _ ≤ A / (1 - η * A) * D * (1 + ‖Z‖ * ‖b‖ / |b Z|) + ‖Z‖ / |b Z| * D := add_le_add (mul_le_mul_of_nonneg_right hy (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (x - K x))) (by positivity))
    _ = C * D := by
      dsimp only [C]
      ring
