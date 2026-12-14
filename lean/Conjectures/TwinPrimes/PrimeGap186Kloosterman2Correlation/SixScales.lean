import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Radii

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixScales.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Choice of the three normalization constants for the two Gauss reductions.
In the coordinate t = γT the coefficients are −u²t³ and u²z³t. -/

noncomputable section
namespace Dwork.Birch.Six

variable {p : ℕ} [Fact p.Prime]

private lemma norm_gamma_radius (hp : 64 < p) :
    1 < ‖dworkGamma p‖^2 * (rb p).1 := by
  have hp₁ : (64:ℝ) < p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  rw [norm_dworkGamma, rb_val, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    ← Real.rpow_add hpos]
  apply Real.one_lt_rpow (by linarith : (1 : ℝ) < p)
  push_cast
  have hd : (0:ℝ) < p-1 := by linarith
  field_simp
  linarith

private lemma norm_one_coordinate (p : ℕ) [Fact p.Prime] :
    ∃ γ : ℂ_[p], ‖γ‖ * (rb p).1 = 1 := by
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (by decide : 0 < 16)
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨γ, (pow_left_inj₀ (mul_nonneg (norm_nonneg γ) (rb p).2.le)
      zero_le_one (by decide : (16:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← norm_pow, hγ, norm_p_padicComplex, rb_val,
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le, one_pow]
  norm_num [inv_mul_cancel₀ hp.ne']

/-- The scale u is chosen so that the ultimate companion relation is C⁶=T. -/
theorem exists_scales (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ γ u z : ℂ_[p], ‖γ‖ * (rb p).1 = 1 ∧ 1 < ‖u‖ ∧ 1 < ‖u*z‖ ∧ ‖z‖ < 1 ∧
      xVar (rb p) a = (-(u^2)) • ((γ • TateDisk.T)^3) ∧
      yVar (rb p) b = (u^2*z^3) • (γ • TateDisk.T) := by
  obtain ⟨γ,hγ⟩ := norm_one_coordinate p
  have hγ₀ : γ ≠ 0 := fun h => by simp [h] at hγ
  have ha₀ : a ≠ 0 := fun h => by simp [h] at ha
  have hγinv : ‖γ‖⁻¹ = (rb p).1 := inv_eq_of_mul_eq_one_right hγ
  have hγlt : ‖γ‖ < 1 := by
    by_contra! h
    exact (rb_gt p).not_ge ((le_mul_of_one_le_left (rb p).2.le h).trans_eq hγ)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(dworkGamma p^2*a)/γ^3) (by decide : 0 < 2)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(b/a)*γ^2) (by decide : 0 < 3)
  have hx : -(u^2) * γ^3 = dworkGamma p^2 * a := by
    rw [hu, neg_mul, div_mul_cancel₀ _ (pow_ne_zero _ hγ₀), neg_neg]
  have hy : u^2 * z^3 * γ = dworkGamma p^2 * b := by
    rw [hu, hz]
    field_simp
  have hπ := norm_gamma_radius hp
  have hu₁ : 1 < ‖u‖ := by
    have hu₂ : ‖u‖^2 = (‖dworkGamma p‖^2 * (rb p).1) * (rb p).1^2 := by
      rw [← norm_pow, hu, norm_div, norm_neg, norm_mul, ha, norm_pow, norm_pow,
        div_eq_mul_inv, ← inv_pow, hγinv]
      ring
    by_contra! hle
    have hu' := pow_le_one₀ (norm_nonneg u) hle (n := 2)
    rw [hu₂] at hu'
    exact (one_lt_mul_of_lt_of_le hπ (one_le_pow₀ (rb_gt p).le)).not_ge hu'
  have hv₁ : 1 < ‖u*z‖ := by
    have hh := congrArg norm hy
    simp only [norm_mul, norm_pow, hb, mul_one] at hh
    have hv₃ : ‖u*z‖^3 = ‖u‖ * (‖dworkGamma p‖^2 * (rb p).1) := by
      rw [norm_mul, ← hh, mul_assoc (‖u‖^2 * ‖z‖^3), hγ]
      ring
    by_contra! hle
    have hv' := pow_le_one₀ (norm_nonneg (u*z)) hle (n := 3)
    rw [hv₃] at hv'
    exact (one_lt_mul_of_lt_of_le hu₁ hπ.le).not_ge hv'
  have hz₁ : ‖z‖ < 1 := by
    have hz₃ : ‖z‖^3 = ‖γ‖^2 := by
      rw [← norm_pow, hz, norm_mul, norm_neg, norm_div, ha, hb, norm_pow, one_div, inv_one,
        one_mul]
    by_contra! hle
    have h := one_le_pow₀ hle (n := 3)
    rw [hz₃] at h
    exact (pow_lt_one₀ (norm_nonneg γ) hγlt (by decide : (2:ℕ) ≠ 0)).not_ge h
  refine ⟨γ,u,z,hγ,hu₁,hv₁,hz₁,?_,?_⟩
  · rw [xVar, smul_pow, smul_smul, hx]
  · rw [yVar, smul_smul, hy]

end Dwork.Birch.Six
