import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShortTypeIParameters

namespace RivatSargos2001
noncomputable section
open Filter Finset Real

/-- Transfer the rank bounds, with their original fixed constants, to
    the product of the two dyadic heads used for a short free factor. -/
theorem rs_short_rank_scales {g η κ : ℝ} (hg : 2426/2817<g) (hg1 : g≤9/10)
    (hκ : 0<κ) (hk : κ≤(g-2426/2817)/10000) (hη : 6*κ<η) :
    ∀ᶠ x : ℝ in atTop, ∀ {X M H e : ℕ}, let N := (2:ℕ)^e
      x=((max 1 M:ℕ):ℝ)*N → X < 8*(max 1 M)*N → max 1 M*N≤X →
      (X:ℝ)^(2*(1-g+η))≤65536*(N:ℝ) → (N:ℝ)≤32*(X:ℝ)^(1/3:ℝ) →
      (H:ℝ)≤((X:ℝ)+1)^(1-g+κ/2) →
      1≤M ∧ 2*M≤X ∧ 2*N≤X ∧ x=(M:ℝ)*N ∧ x^(2*(1-g+η/2))≤N ∧
      (N:ℝ)≤x^(1/3+κ:ℝ) ∧ (H:ℝ)≤x^(1-g+κ) ∧ (H:ℝ)*M≤x^(1-2*κ) := by
  have hη' : 0<η := by linarith
  have hsmall : κ≤1/6 := by linarith only [hg1,hk]
  have helo : 0≤2*(1-g+η) := by linarith
  have hfreq_lo : 0≤1-g+κ/2 := by linarith
  have hfreq_hi : 1-g+κ/2≤1 := by linarith only [hg,hsmall]
  filter_upwards [(tendsto_rpow_atTop hη').eventually_ge_atTop (65536:ℝ),
    (tendsto_rpow_atTop hκ).eventually_ge_atTop (256:ℝ),
    (tendsto_rpow_atTop (half_pos hκ)).eventually_ge_atTop (9:ℝ),eventually_ge_atTop (4:ℝ)]
    with x h655 h256 h9 hx X M H e N he hX' hX hNl hNh hH
  have hx₁ : 1≤x := by linarith
  have hp := zero_lt_one.trans_le hx₁
  have hNX : x≤(X:ℝ) := he ▸ (by exact_mod_cast hX)
  have hXx : (X:ℝ)≤8*x := by
    rw [he]
    exact_mod_cast (by linarith only [show (X:ℝ) < 8*((max 1 M:ℕ):ℝ)*N by exact_mod_cast hX'] :
      (X:ℝ) ≤ 8*(((max 1 M:ℕ):ℝ)*N))
  have hlow : x^(2*(1-g+η/2))≤N := by
    have h₁ := (Real.rpow_le_rpow hp.le hNX helo).trans hNl
    have heq : 2*(1-g+η)=2*(1-g+η/2)+η := by ring
    rw [heq,Real.rpow_add hp] at h₁
    have ht := (mul_le_mul_of_nonneg_left h655 (Real.rpow_nonneg hp.le (2*(1-g+η/2)))).trans h₁
    linarith only [ht]
  have hNlarge : 65536≤(N:ℝ) := h655.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
    (by linarith only [hg1] : η≤2*(1-g+η/2))).trans hlow)
  have hhigh : (N:ℝ)≤x^(1/3+κ:ℝ) := by
    have h₁ := Real.rpow_le_rpow (Nat.cast_nonneg X) hXx (by norm_num : (0:ℝ)≤1/3)
    rw [Real.mul_rpow (by norm_num) hp.le] at h₁
    have h8 : (8:ℝ)^(1/3:ℝ)≤8 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8)
      (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
    have h₂ := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hp.le (1/3))
    rw [Real.rpow_add hp]
    linarith only [hNh,mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num : (0:ℝ)≤32),
      mul_le_mul_of_nonneg_left h256 (Real.rpow_nonneg hp.le (1/3))]
  have hf : (H:ℝ)≤x^(1-g+κ) := by
    have hz : (X:ℝ)+1≤9*x := by linarith only [hXx,hx₁]
    have h₁ := (Real.rpow_le_rpow (by positivity : (0:ℝ)≤X+1) hz hfreq_lo)
    rw [Real.mul_rpow (by norm_num) hp.le] at h₁
    have h₂ : (9:ℝ)^(1-g+κ/2)≤9 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤9)
      hfreq_hi).trans_eq (Real.rpow_one _)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hp.le (1-g+κ/2))
    rw [show 1-g+κ=(1-g+κ/2)+κ/2 by ring,Real.rpow_add hp]
    exact (hH.trans (h₁.trans h₃)).trans (by rw [mul_comm (9:ℝ)]; exact mul_le_mul_of_nonneg_left h9 (by positivity))
  have hroot : (N:ℝ)≤√x := by
    rw [Real.sqrt_eq_rpow]
    exact hhigh.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hsmall]))
  have hroot₁ := Real.le_sqrt_of_sq_le (by linarith only [hx] : (2:ℝ)^2≤x)
  have hN2 : 2*(N:ℝ)≤x := by
    have h := mul_le_mul hroot₁ hroot (Nat.cast_nonneg N) (Real.sqrt_nonneg x)
    linarith only [h,Real.sq_sqrt hp.le]
  have hM : 1≤M := by
    by_contra! h
    rw [max_eq_left h.le,Nat.cast_one,one_mul] at he
    linarith only [he,hN2,hNlarge]
  rw [max_eq_right hM] at he
  have hM2 : 2*(M:ℝ)≤x := by
    rw [he,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hNlarge]) (Nat.cast_nonneg M)
  refine ⟨hM,by exact_mod_cast hM2.trans hNX,by exact_mod_cast hN2.trans hNX,he,hlow,hhigh,hf,?_⟩
  rw [Real.rpow_sub hp,Real.rpow_one,le_div_iff₀ (by positivity)]
  have hH' : (H:ℝ)*x^(2*κ)≤N := by
    apply (mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hp.le (2*κ))).trans
    rw [← Real.rpow_add hp]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hg1,hη,hκ] : 1-g+κ+2*κ≤2*(1-g+η/2))).trans hlow
  linarith only [mul_le_mul_of_nonneg_left hH' (Nat.cast_nonneg M),he]

end
end RivatSargos2001
