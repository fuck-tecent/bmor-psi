import Conjectures.Goldbach.Anon05Sign.AsSaving
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


set_option maxRecDepth 100000 in
lemma high_scale : ∀ᶠ r : ℝ in atTop, ∀ (q : G) (χ : Fn) (m : ℤ) (t : ℝ),
    Twist q χ m → N q ≤ log (r^4096) ^ 2 →
    (r^4096)^(1/4:ℝ) ≤ ‖freq m t‖ → ‖freq m t‖ ≤ exp (log (r^4096) ^ (1.005:ℝ)) →
    ‖∑ z ∈ (disk (r^4096)).erase 0, wave χ m t z‖ < r^4096 / log (r^4096) ^ 4 := by
  obtain ⟨d,hk⟩ := eventually_atTop.mp kernels
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop (4096:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),saving,upper_window] with
    r hd hr hl hs hw q χ m t hχ hq hlower hu
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hh : Regime r (freq m t) := by
    refine ⟨by linarith,?_,?_,fun D hD => hk D (hd.trans hD)⟩
    · rw [← Real.rpow_natCast_mul hr0.le,show (↑(4096:ℕ):ℝ)*(1/4) = ↑(1024:ℕ) by norm_num,
        Real.rpow_natCast] at hlower
      exact hlower
    · rw [log_pow,Nat.cast_ofNat] at hu
      exact hu.trans (exp_le_exp.mpr hw)
  have hb : ‖ι q‖ ≤ r^1998 := by
    rw [N_sq,log_pow,Nat.cast_ofNat] at hq
    have hx := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 4096 * log r by positivity)).mp hq
    calc
      _ ≤ 4096*log r := hx
      _ ≤ r*r := mul_le_mul hr (by linarith [log_le_sub_one_of_pos hr0])
        (log_nonneg hr1) hr0.le
      _ = r^2 := (sq r).symm
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  have ht := hh.estimate hχ hb
  have he := convert_error (r := r) hr1 hl hs
  generalize r^4096 = Y at ht he ⊢
  generalize r^4094 = Z at ht he
  exact ht.trans_lt he

theorem high : ∀ᶠ Y : ℝ in atTop, ∀ (q : G) (χ : Fn) (m : ℤ) (t : ℝ),
    Twist q χ m → N q ≤ log Y ^ 2 →
    Y^(1/4:ℝ) ≤ ‖freq m t‖ → ‖freq m t‖ ≤ exp ((log Y)^(1.005:ℝ)) →
    ‖∑ z ∈ (disk Y).erase 0, wave χ m t z‖ < Y / log Y ^ 4 := by
  have h := tendsto_rpow_atTop (by positivity : (0:ℝ) < (↑(4096:ℕ):ℝ)⁻¹)
  filter_upwards [eventually_ge_atTop (0:ℝ),h.eventually high_scale] with Y hy he
  rwa [Real.rpow_inv_natCast_pow hy (by decide : (4096:ℕ) ≠ 0)] at he

end As05
