import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Powers

namespace OriginBV
open Finset Real Filter
noncomputable section

lemma scale_pos {X : ℕ} (hx : 1 ≤ (X : ℝ)) : 0 < scale X :=
  zero_lt_one.trans_le (Real.one_le_rpow hx (by norm_num))

lemma log_small (A : ℝ) : ∀ᶠ X : ℕ in atTop, log (X : ℝ) ^ A ≤ scale X := by
  have h := (isLittleO_log_rpow_rpow_atTop A (show (0:ℝ) < 1 / 10 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at hX
  exact (le_abs_self _).trans hX

lemma tail_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ E : ℕ → ℝ,
      (∀ q a : ℕ, ∀ t : ℝ, t ≤ 2 * X → |psi q a t - theta q a t| ≤ E q) ∧
      ∑ q ∈ Icc 1 (cutoff X), E q ≤ C * X / log (X : ℝ) ^ A := by
  obtain ⟨K, hk, hmass⟩ := power_mass
  obtain ⟨D, hd, hdiv⟩ := SwitchSqrt.tau_le_const_rpow (1 / 10) (by norm_num)
  let C := K * (2 * D * K + 2)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [log_small 1, log_small A, eventually_ge_atTop 2] with X hl hA hx
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hp := scale_pos hX.le
  rw [Real.rpow_one] at hl
  have he : ∑ q ∈ Icc 1 (cutoff X), energy (powers X) q ≤ C * scale X ^ 12 :=
    power_energy hk hd hdiv hX.le hl (hmass X)
  refine ⟨fun q => scale X ^ 3 + energy (powers X) q / scale X ^ 3,
    fun q a t ht => power_class ht q a (by positivity), ?_⟩
  have hcard : (Icc 1 (cutoff X)).card = cutoff X := by simp
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← sum_div]
  calc
    _ ≤ scale X ^ 6 * scale X ^ 3 + C * scale X ^ 12 / scale X ^ 3 :=
      (add_le_add (mul_le_mul_of_nonneg_right (scale_six X) (by positivity))
        (div_le_div_of_nonneg_right he (by positivity)))
    _ = (1 + C) * scale X ^ 9 := by field_simp
    _ ≤ _ := by
      have hlog := log_pos hX
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ (1 + C) * scale X ^ 9 * scale X := by gcongr
        _ = (1 + C) * X := by rw [mul_assoc, ← pow_succ, scale_ten]

end
end OriginBV
