import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGrowth

noncomputable section
namespace TDAP

theorem Near.bounds {x q : ℕ} (hn : Near x q) (hx : 2 ≤ x) :
    1 ≤ q ∧ 2 * q ≤ x ^ 10 := by
  have hx1 : 1 ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx2 : 2 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxp : (0:ℝ) < x := by linarith
  have hl := one_le_L (x:=x) (by omega)
  have hQ : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hn.1
  have hh : Real.sqrt x * L x ^ 500 ≤ (x:ℝ) := by
    rw [Real.sqrt_eq_rpow, l_pow, ← Real.rpow_add hxp]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (show (1:ℝ) / 2 + 0.0000000001 * (500:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hQ.ne'), ?_⟩
  have h2 : (2:ℝ) * q ≤ (x:ℝ)^10 := calc
    _ ≤ (x:ℝ) * x := mul_le_mul hx2 (hn.2.trans hh) (by positivity) hxp.le
    _ = (x:ℝ)^2 := (sq _).symm
    _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  exact_mod_cast h2

theorem Box.le_n {x M N : ℕ} (h : Box x M N) : L x ^ 10000 ≤ (N:ℝ) := by
  rw [l_pow]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ x from le_trans (by decide) h.hx)) (by norm_num)) h.nlo

theorem Wide.near {x U V q : ℕ} (hw : Wide x U V) (hu : U ≤ q) (hv : q ≤ V) :
    Near x q :=
  ⟨hw.2.2.1.1.trans (Nat.cast_le.mpr hu), (Nat.cast_le.mpr hv).trans hw.2.2.2.2⟩

end TDAP
