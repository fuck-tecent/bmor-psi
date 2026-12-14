import Mathlib
import Conjectures.Cuts.Taskcec2d8d81f75593ed1335124

namespace Conjectures.TwinPrimes.PerronHalfAux

theorem main_bound (N k : ℕ) (T X σ : ℝ) (hX : X = (N : ℝ) + 1 / 2) (hσ : σ = 1 / Real.log (N : ℝ))
    (hN : 3 ≤ N) (hk1 : 1 ≤ k) (hk4 : k ≤ 4 * N) (hT : 1 ≤ T) :
    ‖(if k ≤ N then (1 : ℂ) else 0) -
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in -T..T,
          Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log (X / (k : ℝ)) : ℂ)) /
            ((σ : ℂ) + Complex.I * (t : ℂ)))‖ ≤ 64 * (N : ℝ) / T := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk4r : (k : ℝ) ≤ 4 * N := by exact_mod_cast hk4
  have hX0 : 0 < X := by rw [hX]; positivity
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  set y : ℝ := X / (k : ℝ) with hy
  have hy0 : 0 < y := div_pos hX0 (by linarith)
  have hint : (1 / (2 * (Real.pi : ℂ))) *
      (∫ t in -T..T, Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log y : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))) = GoldbachGRHPerronScalar.scalarPerron σ T y := by
    unfold GoldbachGRHPerronScalar.scalarPerron
    rw [one_div]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'), ← Complex.ofReal_log hy0.le]
    have e1 : ((σ : ℂ) + Complex.I * (t : ℂ)) = ((σ : ℂ) + (t : ℂ) * Complex.I) := by ring
    rw [e1, mul_comm ((σ : ℂ) + (t : ℂ) * Complex.I)]
  rw [hint]
  have hy1 : y ≠ 1 := by
    intro h1
    rw [hy, div_eq_one_iff_eq (by linarith)] at h1
    rw [hX] at h1
    have h2 : (2 : ℝ) * k = 2 * N + 1 := by linarith
    have h3 : 2 * k = 2 * N + 1 := by exact_mod_cast h2
    omega
  have habs : 1 / (8 * (N : ℝ)) ≤ |Real.log y| := by
    by_cases hkN : k ≤ N
    · have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have hl := Real.one_sub_inv_le_log_of_pos hy0
      have hinv : y⁻¹ = (k : ℝ) / X := by rw [hy, inv_div]
      have h1 : (k : ℝ) / X ≤ 1 - 1 / (8 * (N : ℝ)) := by
        rw [div_le_iff₀ hX0]
        have e : (1 - 1 / (8 * (N : ℝ))) * X = X - X / (8 * N) := by ring
        rw [e]
        have h2 : X / (8 * N) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity), hX]
          nlinarith
        rw [hX] at h2 ⊢
        linarith
      have := le_abs_self (Real.log y)
      rw [hinv] at hl
      linarith
    · have hkN' : (N : ℝ) + 1 ≤ k := by
        have : N + 1 ≤ k := by omega
        exact_mod_cast this
      have hl := Real.log_le_sub_one_of_pos hy0
      have h1 : y ≤ 1 - 1 / (8 * (N : ℝ)) := by
        rw [hy, div_le_iff₀ (by linarith)]
        have e : (1 - 1 / (8 * (N : ℝ))) * k = k - k / (8 * N) := by ring
        rw [e]
        have h2 : (k : ℝ) / (8 * N) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        rw [hX]
        linarith
      have := neg_abs_le (Real.log y)
      linarith
  have hlogpos : 0 < |Real.log y| := lt_of_lt_of_le (by positivity) habs
  have hstep : (if k ≤ N then (1 : ℂ) else 0) = GoldbachGRHPerronScalar.halfStep y := by
    unfold GoldbachGRHPerronScalar.halfStep
    by_cases hkN : k ≤ N
    · have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have hgt : 1 < y := by
        rw [hy, one_lt_div (by linarith), hX]
        linarith
      rw [if_pos hkN, if_pos hgt]
    · have hkN' : (N : ℝ) + 1 ≤ k := by
        have : N + 1 ≤ k := by omega
        exact_mod_cast this
      have hlt : y < 1 := by
        rw [hy, div_lt_one (by linarith), hX]
        linarith
      rw [if_neg hkN, if_neg (not_lt.mpr hlt.le), if_neg hlt.ne]
  rw [hstep, norm_sub_rev]
  refine (GoldbachGRHPerronScalar.norm_scalarPerron_sub_halfStep_le hy0 hy1 hσ0
    (by linarith)).trans ?_
  have hyσ : y ^ σ ≤ 8 := by
    have hyN : y ≤ (N : ℝ) ^ 2 := by
      have h1 : y ≤ X := by
        rw [hy]
        exact div_le_self hX0.le hk1r
      rw [hX] at h1
      nlinarith
    rw [Real.rpow_def_of_pos hy0]
    have h2 : Real.log y ≤ 2 * Real.log N := by
      have := Real.log_le_log hy0 hyN
      rwa [Real.log_pow] at this
    have h3 : Real.log y * σ ≤ 2 := by
      calc Real.log y * σ ≤ 2 * Real.log N * σ := mul_le_mul_of_nonneg_right h2 hσ0.le
        _ = 2 := by rw [hσ]; field_simp
    have h4 : Real.exp 2 ≤ 8 := by
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have h6 := Real.exp_one_lt_d9
      have h7 := Real.exp_pos 1
      rw [h5]
      nlinarith
    calc Real.exp (Real.log y * σ) ≤ Real.exp 2 := Real.exp_le_exp.mpr h3
      _ ≤ 8 := h4
  have hNl : 1 ≤ 8 * (N : ℝ) * |Real.log y| := by
    have h := habs
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hA : 1 ≤ Real.pi * (8 * (N : ℝ) * |Real.log y|) := by
    have := Real.pi_gt_three
    nlinarith
  have hT0 : 0 < T := by linarith
  rw [div_le_div_iff₀ (by positivity) hT0]
  calc y ^ σ * T ≤ 8 * T := by nlinarith
    _ ≤ 8 * T * (Real.pi * (8 * (N : ℝ) * |Real.log y|)) :=
        le_mul_of_one_le_right (by positivity) hA
    _ = 64 * (N : ℝ) * (Real.pi * T * |Real.log y|) := by ring

end Conjectures.TwinPrimes.PerronHalfAux

open Conjectures.TwinPrimes.PerronHalfAux in
theorem Conjectures.TwinPrimes.VaughanPerronHalfIntegerBound : (by
  classical
  exact
    ∃ C : ℝ, 0<C ∧ ∀ N k : ℕ, 3≤N → 1≤k → k≤4*N →
        ∀ T : ℝ, 1≤T →
          let X : ℝ := (N : ℝ)+1/2
          let σ : ℝ := 1/Real.log (N : ℝ)
          ‖(if k≤N then (1 : ℂ) else 0) -
            (1/(2*(Real.pi : ℂ))) *
              (∫ t in -T..T,
                Complex.exp (((σ : ℂ)+Complex.I*(t : ℂ))*(Real.log (X/(k : ℝ)) : ℂ)) /
                  ((σ : ℂ)+Complex.I*(t : ℂ)))‖ ≤ C*(N : ℝ)/T) := by
  refine ⟨64, by norm_num, fun N k hN hk1 hk4 T hT => ?_⟩
  intro X σ
  exact main_bound N k T X σ rfl rfl hN hk1 hk4 hT
