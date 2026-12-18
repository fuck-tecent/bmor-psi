import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace R094Aux

lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfact : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ)) * (1 - Complex.exp (Complex.I * ((b - a : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring
  rw [hfact, norm_mul, mul_comm Complex.I (a : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  let θ : ℝ := b - a
  have h1 : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).im = -Real.sin θ := by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h2]
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [mul_pow, sq_abs]
    nlinarith
  have hnorm_eq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
    have hnn1 : 0 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    nlinarith
  rw [hnorm_eq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : 2 * |θ / 2| = |a - b| := by
    dsimp only [θ]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    ring
  linarith

end R094Aux

theorem Conjectures.TriangleLogSaving.R094 : (∀ (T C0 : ℝ) (K P : ℕ) (γ1 γ2 : Fin P → ℝ) (c : Fin P → ℂ),
  10 ≤ T → 1 ≤ K → 0 ≤ C0 →
  (∀ p : Fin P, T ≤ γ1 p ∧ γ1 p ≤ T + (K : ℝ) ∧ T ≤ γ2 p ∧ γ2 p ≤ T + (K : ℝ)) →
  (∑ p : Fin P, ‖c p‖) ≤ C0 * (K : ℝ) * (Real.log T) ^ 2 →
  let B : ℝ → ℂ := fun L =>
    ∑ p : Fin P, c p * Complex.exp (Complex.I * ((L * (γ1 p + γ2 p) : ℝ) : ℂ))
  let Bt : ℝ → ℂ := fun L => Complex.exp (-Complex.I * ((2 * T * L : ℝ) : ℂ)) * B L
  (∀ L1 L2 : ℝ, ‖Bt L1 - Bt L2‖ ≤ 2 * C0 * ((K : ℝ) ^ 2) * (Real.log T) ^ 2 * |L1 - L2|) ∧
  (∀ L ∈ Set.Icc ((4 / 3 : ℝ) * Real.log T) ((5 / 3 : ℝ) * Real.log T),
    let M : ℕ := max 1 ⌈(K : ℝ) * (Real.log T) ^ 2 / 3⌉₊
    ∃ m : Fin (M + 1),
      let Lm : ℝ := (4 / 3 : ℝ) * Real.log T + ((m.1 : ℝ) / (M : ℝ)) * ((1 / 3 : ℝ) * Real.log T)
      ‖B L‖ ≤ ‖B Lm‖ + C0 * (K : ℝ) * Real.log T)) := by
  intro T C0 K P γ1 γ2 c hT hK hC0 hγ hc B Bt
  have hBt_eq : ∀ L : ℝ, Bt L =
      ∑ p : Fin P, c p * Complex.exp (Complex.I * ((L * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) := by
    intro L
    dsimp only [Bt, B]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hexp : Complex.exp (-Complex.I * ((2 * T * L : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((L * (γ1 p + γ2 p) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((L * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (-Complex.I * ((2 * T * L : ℝ) : ℂ)) *
            (c p * Complex.exp (Complex.I * ((L * (γ1 p + γ2 p) : ℝ) : ℂ)))
        = c p * (Complex.exp (-Complex.I * ((2 * T * L : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((L * (γ1 p + γ2 p) : ℝ) : ℂ))) := by ring
      _ = c p * Complex.exp (Complex.I * ((L * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) := by rw [hexp]
  have hlip : ∀ L1 L2 : ℝ, ‖Bt L1 - Bt L2‖ ≤ 2 * C0 * ((K : ℝ) ^ 2) * (Real.log T) ^ 2 * |L1 - L2| := by
    intro L1 L2
    rw [hBt_eq L1, hBt_eq L2, ← Finset.sum_sub_distrib]
    have hpt : ∀ p : Fin P,
        ‖c p * Complex.exp (Complex.I * ((L1 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) -
         c p * Complex.exp (Complex.I * ((L2 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ))‖ ≤
        ‖c p‖ * (2 * (K : ℝ) * |L1 - L2|) := by
      intro p
      rw [← mul_sub, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hα_nn : 0 ≤ γ1 p + γ2 p - 2 * T := by linarith [(hγ p).1, (hγ p).2.2.1]
      have hα_le : γ1 p + γ2 p - 2 * T ≤ 2 * (K : ℝ) := by linarith [(hγ p).2.1, (hγ p).2.2.2]
      calc ‖Complex.exp (Complex.I * ((L1 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((L2 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ))‖
          ≤ |L1 * (γ1 p + γ2 p - 2 * T) - L2 * (γ1 p + γ2 p - 2 * T)| :=
            R094Aux.norm_exp_I_sub_le _ _
        _ = |L1 - L2| * (γ1 p + γ2 p - 2 * T) := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hα_nn]
        _ ≤ |L1 - L2| * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hα_le (abs_nonneg _)
        _ = 2 * (K : ℝ) * |L1 - L2| := by ring
    calc ‖∑ p : Fin P, (c p * Complex.exp (Complex.I * ((L1 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) -
            c p * Complex.exp (Complex.I * ((L2 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)))‖
        ≤ ∑ p : Fin P, ‖c p * Complex.exp (Complex.I * ((L1 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ)) -
            c p * Complex.exp (Complex.I * ((L2 * (γ1 p + γ2 p - 2 * T) : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p : Fin P, ‖c p‖ * (2 * (K : ℝ) * |L1 - L2|) := Finset.sum_le_sum fun p _ => hpt p
      _ = (∑ p : Fin P, ‖c p‖) * (2 * (K : ℝ) * |L1 - L2|) := by rw [← Finset.sum_mul]
      _ ≤ (C0 * (K : ℝ) * (Real.log T) ^ 2) * (2 * (K : ℝ) * |L1 - L2|) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 * C0 * ((K : ℝ) ^ 2) * (Real.log T) ^ 2 * |L1 - L2| := by ring
  refine ⟨hlip, ?_⟩
  intro L hL M
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge : (K : ℝ) * (Real.log T) ^ 2 / 3 ≤ (M : ℝ) := by
    have h1 : (K : ℝ) * (Real.log T) ^ 2 / 3 ≤ (⌈(K : ℝ) * (Real.log T) ^ 2 / 3⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈(K : ℝ) * (Real.log T) ^ 2 / 3⌉₊ : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  let h : ℝ := (1 / 3 : ℝ) * Real.log T
  have hh_pos : 0 < h := by positivity
  let t : ℝ := (L - (4 / 3 : ℝ) * Real.log T) / h * (M : ℝ)
  have ht_nn : 0 ≤ t := by
    dsimp only [t, h]
    have h1 : 0 ≤ L - (4 / 3 : ℝ) * Real.log T := by linarith [hL.1]
    positivity
  have ht_le : t ≤ (M : ℝ) := by
    have h1 : (L - (4 / 3 : ℝ) * Real.log T) / h ≤ 1 := by
      rw [div_le_one hh_pos]
      dsimp only [h]; linarith [hL.2]
    calc t = ((L - (4 / 3 : ℝ) * Real.log T) / h) * (M : ℝ) := rfl
      _ ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = (M : ℝ) := one_mul _
  let k : ℕ := ⌊t + 1 / 2⌋₊
  have hk_lt : k < M + 1 := by
    dsimp only [k]
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  have htk : |t - (k : ℝ)| ≤ 1 / 2 := by
    have h1 : (k : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
    have h2 : t + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  intro Lm
  have hdiff : |L - Lm| ≤ Real.log T / (6 * (M : ℝ)) := by
    have heq : L - Lm = (t - (k : ℝ)) * (h / (M : ℝ)) := by
      dsimp only [Lm, t, h]
      field_simp [hlogT_pos.ne', hM_pos.ne']
      ring
    rw [heq, abs_mul, abs_of_pos (div_pos hh_pos hM_pos)]
    calc |t - (k : ℝ)| * (h / (M : ℝ))
        ≤ (1 / 2 : ℝ) * (h / (M : ℝ)) := mul_le_mul_of_nonneg_right htk (div_pos hh_pos hM_pos).le
      _ = Real.log T / (6 * (M : ℝ)) := by dsimp only [h]; ring
  have hnorm_Bt : ∀ x : ℝ, ‖Bt x‖ = ‖B x‖ := by
    intro x
    dsimp only [Bt]
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (-Complex.I * ((2 * T * x : ℝ) : ℂ))‖ = 1 := by
      have harg : -Complex.I * ((2 * T * x : ℝ) : ℂ) = (((-(2 * T * x) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul]
  have hlip_bd : ‖Bt L - Bt Lm‖ ≤ C0 * (K : ℝ) * Real.log T := by
    calc ‖Bt L - Bt Lm‖
        ≤ 2 * C0 * ((K : ℝ) ^ 2) * (Real.log T) ^ 2 * |L - Lm| := hlip L Lm
      _ ≤ 2 * C0 * ((K : ℝ) ^ 2) * (Real.log T) ^ 2 * (Real.log T / (6 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (C0 * (K : ℝ) * Real.log T) * (((K : ℝ) * (Real.log T) ^ 2 / 3) / (M : ℝ)) := by
          field_simp [hM_pos.ne']; ring
      _ ≤ (C0 * (K : ℝ) * Real.log T) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_one hM_pos).mpr hM_ge
      _ = C0 * (K : ℝ) * Real.log T := mul_one _
  calc ‖B L‖ = ‖Bt L‖ := (hnorm_Bt L).symm
    _ = ‖Bt Lm + (Bt L - Bt Lm)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Bt Lm‖ + ‖Bt L - Bt Lm‖ := norm_add_le _ _
    _ = ‖B Lm‖ + ‖Bt L - Bt Lm‖ := by rw [hnorm_Bt Lm]
    _ ≤ ‖B Lm‖ + C0 * (K : ℝ) * Real.log T := add_le_add le_rfl hlip_bd
