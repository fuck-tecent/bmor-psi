import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MellinAux4

/-!
Helpers for the MELLIN family, part 5: the conductor 1 term (`q1_term`).
-/

namespace GouB2

open MeasureTheory Set Filter

set_option maxHeartbeats 1000000 in
/-- The Fejer integral of `Ψ(χ,δ) Ψ(χ',δ)` for conductor 1: main term `N^2 Efun 2`. -/
theorem mel_q1_core (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4)
    (χ χ' : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive) (hχ' : χ'.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖(∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
          (Psi χ (cxi ξ / (N : ℂ)) * Psi χ' (cxi ξ / (N : ℂ)))) - (N : ℂ) ^ 2 * Efun 2‖ ≤
        C * ((N : ℝ) ^ (1 / 2 + η) * (N : ℝ)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := mel_fejer_bound hGRH η hη hη' χ hχ
  obtain ⟨C₂, hC₂, hb₂⟩ := mel_fejer_bound hGRH η hη hη' χ' hχ'
  have ha : 0 < Real.pi / 2 - 1 / 3 := by linarith [Real.pi_gt_three]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      g = fun y => (1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := ⟨_, rfl⟩
  have hga : ∀ y, g y = (1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := by
    intro y
    rw [hg]
  have hgi : Integrable g := by
    rw [hg]
    exact mel_g_integrable 4 _ ha
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∫ y : ℝ, g y := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact integral_nonneg (fun y => by rw [hga]; positivity)
  refine ⟨2 * (Real.exp 20 * (C₁ * G + C₂ * G + C₁ * G * (C₂ * G))) + 1, by positivity,
    fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℂ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (N : ℝ) ^ (1 / 2 + η) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRN : R ≤ N := by
    rw [hR]
    calc (N : ℝ) ^ (1 / 2 + η) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = 1 / (2 * (Real.pi : ℂ)) := ⟨_, rfl⟩
  have hcn : ‖c‖ ≤ 1 := by
    rw [hc, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  -- the two line integrals
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℝ → ℂ, A = fun ξ =>
      ∫ y : ℝ, mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ (sg η y) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ → ℂ, A = fun ξ =>
      ∫ y : ℝ, mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ' (sg η y) := ⟨_, rfl⟩
  have hA₁a : ∀ ξ, A₁ ξ = ∫ y : ℝ, mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ (sg η y) := by
    intro ξ
    rw [hA₁]
  have hA₂a : ∀ ξ, A₂ ξ = ∫ y : ℝ, mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ' (sg η y) := by
    intro ξ
    rw [hA₂]
  have hA₁m : Measurable A₁ := by
    rw [hA₁]
    exact ((mel_J_continuous hGRH η hη hη' χ hχ N hN).stronglyMeasurable.integral_prod_right').measurable
  have hA₂m : Measurable A₂ := by
    rw [hA₂]
    exact ((mel_J_continuous hGRH η hη hη' χ' hχ' N hN).stronglyMeasurable.integral_prod_right').measurable
  have hA₁b : ∀ ξ : ℝ, |ξ| ≤ 1 → ‖A₁ ξ‖ ≤ C₁ * R * G := by
    intro ξ hξ
    rw [hA₁a, hG, ← MeasureTheory.integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.const_mul _) (Eventually.of_forall fun y => ?_)
    have h := hb₁ N hN ξ hξ y
    rw [← hga, ← hR] at h
    exact h
  have hA₂b : ∀ ξ : ℝ, |ξ| ≤ 1 → ‖A₂ ξ‖ ≤ C₂ * R * G := by
    intro ξ hξ
    rw [hA₂a, hG, ← MeasureTheory.integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.const_mul _) (Eventually.of_forall fun y => ?_)
    have h := hb₂ N hN ξ hξ y
    rw [← hga, ← hR] at h
    exact h
  have hPsi₁ : ∀ ξ : ℝ, Psi χ (cxi ξ / (N : ℂ)) = (N : ℂ) / cxi ξ - c * A₁ ξ := by
    intro ξ
    have h2 := (Psi_mellin_aux hGRH η hη hη' 1 χ hχ (cxi ξ / (N : ℂ)) (mel_delta_pos ξ hN)).2
    rw [ite_eq_left rfl, one_div_div] at h2
    rw [h2, hA₁a, hc]
    unfold mel_gk
    ring
  have hPsi₂ : ∀ ξ : ℝ, Psi χ' (cxi ξ / (N : ℂ)) = (N : ℂ) / cxi ξ - c * A₂ ξ := by
    intro ξ
    have h2 := (Psi_mellin_aux hGRH η hη hη' 1 χ' hχ' (cxi ξ / (N : ℂ)) (mel_delta_pos ξ hN)).2
    rw [ite_eq_left rfl, one_div_div] at h2
    rw [h2, hA₂a, hc]
    unfold mel_gk
    ring
  -- main part and remainder
  have hcx := mel_continuous_cxi
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℂ, T = fun ξ =>
      ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (cxi ξ) ^ (-(2 : ℂ)) := ⟨_, rfl⟩
  have hTa : ∀ ξ, T ξ = ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (cxi ξ) ^ (-(2 : ℂ)) := by
    intro ξ
    rw [hT]
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun ξ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
      (c ^ 2 * (A₁ ξ * A₂ ξ) - (N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)) := ⟨_, rfl⟩
  have hDa : ∀ ξ, D ξ = ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
      (c ^ 2 * (A₁ ξ * A₂ ξ) - (N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)) := by
    intro ξ
    rw [hD]
  have hTc : Continuous T := by
    have h1 : Continuous (fun ξ : ℝ => (cxi ξ) ^ (-(2 : ℂ))) :=
      hcx.cpow continuous_const
        (fun ξ => Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [mel_cxi_re]; norm_num)))
    have h2 : Continuous (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ)) := by fun_prop
    rw [hT]
    exact h2.mul h1
  have hDm : Measurable D := by
    have h1 : Measurable (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ)) :=
      (by fun_prop : Continuous (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ))).measurable
    have h2 : Measurable (fun ξ : ℝ => (N : ℂ) / cxi ξ) :=
      (continuous_const.div₀ hcx (fun ξ => mel_cxi_ne_zero ξ)).measurable
    rw [hD]
    exact h1.mul (((hA₁m.mul hA₂m).const_mul _).sub ((h2.mul_const _).mul (hA₁m.add hA₂m)))
  have hPD : ∀ ξ : ℝ, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
      (Psi χ (cxi ξ / (N : ℂ)) * Psi χ' (cxi ξ / (N : ℂ))) = (N : ℂ) ^ 2 * T ξ + D ξ := by
    intro ξ
    have hne := mel_cxi_ne_zero ξ
    rw [hPsi₁, hPsi₂, hTa, hDa, Complex.cpow_neg, Complex.cpow_two]
    field_simp
    ring
  have hDb : ∀ ξ : ℝ, ξ ∈ Set.Ioc (-1 : ℝ) 1 →
      ‖D ξ‖ ≤ Real.exp 20 * (C₁ * G + C₂ * G + C₁ * G * (C₂ * G)) * (R * N) := by
    intro ξ hξ
    have hξ1 : |ξ| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
    have h1 : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [abs_nonneg ξ]
    have h2 : ‖Complex.exp (cxi ξ)‖ = Real.exp 20 := by
      rw [Complex.norm_exp, mel_cxi_re]
    have h3 := hA₁b ξ hξ1
    have h4 := hA₂b ξ hξ1
    have h5 : ‖(N : ℂ) / cxi ξ‖ ≤ N := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self hNpos.le (by linarith [mel_cxi_norm_ge ξ])
    have hn1 := norm_nonneg (A₁ ξ)
    have hn2 := norm_nonneg (A₂ ξ)
    have hcn0 := norm_nonneg c
    have h6 : ‖c ^ 2 * (A₁ ξ * A₂ ξ) - (N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)‖ ≤
        (C₁ * G + C₂ * G + C₁ * G * (C₂ * G)) * (R * N) := by
      have e1 : ‖c ^ 2 * (A₁ ξ * A₂ ξ)‖ ≤ (C₁ * R * G) * (C₂ * R * G) := by
        rw [norm_mul, norm_pow, norm_mul]
        have hc2 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ hcn0 hcn
        calc ‖c‖ ^ 2 * (‖A₁ ξ‖ * ‖A₂ ξ‖) ≤ 1 * ((C₁ * R * G) * (C₂ * R * G)) :=
              mul_le_mul hc2 (mul_le_mul h3 h4 hn2 (by positivity)) (by positivity) zero_le_one
          _ = (C₁ * R * G) * (C₂ * R * G) := one_mul _
      have e2 : ‖(N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)‖ ≤ N * (C₁ * R * G + C₂ * R * G) := by
        rw [norm_mul, norm_mul]
        have e3 : ‖A₁ ξ + A₂ ξ‖ ≤ C₁ * R * G + C₂ * R * G :=
          (norm_add_le _ _).trans (add_le_add h3 h4)
        calc ‖(N : ℂ) / cxi ξ‖ * ‖c‖ * ‖A₁ ξ + A₂ ξ‖ ≤ (N : ℝ) * 1 * (C₁ * R * G + C₂ * R * G) :=
              mul_le_mul (mul_le_mul h5 hcn hcn0 hNpos.le) e3 (norm_nonneg _) (by positivity)
          _ = N * (C₁ * R * G + C₂ * R * G) := by ring
      have e4 : (C₁ * R * G) * (C₂ * R * G) ≤ C₁ * G * (C₂ * G) * (R * N) := by
        have h7 : 0 ≤ C₁ * G * (C₂ * G) * R := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hRN h7]
      calc ‖c ^ 2 * (A₁ ξ * A₂ ξ) - (N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)‖
          ≤ ‖c ^ 2 * (A₁ ξ * A₂ ξ)‖ + ‖(N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)‖ := norm_sub_le _ _
        _ ≤ C₁ * G * (C₂ * G) * (R * N) + N * (C₁ * R * G + C₂ * R * G) := by linarith
        _ = (C₁ * G + C₂ * G + C₁ * G * (C₂ * G)) * (R * N) := by ring
    rw [hDa, norm_mul, norm_mul, h2]
    calc ‖((1 - |ξ| : ℝ) : ℂ)‖ * Real.exp 20 *
          ‖c ^ 2 * (A₁ ξ * A₂ ξ) - (N : ℂ) / cxi ξ * c * (A₁ ξ + A₂ ξ)‖
        ≤ 1 * Real.exp 20 * ((C₁ * G + C₂ * G + C₁ * G * (C₂ * G)) * (R * N)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h6 (norm_nonneg _)
            (by positivity)
      _ = Real.exp 20 * (C₁ * G + C₂ * G + C₁ * G * (C₂ * G)) * (R * N) := by ring
  have hDi : IntervalIntegrable D volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hDm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hDb))
  have hTi : IntervalIntegrable (fun ξ => (N : ℂ) ^ 2 * T ξ) volume (-1) 1 :=
    (hTc.const_mul _ : Continuous fun ξ => (N : ℂ) ^ 2 * T ξ).intervalIntegrable _ _
  have hE : Efun 2 = ∫ ξ in (-1 : ℝ)..1, T ξ := by
    rw [hT]
    rfl
  simp_rw [hPD]
  rw [intervalIntegral.integral_add hTi hDi, intervalIntegral.integral_const_mul, ← hE, add_sub_cancel_left]
  have hfin := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (f := D) (C := Real.exp 20 * (C₁ * G + C₂ * G + C₁ * G * (C₂ * G)) * (R * N))
    (fun ξ hξ => hDb ξ (by rwa [Set.uIoc_of_le (by norm_num)] at hξ))
  refine hfin.trans ?_
  have h8 : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [h8, ← hR]
  have h9 : 0 ≤ R * N := by positivity
  nlinarith

theorem q1_term_aux (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖Tq 1 N - (N : ℂ) ^ 2 * Efun 2‖ ≤ C * (N : ℝ) ^ (1 / 2 + ε) * (N : ℝ) := by
  classical
  intro ε hε
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε (1 / 8) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min hε (by norm_num)
  have hη' : η < 1 / 4 := by
    rw [hηdef]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηε : η ≤ ε := by rw [hηdef]; exact min_le_left _ _
  have hp1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  obtain ⟨C, hC, hb⟩ := mel_q1_core hGRH η hη hη' (1 : DirichletCharacter ℂ 1)
    (star (1 : DirichletCharacter ℂ 1)) hp1 (mel_star_primitive _ hp1)
  refine ⟨C, hC, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : Tq 1 N = Schi (1 : DirichletCharacter ℂ 1) N := by
    unfold Tq
    rw [dite_eq_right one_ne_zero, Finset.sum_eq_single (1 : DirichletCharacter ℂ 1)]
    · rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    · intro b _ hb
      exact absurd (DirichletCharacter.level_one b) hb
    · intro h
      exfalso
      apply h
      simp only [prim, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp1
  rw [hT]
  unfold Schi
  refine (hb N hN).trans ?_
  have h1 : (N : ℝ) ^ (1 / 2 + η) ≤ (N : ℝ) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2 : (N : ℝ) ^ (1 / 2 + η) * (N : ℝ) ≤ (N : ℝ) ^ (1 / 2 + ε) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  calc C * ((N : ℝ) ^ (1 / 2 + η) * (N : ℝ)) ≤ C * ((N : ℝ) ^ (1 / 2 + ε) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hC.le
    _ = C * (N : ℝ) ^ (1 / 2 + ε) * (N : ℝ) := by ring

end GouB2
