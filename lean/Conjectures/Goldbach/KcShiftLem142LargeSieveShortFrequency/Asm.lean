import Mathlib
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Perron
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Plateau
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Schur

/-!
Region S3 of the kernel plan: the plateau test function of a dyadic range, the identification of
the Schur kernel with the smooth twisted character sum, and the row sums of the kernel.
-/

namespace KcKer

open Complex MeasureTheory GoldbachR581
open scoped ContDiff

/-- test function attached to the dyadic range (M, 2M] -/
noncomputable def Wt (M : ℝ) : ℝ → ℝ := wt (Real.log M) (Real.log (2 * M)) 1

theorem Wt_props : ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ M : ℝ, 3 ≤ M →
    ContDiff ℝ ∞ (Wt M) ∧ tsupport (Wt M) ⊆ Set.Icc (Real.log M - 1) (Real.log (2 * M) + 1) ∧
      0 < Real.log M - 1 ∧ Real.log M - 1 ≤ Real.log (2 * M) + 1 ∧
      (∀ y, 0 ≤ Wt M y) ∧ (∀ y, Real.log M ≤ y → y ≤ Real.log (2 * M) → Wt M y = 1) ∧
      Ch3 (Wt M) ≤ A₀ := by
  obtain ⟨C₃, hC₃, h3⟩ := wt_deriv3
  refine ⟨3 + C₃, by linarith, ?_⟩
  intro M hM
  have hM0 : 0 < M := by linarith
  have hlog : Real.log (2 * M) = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hαβ : Real.log M ≤ Real.log (2 * M) := by rw [hlog]; linarith
  have h1M : 1 < Real.log M := by
    rw [Real.lt_log_iff_exp_lt hM0]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨wt_contDiff _ _ _, wt_tsupport one_pos hαβ, by linarith, by linarith,
    fun y => (wt_mem_Icc one_pos hαβ y).1, fun y h1 h2 => wt_eq_one one_pos h1 h2, ?_⟩
  have i1 := wt_integral_norm_le (δ := 1) one_pos hαβ
  have i2 := h3 _ _ 1 hαβ one_pos
  rw [one_pow, div_one] at i2
  unfold Ch3 Wt
  linarith

theorem twc_measurable {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    Measurable (fun τ : ℝ => twc ψ τ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [twc, ite_true]
    exact measurable_const
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hc : Continuous (fun τ : ℝ => ψ (n : ZMod q) * (n : ℂ) ^ (I * (τ : ℂ))) := by
      refine continuous_const.mul ?_
      exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
    have he : (fun τ : ℝ => twc ψ τ n) = fun τ : ℝ => ψ (n : ZMod q) * (n : ℂ) ^ (I * (τ : ℂ)) := by
      funext τ
      simp only [twc, hn.ne', ite_false]
    rw [he]
    exact hc.measurable

theorem twc_norm_le {q : ℕ} (ψ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ‖twc ψ τ n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twc]
  · simp only [twc, hn.ne', ite_false]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
    have h1 : (I * (τ : ℂ)).re = 0 := by simp
    rw [h1, Real.rpow_zero, mul_one]
    exact ψ.norm_le_one _

/-- The Schur kernel of two twisted characters is a twisted character. -/
theorem twc_kernel {q : ℕ} [NeZero q] (ψ ψ' : DirichletCharacter ℂ q) (τ τ' : ℝ) (n : ℕ) :
    twc ψ τ n * (starRingEnd ℂ) (twc ψ' τ' n) = twc (ψ * ψ'⁻¹) (τ - τ') n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twc]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [twc, hn.ne', ite_false]
    have hconj : (starRingEnd ℂ) ((n : ℂ) ^ (I * (τ' : ℂ))) = (n : ℂ) ^ (-(I * (τ' : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_conj,
        map_mul, ← Complex.natCast_log, Complex.conj_ofReal, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 1
      ring
    have hchar : (starRingEnd ℂ) (ψ' (n : ZMod q)) = ψ'⁻¹ (n : ZMod q) :=
      MulChar.star_apply' ψ' _
    have hpow : (n : ℂ) ^ (I * ((τ - τ' : ℝ) : ℂ)) =
        (n : ℂ) ^ (I * (τ : ℂ)) * (n : ℂ) ^ (-(I * (τ' : ℂ))) := by
      rw [← Complex.cpow_add _ _ hn0]
      congr 1
      push_cast
      ring
    rw [map_mul, hconj, hchar, MulChar.mul_apply, hpow]
    ring

/-- The Schur kernel with the plateau weight is the smooth twisted character sum. -/
theorem kernel_eq_Gs {q : ℕ} [NeZero q] (ψ ψ' : DirichletCharacter ℂ q) (τ τ' : ℝ)
    (h : ℝ → ℝ) (J : Finset ℕ) (hJ : ∀ n : ℕ, n ∉ J → h (Real.log (n : ℝ)) = 0) :
    sG J (fun n : ℕ => h (Real.log (n : ℝ))) (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) =>
      twc ψ τ n) ψ ψ' τ τ' = Gs (ψ * ψ'⁻¹) (τ - τ') h := by
  unfold sG Gs
  rw [tsum_eq_sum (s := J) (fun n hn => by rw [hJ n hn]; simp)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← twc_kernel ψ ψ' τ τ' n]
  ring

/-- Row sums of the Schur kernel: a diagonal main term and a power-saving remainder. -/
theorem row_sum_bound : ∃ C A₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ ∀ (q : ℕ) [NeZero q] (M : ℝ), 3 ≤ M →
    ∀ D : ℝ, 0 ≤ D → ∀ (T₀ : ℝ) (T : DirichletCharacter ℂ q → Set ℝ),
      (∀ ψ, MeasurableSet (T ψ)) → (∀ ψ, T ψ ⊆ Set.Icc T₀ (T₀ + D)) →
      ∀ J : Finset ℕ, (∀ n : ℕ, n ∉ J → Wt M (Real.log (n : ℝ)) = 0) →
      ∀ ψ : DirichletCharacter ℂ q, ∀ τ ∈ T ψ,
        ∑ ψ' : DirichletCharacter ℂ q, ∫ τ' in T ψ',
          ‖sG J (fun n : ℕ => Wt M (Real.log (n : ℝ)))
            (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => twc ψ τ n) ψ ψ' τ τ'‖ ≤
          A₀ * Real.exp (Real.log (2 * M) + 1) * (2 * Real.pi) +
            C * A₀ * Real.exp (3 / 4 * (Real.log (2 * M) + 1)) *
              ((q : ℝ) * (2 + D)) ^ (1 / 1000 : ℝ) *
              ∑ ψ' : DirichletCharacter ℂ q, volume.real (T ψ') := by
  classical
  obtain ⟨C, hC, hker⟩ := kernel_bound (1 / 1000) (by norm_num) (by norm_num)
  obtain ⟨A₀, hA₀, hW⟩ := Wt_props
  refine ⟨C, A₀, hC, hA₀, ?_⟩
  intro q _ M hM D hD T₀ T hTm hTs J hJ ψ τ hτ
  obtain ⟨hWs, hWsupp, ha, hab, hW0, hW1, hCh⟩ := hW M hM
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.log (2 * M) + 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = A₀ * Real.exp b := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C * A₀ * Real.exp (3 / 4 * b) *
      ((q : ℝ) * (2 + D)) ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hb, ← hP, ← hE]
  rw [← hb] at hWsupp hab
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hpair : ∀ ψ' : DirichletCharacter ℂ q, ∀ τ' ∈ T ψ',
      ‖sG J (fun n : ℕ => Wt M (Real.log (n : ℝ)))
        (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => twc ψ τ n) ψ ψ' τ τ'‖ ≤
        (if ψ' = ψ then P * (2 * (1 + (τ - τ') ^ 2)⁻¹) else 0) + E := by
    intro ψ' τ' hτ'
    rw [kernel_eq_Gs ψ ψ' τ τ' (Wt M) J hJ]
    have hk := hker q (ψ * ψ'⁻¹) (τ - τ') (Wt M) hWs _ _ hWsupp ha hab
    have hv : |τ - τ'| ≤ D := by
      have h1 := hTs ψ hτ
      have h2 := hTs ψ' hτ'
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hErr : C * Ch3 (Wt M) * Real.exp (3 / 4 * b) *
        ((q : ℝ) * (2 + |τ - τ'|)) ^ (1 / 1000 : ℝ) ≤ E := by
      rw [hE]
      have hb1 : ((q : ℝ) * (2 + |τ - τ'|)) ^ (1 / 1000 : ℝ) ≤
          ((q : ℝ) * (2 + D)) ^ (1 / 1000 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hq0 (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) hq0) (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCh hC.le)
        (Real.exp_pos _).le) hb1 (Real.rpow_nonneg (mul_nonneg hq0 (by positivity)) _)
        (by positivity)
    have hmain : ‖resq (ψ * ψ'⁻¹) * laplaceTransform (Wt M) (1 + I * ((τ - τ' : ℝ) : ℂ))‖ ≤
        if ψ' = ψ then P * (2 * (1 + (τ - τ') ^ 2)⁻¹) else 0 := by
      by_cases h : ψ' = ψ
      · rw [if_pos h, norm_mul]
        have h1 := resq_norm_le (ψ * ψ'⁻¹)
        have h2 := main_term_bound hWs hWsupp hab (τ - τ')
        have h3 : (0 : ℝ) ≤ 2 * (1 + (τ - τ') ^ 2)⁻¹ := by positivity
        have h4 : Ch3 (Wt M) * Real.exp b * (2 * (1 + (τ - τ') ^ 2)⁻¹) ≤
            P * (2 * (1 + (τ - τ') ^ 2)⁻¹) := by
          rw [hP]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCh (Real.exp_pos _).le) h3
        calc ‖resq (ψ * ψ'⁻¹)‖ * ‖laplaceTransform (Wt M) (1 + I * ((τ - τ' : ℝ) : ℂ))‖
            ≤ 1 * (Ch3 (Wt M) * Real.exp b * (2 * (1 + (τ - τ') ^ 2)⁻¹)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
          _ ≤ P * (2 * (1 + (τ - τ') ^ 2)⁻¹) := by rw [one_mul]; exact h4
      · rw [if_neg h]
        have hne : ψ * ψ'⁻¹ ≠ 1 := by
          intro h1
          exact h (mul_inv_eq_one.mp h1).symm
        have h0 : resq (ψ * ψ'⁻¹) = 0 := by
          unfold resq
          rw [if_neg hne]
        rw [h0, zero_mul, norm_zero]
    calc ‖Gs (ψ * ψ'⁻¹) (τ - τ') (Wt M)‖
        = ‖(Gs (ψ * ψ'⁻¹) (τ - τ') (Wt M) -
            resq (ψ * ψ'⁻¹) * laplaceTransform (Wt M) (1 + I * ((τ - τ' : ℝ) : ℂ))) +
            resq (ψ * ψ'⁻¹) * laplaceTransform (Wt M) (1 + I * ((τ - τ' : ℝ) : ℂ))‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖Gs (ψ * ψ'⁻¹) (τ - τ') (Wt M) -
            resq (ψ * ψ'⁻¹) * laplaceTransform (Wt M) (1 + I * ((τ - τ' : ℝ) : ℂ))‖ +
          ‖resq (ψ * ψ'⁻¹) * laplaceTransform (Wt M) (1 + I * ((τ - τ' : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ E + (if ψ' = ψ then P * (2 * (1 + (τ - τ') ^ 2)⁻¹) else 0) :=
          (add_le_add (hk.trans hErr) hmain)
      _ = (if ψ' = ψ then P * (2 * (1 + (τ - τ') ^ 2)⁻¹) else 0) + E := add_comm _ _
  have hg1 : Integrable (fun τ' : ℝ => P * (2 * (1 + (τ - τ') ^ 2)⁻¹)) :=
    ((integrable_inv_one_add_sq.comp_sub_left τ).const_mul 2).const_mul P
  have hint : ∀ ψ' : DirichletCharacter ℂ q,
      ∫ τ' in T ψ', ‖sG J (fun n : ℕ => Wt M (Real.log (n : ℝ)))
        (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => twc ψ τ n) ψ ψ' τ τ'‖ ≤
        (if ψ' = ψ then P * (2 * Real.pi) else 0) + E * volume.real (T ψ') := by
    intro ψ'
    haveI : IsFiniteMeasure (volume.restrict (T ψ')) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (hTs ψ')) measure_Icc_lt_top⟩
    have hgi1 : Integrable (fun τ' : ℝ => if ψ' = ψ then P * (2 * (1 + (τ - τ') ^ 2)⁻¹) else 0)
        (volume.restrict (T ψ')) := by
      by_cases h : ψ' = ψ
      · simp only [h, ite_true]
        exact hg1.restrict
      · simp only [h, ite_false]
        exact integrable_zero _ _ _
    have h1 : ∫ τ' in T ψ', ‖sG J (fun n : ℕ => Wt M (Real.log (n : ℝ)))
        (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => twc ψ τ n) ψ ψ' τ τ'‖ ≤
        ∫ τ' in T ψ', ((if ψ' = ψ then P * (2 * (1 + (τ - τ') ^ 2)⁻¹) else 0) + E) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (hgi1.add (integrable_const E)) (ae_restrict_of_forall_mem (hTm ψ') (hpair ψ'))
    refine h1.trans ?_
    rw [integral_add hgi1 (integrable_const E), setIntegral_const, smul_eq_mul, mul_comm _ E]
    refine add_le_add ?_ (le_refl _)
    by_cases h : ψ' = ψ
    · simp only [h, ite_true]
      calc ∫ τ' in T ψ, P * (2 * (1 + (τ - τ') ^ 2)⁻¹)
          ≤ ∫ τ' : ℝ, P * (2 * (1 + (τ - τ') ^ 2)⁻¹) :=
            setIntegral_le_integral hg1 (Filter.Eventually.of_forall (fun τ' =>
              mul_nonneg hP0 (by positivity)))
        _ = P * (2 * Real.pi) := by
            rw [integral_const_mul, integral_const_mul,
              integral_sub_left_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) volume τ,
              integral_univ_inv_one_add_sq]
    · simp only [h, ite_false, integral_zero, le_refl]
  calc ∑ ψ' : DirichletCharacter ℂ q, ∫ τ' in T ψ',
        ‖sG J (fun n : ℕ => Wt M (Real.log (n : ℝ)))
          (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => twc ψ τ n) ψ ψ' τ τ'‖
      ≤ ∑ ψ' : DirichletCharacter ℂ q,
          ((if ψ' = ψ then P * (2 * Real.pi) else 0) + E * volume.real (T ψ')) :=
        Finset.sum_le_sum (fun ψ' _ => hint ψ')
    _ = P * (2 * Real.pi) + E * ∑ ψ' : DirichletCharacter ℂ q, volume.real (T ψ') := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
          ← Finset.mul_sum]

end KcKer
