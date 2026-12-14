import Mathlib
import Main
import Conjectures.Goldbach.Hildebrand1986SmoothNumbersUniformDickman.DickmanAbel
import Conjectures.Goldbach.Hildebrand1986SmoothNumbersUniformDickman.SmoothIdentities

namespace Conjectures.Goldbach.Hildebrand1986Aux

open Filter MeasureTheory Set Topology
open scoped BigOperators Classical
open OAI.Erdos970.NumberTheoryLean.Dickman

/-! ### Part 5: Inductive step-1/2 iteration and main Hildebrand (1986) theorem -/

private noncomputable def alpha (y : ℕ) (x : ℝ) : ℝ :=
  psiSmooth y x / (x * rho (Real.log x / Real.log (y : ℝ)))

private noncomputable def M_sup (y : ℕ) (u : ℝ) : ℝ :=
  sSup (alpha y '' Set.Icc (y : ℝ) ((y : ℝ) ^ u))

private noncomputable def m_inf (y : ℕ) (u : ℝ) : ℝ :=
  sInf (alpha y '' Set.Icc (y : ℝ) ((y : ℝ) ^ u))

private lemma alpha_nonneg {y : ℕ} {x : ℝ} (hx : 0 < x) : 0 ≤ alpha y x :=
  div_nonneg (psiSmooth_nonneg y x) (mul_pos hx (rho_pos _)).le

private lemma alpha_set_nonempty {y : ℕ} {u : ℝ} (hy : 2 ≤ y) (hu : 1 ≤ u) :
    (alpha y '' Set.Icc (y : ℝ) ((y : ℝ) ^ u)).Nonempty := by
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  have hle : (y : ℝ) ≤ (y : ℝ) ^ u := by
    calc
      (y : ℝ) = (y : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (y : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le hy1 hu
  exact ⟨alpha y (y : ℝ), (y : ℝ), ⟨le_rfl, hle⟩, rfl⟩

private lemma alpha_set_bddBelow {y : ℕ} {u : ℝ} (hy : 2 ≤ y) :
    BddBelow (alpha y '' Set.Icc (y : ℝ) ((y : ℝ) ^ u)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  exact alpha_nonneg (lt_of_lt_of_le hy0 ht.1)

private lemma alpha_set_bddAbove {y : ℕ} {u : ℝ} (hy : 2 ≤ y) :
    BddAbove (alpha y '' Set.Icc (y : ℝ) ((y : ℝ) ^ u)) := by
  refine ⟨1 / rho u, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
  have htu : Real.log t / Real.log (y : ℝ) ≤ u := by
    rw [div_le_iff₀ hly]
    have h1 := Real.log_le_log ht0 ht.2
    rwa [Real.log_rpow (by linarith)] at h1
  have hrho_ge : rho u ≤ rho (Real.log t / Real.log (y : ℝ)) := rho_antitone htu
  have hrho_pos : 0 < rho u := rho_pos u
  unfold alpha
  calc
    psiSmooth y t / (t * rho (Real.log t / Real.log (y : ℝ)))
        ≤ t / (t * rho u) :=
          div_le_div₀ ht0.le (psiSmooth_le_self ht0.le) (mul_pos ht0 hrho_pos)
            (mul_le_mul_of_nonneg_left hrho_ge ht0.le)
    _ = 1 / rho u := by field_simp [ht0.ne', hrho_pos.ne']

private lemma alpha_le_M_sup {y : ℕ} {u x : ℝ} (hy : 2 ≤ y)
    (hx1 : (y : ℝ) ≤ x) (hx2 : x ≤ (y : ℝ) ^ u) :
    alpha y x ≤ M_sup y u :=
  le_csSup (alpha_set_bddAbove hy) ⟨x, ⟨hx1, hx2⟩, rfl⟩

private lemma m_inf_le_alpha {y : ℕ} {u x : ℝ} (hy : 2 ≤ y)
    (hx1 : (y : ℝ) ≤ x) (hx2 : x ≤ (y : ℝ) ^ u) :
    m_inf y u ≤ alpha y x :=
  csInf_le (alpha_set_bddBelow hy) ⟨x, ⟨hx1, hx2⟩, rfl⟩

private lemma m_inf_nonneg {y : ℕ} {u : ℝ} (hy : 2 ≤ y) (hu : 1 ≤ u) : 0 ≤ m_inf y u := by
  refine le_csInf (alpha_set_nonempty hy hu) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  exact alpha_nonneg (lt_of_lt_of_le hy0 ht.1)

private lemma m_inf_le_M_sup {y : ℕ} {u : ℝ} (hy : 2 ≤ y) (hu : 1 ≤ u) :
    m_inf y u ≤ M_sup y u := by
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  have hle : (y : ℝ) ≤ (y : ℝ) ^ u :=
    (Real.rpow_one (y : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hy1 hu)
  exact (m_inf_le_alpha hy le_rfl hle).trans (alpha_le_M_sup hy le_rfl hle)

private lemma M_sup_mono {y : ℕ} {u₁ u₂ : ℝ} (hy : 2 ≤ y) (hu₁ : 1 ≤ u₁) (hle : u₁ ≤ u₂) :
    M_sup y u₁ ≤ M_sup y u₂ := by
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  refine csSup_le_csSup (alpha_set_bddAbove hy) (alpha_set_nonempty hy hu₁) ?_
  exact Set.image_mono (Set.Icc_subset_Icc_right (Real.rpow_le_rpow_of_exponent_le hy1 hle))

private lemma m_inf_anti {y : ℕ} {u₁ u₂ : ℝ} (hy : 2 ≤ y) (hu₁ : 1 ≤ u₁) (hle : u₁ ≤ u₂) :
    m_inf y u₂ ≤ m_inf y u₁ := by
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  refine csInf_le_csInf (alpha_set_bddBelow hy) (alpha_set_nonempty hy hu₁) ?_
  exact Set.image_mono (Set.Icc_subset_Icc_right (Real.rpow_le_rpow_of_exponent_le hy1 hle))

private lemma psiSmooth_le_max_M_sup {y : ℕ} {u t : ℝ} (hy : 2 ≤ y)
    (ht1 : 1 ≤ t) (ht2 : t ≤ (y : ℝ) ^ u) :
    psiSmooth y t ≤ max 1 (M_sup y u) * t * rho (Real.log t / Real.log (y : ℝ)) := by
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have ht0 : 0 < t := by linarith
  by_cases hty : t ≤ (y : ℝ)
  · have hv : Real.log t / Real.log (y : ℝ) ≤ 1 :=
      (div_le_one hly).mpr (Real.log_le_log ht0 hty)
    rw [rho_initial hv, mul_one]
    have h1 : psiSmooth y t ≤ t := psiSmooth_le_self ht0.le
    have hM1 : (1 : ℝ) ≤ max 1 (M_sup y u) := le_max_left _ _
    nlinarith
  · have hty' : (y : ℝ) ≤ t := le_of_not_ge hty
    have h1 : alpha y t ≤ max 1 (M_sup y u) := (alpha_le_M_sup hy hty' ht2).trans (le_max_right _ _)
    unfold alpha at h1
    have hden : 0 < t * rho (Real.log t / Real.log (y : ℝ)) := mul_pos ht0 (rho_pos _)
    have h2 := (div_le_iff₀ hden).mp h1
    linarith

private lemma hildebrand_term1_bound {y : ℕ} {u_hi w x : ℝ} (hy : 16 ≤ y)
    (hw : 2 ≤ w) (hw_hi : w ≤ u_hi) (hx_eq : x = (y : ℝ) ^ w)
    (hη : 6 * Real.log (w + 6) / Real.log (y : ℝ) ≤ 1 / 4) :
    ∫ t in (1 : ℝ)..x, psiSmooth y t / t ≤
      (4 / 3 : ℝ) * max 1 (M_sup y u_hi) * x * rho w := by
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have hx1 : 1 ≤ x := by
    rw [hx_eq]
    exact Real.one_le_rpow hy1.le (by linarith)
  have hx0 : 0 < x := by linarith
  have hxy : (y : ℝ) ≤ x := by
    rw [hx_eq]
    exact (Real.rpow_one (y : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith))
  have hx_uhi : x ≤ (y : ℝ) ^ u_hi := by
    rw [hx_eq]
    exact Real.rpow_le_rpow_of_exponent_le hy1.le hw_hi
  have hw_eq : Real.log x / Real.log (y : ℝ) = w := by
    rw [hx_eq, Real.log_rpow hy0, mul_div_cancel_right₀ w hly.ne']
  let M : ℝ := max 1 (M_sup y u_hi)
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_left 1 _)
  have hint_lhs : IntervalIntegrable (fun t : ℝ => psiSmooth y t / t) volume 1 x :=
    (hildebrand_log_sum_integral hx1).1
  have hcont_rhs : ContinuousOn (fun t : ℝ => M * rho w * x ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) (Set.Icc 1 x) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1]))
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) x,
      psiSmooth y t / t ≤ M * rho w * x ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hpsi_t := psiSmooth_le_max_M_sup (by omega : 2 ≤ y) ht.1 (ht.2.trans hx_uhi)
    have hdiv : psiSmooth y t / t ≤ M * rho (Real.log t / Real.log (y : ℝ)) := by
      rw [div_le_iff₀ ht0]
      linarith
    have hv0 : 0 ≤ Real.log t / Real.log (y : ℝ) := div_nonneg (Real.log_nonneg ht.1) hly.le
    have hvw : Real.log t / Real.log (y : ℝ) ≤ w := by
      rw [← hw_eq]
      exact div_le_div_of_nonneg_right (Real.log_le_log ht0 ht.2) hly.le
    have hrho_le := rho_ratio_exp_bound hv0 hvw
    rw [max_eq_left (by linarith : 1 ≤ w)] at hrho_le
    have hsub : w - Real.log t / Real.log (y : ℝ) = Real.log (x / t) / Real.log (y : ℝ) := by
      rw [← hw_eq, Real.log_div hx0.ne' ht0.ne']
      ring
    rw [hsub] at hrho_le
    have hexp_le : Real.exp (6 * Real.log (w + 6) * (Real.log (x / t) / Real.log (y : ℝ))) ≤
        (x / t) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos (div_pos hx0 ht0)]
      apply Real.exp_le_exp.mpr
      have hlog_nn : 0 ≤ Real.log (x / t) := Real.log_nonneg ((one_le_div ht0).mpr ht.2)
      have heq : 6 * Real.log (w + 6) * (Real.log (x / t) / Real.log (y : ℝ)) =
          (6 * Real.log (w + 6) / Real.log (y : ℝ)) * Real.log (x / t) := by ring
      rw [heq, mul_comm (Real.log (x / t))]
      exact mul_le_mul_of_nonneg_right hη hlog_nn
    have hpow_split : (x / t) ^ (1 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow hx0.le ht0.le, div_eq_mul_inv, Real.rpow_neg ht0.le]
    calc
      psiSmooth y t / t ≤ M * rho (Real.log t / Real.log (y : ℝ)) := hdiv
      _ ≤ M * (rho w * (x / t) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hrho_le.trans (mul_le_mul_of_nonneg_left hexp_le (rho_nonneg w))) hM_nn
      _ = M * rho w * x ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by rw [hpow_split]; ring
  have h1 : (∫ t in (1 : ℝ)..x, psiSmooth y t / t) ≤
      ∫ t in (1 : ℝ)..x, M * rho w * x ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) :=
    intervalIntegral.integral_mono_on hx1 hint_lhs (hcont_rhs.intervalIntegrable_of_Icc hx1) hpt
  rw [intervalIntegral.integral_const_mul] at h1
  have hint_pow : (∫ t in (1 : ℝ)..x, t ^ (-(1 / 4 : ℝ))) = (4 / 3 : ℝ) * (x ^ (3 / 4 : ℝ) - 1) := by
    let G : ℝ → ℝ := fun t => (4 / 3 : ℝ) * t ^ (3 / 4 : ℝ)
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt G (t ^ (-(1 / 4 : ℝ))) t := by
      intro t ht
      rw [Set.uIcc_of_le hx1] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h := (Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl ht0.ne')).const_mul (4 / 3 : ℝ)
      have hval : (4 / 3 : ℝ) * ((3 / 4 : ℝ) * t ^ ((3 / 4 : ℝ) - 1)) = t ^ (-(1 / 4 : ℝ)) := by
        have : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
        rw [this]; ring
      rwa [hval] at h
    have hc : ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.uIcc (1 : ℝ) x) := by
      rw [Set.uIcc_of_le hx1]
      exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    dsimp only [G]
    rw [Real.one_rpow]
    ring
  rw [hint_pow] at h1
  have hle_rhs : M * rho w * x ^ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * (x ^ (3 / 4 : ℝ) - 1)) ≤
      (4 / 3 : ℝ) * M * x * rho w := by
    have hsub_le : x ^ (3 / 4 : ℝ) - 1 ≤ x ^ (3 / 4 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsub_le (by norm_num : (0 : ℝ) ≤ 4 / 3))
      (mul_nonneg (mul_nonneg hM_nn (rho_nonneg w)) (Real.rpow_nonneg hx0.le (1 / 4 : ℝ)))
    have hpow_x : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx0, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    calc
      M * rho w * x ^ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * (x ^ (3 / 4 : ℝ) - 1))
          ≤ M * rho w * x ^ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * x ^ (3 / 4 : ℝ)) := hmul
      _ = (4 / 3 : ℝ) * M * (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) * rho w := by ring
      _ = (4 / 3 : ℝ) * M * x * rho w := by rw [hpow_x]
  exact h1.trans hle_rhs

private lemma hildebrand_term2_bound {y : ℕ} {u_hi w x : ℝ} (hy : 16 ≤ y)
    (hw : 2 ≤ w) (hw_hi : w ≤ u_hi) (hx_eq : x = (y : ℝ) ^ w)
    (hη : 6 * Real.log (w + 6) / Real.log (y : ℝ) ≤ 1 / 4) :
    (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
      (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
        psiSmooth y (x / (k : ℝ))) ≤
      512 * max 1 (M_sup y u_hi) * x * rho w := by
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have hx_uhi : x ≤ (y : ℝ) ^ u_hi := by
    rw [hx_eq]
    exact Real.rpow_le_rpow_of_exponent_le hy1.le hw_hi
  have hxy : (y : ℝ) ≤ x := by
    rw [hx_eq]
    exact (Real.rpow_one (y : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith))
  have hx0 : 0 < x := by linarith
  have hw_eq : Real.log x / Real.log (y : ℝ) = w := by
    rw [hx_eq, Real.log_rpow hy0, mul_div_cancel_right₀ w hly.ne']
  let M : ℝ := max 1 (M_sup y u_hi)
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_left 1 _)
  have hterm : ∀ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
      (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
        psiSmooth y (x / (k : ℝ)) ≤
      (M * x * rho w) * (ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro k hk
    have hi := (Finset.mem_filter.mp hk).1
    obtain ⟨hky, hk_fl⟩ := Finset.mem_Ioc.mp hi
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hk_fl
    have hxk_ge1 : 1 ≤ x / (k : ℝ) := (one_le_div hk0).mpr hkx
    have hxk_le : x / (k : ℝ) ≤ (y : ℝ) ^ u_hi :=
      (div_le_self hx0.le hk1).trans hx_uhi
    have hpsi_xk := psiSmooth_le_max_M_sup (by omega : 2 ≤ y) hxk_ge1 hxk_le
    have hrho_xk := rho_shift_rpow_bound hy1 hxy hk1 hkx
    rw [hw_eq] at hrho_xk
    have hpow_le : (k : ℝ) ^ (6 * Real.log (w + 6) / Real.log (y : ℝ)) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 hη
    have hpsi_bd : psiSmooth y (x / (k : ℝ)) ≤ M * x * rho w * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hpow_eq : (x / (k : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) = x * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        calc
          (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_sub hk0]; norm_num
      calc
        psiSmooth y (x / (k : ℝ))
            ≤ M * (x / (k : ℝ)) * rho (Real.log (x / (k : ℝ)) / Real.log (y : ℝ)) := hpsi_xk
        _ ≤ M * (x / (k : ℝ)) * (rho w * (k : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (hrho_xk.trans (mul_le_mul_of_nonneg_left hpow_le (rho_nonneg w)))
                (mul_nonneg hM_nn (div_nonneg hx0.le hk0.le))
        _ = M * ((x / (k : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ)) * rho w := by ring
        _ = M * x * rho w * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hpow_eq]; ring
    have hite_le : (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) ≤
        ArithmeticFunction.vonMangoldt k := by
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    calc
      (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
          psiSmooth y (x / (k : ℝ))
          ≤ ArithmeticFunction.vonMangoldt k * (M * x * rho w * (k : ℝ) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul hite_le hpsi_bd (psiSmooth_nonneg _ _) ArithmeticFunction.vonMangoldt_nonneg
      _ = (M * x * rho w) * (ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum1
  have hsub : (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime) ⊆
      (Finset.Icc 1 (Nat.floor x)).filter (fun k => ¬ k.Prime) := by
    intro k hk
    obtain ⟨hi, hnp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hky, hkfl⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkfl⟩, hnp⟩
  have hsum2 :
      (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 512 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _))).trans
      (prime_powers_three_quarters_tail (Nat.floor x))
  have hcoeff_nn : 0 ≤ M * x * rho w := mul_nonneg (mul_nonneg hM_nn hx0.le) (rho_nonneg w)
  calc
    _ ≤ (M * x * rho w) * ∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(3 / 4 : ℝ)) := hsum1
    _ ≤ (M * x * rho w) * 512 := mul_le_mul_of_nonneg_left hsum2 hcoeff_nn
    _ = 512 * M * x * rho w := by ring

private lemma hildebrand_step_half {C₁ : ℝ} {y : ℕ} {u : ℝ}
    (hC₁ : 1 ≤ C₁) (hpsi : ∀ t : ℝ, 1 ≤ t → |psiReal t - t| ≤ C₁ * t ^ (5 / 8 : ℝ))
    (hy : 16 ≤ y) (hu : 2 ≤ u)
    (hη : 6 * Real.log (u + 13 / 2) / Real.log (y : ℝ) ≤ 1 / 4)
    (hstep_small : 4 * (24 * C₁ + 520) / (u * Real.log (y : ℝ)) ≤ 1 / 2) :
    let C_step : ℝ := 24 * C₁ + 520
    max 1 (M_sup y (u + 1 / 2)) ≤
      Real.exp (4 * C_step / (u * Real.log (y : ℝ))) * max 1 (M_sup y u) ∧
    m_inf y u - 2 * C_step * max 1 (M_sup y (u + 1 / 2)) / (u * Real.log (y : ℝ)) ≤
      m_inf y (u + 1 / 2) := by
  intro C_step
  have hy2 : 2 ≤ y := by omega
  have hyR : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy1 : (1 : ℝ) < (y : ℝ) := by linarith
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have hu_pos : 0 < u := by linarith
  have hC_step_pos : 0 < C_step := by dsimp only [C_step]; linarith
  let M₀ : ℝ := max 1 (M_sup y u)
  let M₁ : ℝ := max 1 (M_sup y (u + 1 / 2))
  let m₀ : ℝ := m_inf y u
  let m₁ : ℝ := m_inf y (u + 1 / 2)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_le_M₁ : M₀ ≤ M₁ := max_le_max le_rfl (M_sup_mono hy2 (by linarith) (by linarith))
  have hm₁_nn : 0 ≤ m₁ := m_inf_nonneg hy2 (by linarith)
  have hm₁_le_m₀ : m₁ ≤ m₀ := m_inf_anti hy2 (by linarith) (by linarith)
  have hm₀_le_M₁ : m₀ ≤ M₁ := (m_inf_le_M_sup hy2 (by linarith)).trans ((M_sup_mono hy2 (by linarith) (by linarith)).trans (le_max_right _ _))
  -- Pointwise upper and lower bounds for every x ∈ [y, y^(u+1/2)]
  have hpt : ∀ x ∈ Set.Icc (y : ℝ) ((y : ℝ) ^ (u + 1 / 2)),
      alpha y x ≤ (1 / 2 : ℝ) * M₁ + (1 / 2 : ℝ) * M₀ + (C_step / (u * Real.log (y : ℝ))) * M₁ ∧
      (1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₀ - (C_step / (u * Real.log (y : ℝ))) * M₁ ≤ alpha y x := by
    intro x hx
    by_cases hxu : x ≤ (y : ℝ) ^ u
    · have h1 : alpha y x ≤ M₀ := (alpha_le_M_sup hy2 hx.1 hxu).trans (le_max_right _ _)
      have h2 : m₀ ≤ alpha y x := m_inf_le_alpha hy2 hx.1 hxu
      have herr_nn : 0 ≤ (C_step / (u * Real.log (y : ℝ))) * M₁ := by positivity
      exact ⟨by linarith only [h1, hM₀_le_M₁, herr_nn], by linarith only [h2, hm₁_le_m₀, herr_nn]⟩
    · have hxu' : (y : ℝ) ^ u ≤ x := le_of_not_ge hxu
      have hx0 : 0 < x := lt_of_lt_of_le hy0 hx.1
      let w : ℝ := Real.log x / Real.log (y : ℝ)
      have hx_eq : x = (y : ℝ) ^ w := by
        dsimp only [w]
        rw [Real.rpow_def_of_pos hy0, mul_div_cancel₀ _ hly.ne', Real.exp_log hx0]
      have hw_lo : u ≤ w := by
        dsimp only [w]
        rw [le_div_iff₀ hly]
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hy0 u) hxu'
        rwa [Real.log_rpow hy0] at h1
      have hw_hi : w ≤ u + 1 / 2 := by
        dsimp only [w]
        rw [div_le_iff₀ hly]
        have h1 := Real.log_le_log hx0 hx.2
        rwa [Real.log_rpow hy0] at h1
      have hw2 : 2 ≤ w := hu.trans hw_lo
      have hη_w : 6 * Real.log (w + 6) / Real.log (y : ℝ) ≤ 1 / 4 := by
        have hlog : Real.log (w + 6) ≤ Real.log (u + 13 / 2) :=
          Real.log_le_log (by linarith) (by linarith)
        exact (div_le_div_of_nonneg_right (by linarith) hly.le).trans hη
      have hid1 := (hildebrand_log_sum_integral (y := y) (by linarith only [hyR, hx.1] : 1 ≤ x)).2
      have hid2 := hildebrand_log_sum_divisors hy2 hx.1
      have hident : psiSmooth y x * Real.log x =
          (∫ t in (1 : ℝ)..x, psiSmooth y t / t) +
          (∑ k ∈ Finset.Ioc 1 y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ))) +
          (∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
            (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
              psiSmooth y (x / (k : ℝ))) := by
        linarith only [hid1, hid2]
      -- Split Ioc 1 y at s = ⌊√y⌋
      let sy : ℝ := Real.sqrt (y : ℝ)
      have hsy_ge4 : 4 ≤ sy := by
        have h4 : (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
        exact Real.sqrt_le_sqrt hyR
      have hsy_le_y : sy ≤ (y : ℝ) := by
        dsimp only [sy]
        have hsq : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) := Real.mul_self_sqrt hy0.le
        nlinarith only [hsy_ge4, hsq]
      have hfl_ge1 : 1 ≤ Nat.floor sy := Nat.le_floor (by push_cast; linarith only [hsy_ge4])
      have hfl_le_y : Nat.floor sy ≤ y := (Nat.floor_mono hsy_le_y).trans_eq (Nat.floor_natCast y)
      have hioc_split : Finset.Ioc 1 y = Finset.Ioc 1 (Nat.floor sy) ∪ Finset.Ioc (Nat.floor sy) y := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hioc_disj : Disjoint (Finset.Ioc 1 (Nat.floor sy)) (Finset.Ioc (Nat.floor sy) y) := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        have := (Finset.mem_Ioc.mp h1).2
        have := (Finset.mem_Ioc.mp h2).1
        omega
      let S_lo : ℝ := ∑ k ∈ Finset.Ioc 1 (Nat.floor sy),
        ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) / (k : ℝ))
      let S_hi : ℝ := ∑ k ∈ Finset.Ioc (Nat.floor sy) y,
        ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) / (k : ℝ))
      have hmain_lo_bounds :
          m₁ * x * S_lo ≤ ∑ k ∈ Finset.Ioc 1 (Nat.floor sy), ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ)) ∧
          ∑ k ∈ Finset.Ioc 1 (Nat.floor sy), ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ)) ≤ M₁ * x * S_lo := by
        have hrange : ∀ k ∈ Finset.Ioc 1 (Nat.floor sy),
            (y : ℝ) ≤ x / (k : ℝ) ∧ x / (k : ℝ) ≤ (y : ℝ) ^ (u + 1 / 2) ∧
            Real.log (x / (k : ℝ)) / Real.log (y : ℝ) = w - Real.log (k : ℝ) / Real.log (y : ℝ) := by
          intro k hk
          obtain ⟨hk1, hks⟩ := Finset.mem_Ioc.mp hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hk_le_y : (k : ℝ) ≤ (y : ℝ) := ((Nat.le_floor_iff (by linarith only [hsy_ge4])).mp hks).trans hsy_le_y
          have h1 : (y : ℝ) ≤ x / (k : ℝ) := by
            rw [le_div_iff₀ hk0]
            have hy2_le : (y : ℝ) * (y : ℝ) ≤ x := by
              rw [hx_eq, ← sq, ← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_cast)
            nlinarith only [hy2_le, hk_le_y, hy0]
          have h2 : x / (k : ℝ) ≤ (y : ℝ) ^ (u + 1 / 2) := (div_le_self hx0.le hk_ge1).trans hx.2
          have h3 : Real.log (x / (k : ℝ)) / Real.log (y : ℝ) = w - Real.log (k : ℝ) / Real.log (y : ℝ) := by
            rw [Real.log_div hx0.ne' hk0.ne', sub_div]
          exact ⟨h1, h2, h3⟩
        constructor
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2, h3⟩ := hrange k hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : 0 < k)
          have ha_ge : m₁ ≤ alpha y (x / (k : ℝ)) := m_inf_le_alpha hy2 h1 h2
          unfold alpha at ha_ge
          rw [h3] at ha_ge
          have hden : 0 < (x / (k : ℝ)) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) :=
            mul_pos (div_pos hx0 hk0) (rho_pos _)
          have hpsi_ge := (le_div_iff₀ hden).mp ha_ge
          have hmul := mul_le_mul_of_nonneg_left hpsi_ge (ArithmeticFunction.vonMangoldt_nonneg (n := k))
          have hrew : m₁ * x * (ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) / (k : ℝ))) =
              ArithmeticFunction.vonMangoldt k * (m₁ * (x / (k : ℝ) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)))) := by ring
          linarith only [hmul, hrew]
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2, h3⟩ := hrange k hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : 0 < k)
          have ha_le : alpha y (x / (k : ℝ)) ≤ M₁ := (alpha_le_M_sup hy2 h1 h2).trans (le_max_right _ _)
          unfold alpha at ha_le
          rw [h3] at ha_le
          have hden : 0 < (x / (k : ℝ)) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) :=
            mul_pos (div_pos hx0 hk0) (rho_pos _)
          have hpsi_le := (div_le_iff₀ hden).mp ha_le
          have hmul := mul_le_mul_of_nonneg_left hpsi_le (ArithmeticFunction.vonMangoldt_nonneg (n := k))
          have hrew : M₁ * x * (ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) / (k : ℝ))) =
              ArithmeticFunction.vonMangoldt k * (M₁ * (x / (k : ℝ) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)))) := by ring
          linarith only [hmul, hrew]
      have hmain_hi_bounds :
          m₀ * x * S_hi ≤ ∑ k ∈ Finset.Ioc (Nat.floor sy) y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ)) ∧
          ∑ k ∈ Finset.Ioc (Nat.floor sy) y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ)) ≤ M₀ * x * S_hi := by
        have hrange : ∀ k ∈ Finset.Ioc (Nat.floor sy) y,
            (y : ℝ) ≤ x / (k : ℝ) ∧ x / (k : ℝ) ≤ (y : ℝ) ^ u ∧
            Real.log (x / (k : ℝ)) / Real.log (y : ℝ) = w - Real.log (k : ℝ) / Real.log (y : ℝ) := by
          intro k hk
          obtain ⟨hks, hky⟩ := Finset.mem_Ioc.mp hk
          have hk_gt_sy : sy < (k : ℝ) := by
            have h1 : sy < (Nat.floor sy : ℝ) + 1 := Nat.lt_floor_add_one sy
            have h2 : (Nat.floor sy : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hks
            linarith only [h1, h2]
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hsy_ge4, hk_gt_sy]
          have hk_le_y : (k : ℝ) ≤ (y : ℝ) := by exact_mod_cast hky
          have h1 : (y : ℝ) ≤ x / (k : ℝ) := by
            rw [le_div_iff₀ hk0]
            have hy2_le : (y : ℝ) * (y : ℝ) ≤ x := by
              rw [hx_eq, ← sq, ← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_cast)
            nlinarith only [hy2_le, hk_le_y, hy0]
          have h2 : x / (k : ℝ) ≤ (y : ℝ) ^ u := by
            rw [div_le_iff₀ hk0]
            have hsy_pow : (y : ℝ) ^ (u + 1 / 2) = (y : ℝ) ^ u * sy := by
              dsimp only [sy]
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
            have hmul : (y : ℝ) ^ u * sy ≤ (y : ℝ) ^ u * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hk_gt_sy.le (Real.rpow_nonneg hy0.le _)
            linarith only [hx.2, hsy_pow, hmul]
          have h3 : Real.log (x / (k : ℝ)) / Real.log (y : ℝ) = w - Real.log (k : ℝ) / Real.log (y : ℝ) := by
            rw [Real.log_div hx0.ne' hk0.ne', sub_div]
          exact ⟨h1, h2, h3⟩
        constructor
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2, h3⟩ := hrange k hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : 0 < k)
          have ha_ge : m₀ ≤ alpha y (x / (k : ℝ)) := m_inf_le_alpha hy2 h1 h2
          unfold alpha at ha_ge
          rw [h3] at ha_ge
          have hden : 0 < (x / (k : ℝ)) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) :=
            mul_pos (div_pos hx0 hk0) (rho_pos _)
          have hpsi_ge := (le_div_iff₀ hden).mp ha_ge
          have hmul := mul_le_mul_of_nonneg_left hpsi_ge (ArithmeticFunction.vonMangoldt_nonneg (n := k))
          have hrew : m₀ * x * (ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) / (k : ℝ))) =
              ArithmeticFunction.vonMangoldt k * (m₀ * (x / (k : ℝ) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)))) := by ring
          linarith only [hmul, hrew]
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2, h3⟩ := hrange k hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : 0 < k)
          have ha_le : alpha y (x / (k : ℝ)) ≤ M₀ := (alpha_le_M_sup hy2 h1 h2).trans (le_max_right _ _)
          unfold alpha at ha_le
          rw [h3] at ha_le
          have hden : 0 < (x / (k : ℝ)) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) :=
            mul_pos (div_pos hx0 hk0) (rho_pos _)
          have hpsi_le := (div_le_iff₀ hden).mp ha_le
          have hmul := mul_le_mul_of_nonneg_left hpsi_le (ArithmeticFunction.vonMangoldt_nonneg (n := k))
          have hrew : M₀ * x * (ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)) / (k : ℝ))) =
              ArithmeticFunction.vonMangoldt k * (M₀ * (x / (k : ℝ) * rho (w - Real.log (k : ℝ) / Real.log (y : ℝ)))) := by ring
          linarith only [hmul, hrew]
      -- Compare S_lo and S_hi to I_lo and I_hi via abel_rho_error
      let I_lo : ℝ := ∫ t in (1 : ℝ)..sy, rho (w - Real.log t / Real.log (y : ℝ)) / t
      let I_hi : ℝ := ∫ t in sy..(y : ℝ), rho (w - Real.log t / Real.log (y : ℝ)) / t
      have hS_lo_err : |S_lo - I_lo| ≤ 12 * C₁ * rho w := by
        have h := abel_rho_error hC₁ hpsi (by linarith only [hyR] : (3 : ℝ) ≤ (y : ℝ)) hw2
          le_rfl (by linarith only [hsy_ge4]) hsy_le_y hη_w
        simpa only [Nat.floor_one, S_lo, I_lo] using h
      have hS_hi_err : |S_hi - I_hi| ≤ 12 * C₁ * rho w := by
        have h := abel_rho_error hC₁ hpsi (by linarith only [hyR] : (3 : ℝ) ≤ (y : ℝ)) hw2
          (by linarith only [hsy_ge4]) hsy_le_y le_rfl hη_w
        simpa only [Nat.floor_natCast, S_hi, I_hi] using h
      have hlog_sy : Real.log sy / Real.log (y : ℝ) = 1 / 2 := by
        dsimp only [sy]
        rw [Real.log_sqrt hy0.le]
        field_simp [hly.ne']
      have hI_lo_eq : I_lo = Real.log (y : ℝ) * ∫ v in (w - 1 / 2)..w, rho v := by
        dsimp only [I_lo]
        rw [rho_integral_change_var hy1 le_rfl (by linarith only [hsy_ge4]), hlog_sy, Real.log_one, zero_div, sub_zero]
      have hI_hi_eq : I_hi = Real.log (y : ℝ) * ∫ v in (w - 1)..(w - 1 / 2), rho v := by
        dsimp only [I_hi]
        rw [rho_integral_change_var hy1 (by linarith only [hsy_ge4]) hsy_le_y, hlog_sy, div_self hly.ne']
      have hI_sum : I_lo + I_hi = w * rho w * Real.log (y : ℝ) := by
        rw [hI_lo_eq, hI_hi_eq, ← mul_add, add_comm (∫ v in (w - 1 / 2)..w, rho v),
          intervalIntegral.integral_add_adjacent_intervals
            (rho_continuous.intervalIntegrable (μ := volume) (w - 1) (w - 1 / 2))
            (rho_continuous.intervalIntegrable (μ := volume) (w - 1 / 2) w),
          ← rho_unit_integral (by linarith only [hw2])]
        ring
      have hI_le : I_lo ≤ I_hi := by
        rw [hI_lo_eq, hI_hi_eq]
        refine mul_le_mul_of_nonneg_left ?_ hly.le
        have hshift : ∫ v in (w - 1 / 2)..w, rho v = ∫ v in (w - 1)..(w - 1 / 2), rho (v + 1 / 2) := by
          have h := intervalIntegral.integral_comp_add_right (f := rho) (1 / 2 : ℝ) (a := w - 1) (b := w - 1 / 2)
          have ha : w - 1 + 1 / 2 = w - 1 / 2 := by ring
          have hb : w - 1 / 2 + 1 / 2 = w := by ring
          rw [ha, hb] at h
          exact h.symm
        rw [hshift]
        refine intervalIntegral.integral_mono_on (by linarith)
          ((rho_continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
          (rho_continuous.intervalIntegrable _ _) fun v _ => rho_antitone (by linarith)
      have hlogx_eq : Real.log x = w * Real.log (y : ℝ) := by
        dsimp only [w]
        exact (div_mul_cancel₀ _ hly.ne').symm
      have hden_pos : 0 < x * rho w * Real.log x := by
        rw [hlogx_eq]
        exact mul_pos (mul_pos hx0 (rho_pos w)) (mul_pos (by linarith only [hw2]) hly)
      have hmain_sum_split :
          (∑ k ∈ Finset.Ioc 1 y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ))) =
          (∑ k ∈ Finset.Ioc 1 (Nat.floor sy), ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ))) +
          (∑ k ∈ Finset.Ioc (Nat.floor sy) y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ))) := by
        rw [hioc_split, Finset.sum_union hioc_disj]
      have halpha_eq : alpha y x = (psiSmooth y x * Real.log x) / (x * rho w * Real.log x) := by
        unfold alpha
        have hlogx_ne : Real.log x ≠ 0 := by rw [hlogx_eq]; positivity
        have hw_ne : rho w ≠ 0 := (rho_pos w).ne'
        dsimp only [w] at hw_ne ⊢
        field_simp [hx0.ne', hw_ne, hlogx_ne]
      constructor
      · -- Upper bound on alpha y x
        have hT1 := hildebrand_term1_bound hy hw2 hw_hi hx_eq hη_w
        have hT2 := hildebrand_term2_bound hy hw2 hw_hi hx_eq hη_w
        have hS_lo_ub : S_lo ≤ I_lo + 12 * C₁ * rho w := by linarith only [(abs_le.mp hS_lo_err).2]
        have hS_hi_ub : S_hi ≤ I_hi + 12 * C₁ * rho w := by linarith only [(abs_le.mp hS_hi_err).2]
        have hM₁_nn : 0 ≤ M₁ := by linarith only [hM₀_ge1, hM₀_le_M₁]
        have hM₀_nn : 0 ≤ M₀ := by linarith only [hM₀_ge1]
        have hmain_ub :
            (∑ k ∈ Finset.Ioc 1 y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ))) ≤
              x * (M₁ * I_lo + M₀ * I_hi) + 24 * C₁ * M₁ * x * rho w := by
          rw [hmain_sum_split]
          have h1 : M₁ * x * S_lo ≤ M₁ * x * (I_lo + 12 * C₁ * rho w) :=
            mul_le_mul_of_nonneg_left hS_lo_ub (mul_nonneg hM₁_nn hx0.le)
          have h2 : M₀ * x * S_hi ≤ M₀ * x * (I_hi + 12 * C₁ * rho w) :=
            mul_le_mul_of_nonneg_left hS_hi_ub (mul_nonneg hM₀_nn hx0.le)
          have h3 : M₀ * x * (12 * C₁ * rho w) ≤ M₁ * x * (12 * C₁ * rho w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₀_le_M₁ hx0.le)
              (by have := rho_nonneg w; positivity)
          linarith only [hmain_lo_bounds.2, hmain_hi_bounds.2, h1, h2, h3]
        have hmix : M₁ * I_lo + M₀ * I_hi ≤ ((1 / 2 : ℝ) * M₁ + (1 / 2 : ℝ) * M₀) * (I_lo + I_hi) := by
          have h := mul_nonneg (sub_nonneg.mpr hM₀_le_M₁) (sub_nonneg.mpr hI_le)
          linarith only [h]
        have htot_ub : psiSmooth y x * Real.log x ≤
            ((1 / 2 : ℝ) * M₁ + (1 / 2 : ℝ) * M₀) * (x * rho w * Real.log x) + C_step * M₁ * x * rho w := by
          have hmul_mix := mul_le_mul_of_nonneg_left hmix hx0.le
          have hrew : x * (((1 / 2 : ℝ) * M₁ + (1 / 2 : ℝ) * M₀) * (I_lo + I_hi)) =
              ((1 / 2 : ℝ) * M₁ + (1 / 2 : ℝ) * M₀) * (x * rho w * Real.log x) := by
            rw [hI_sum, hlogx_eq]; ring
          have hC_ge : (4 / 3 : ℝ) * M₁ * x * rho w + 512 * M₁ * x * rho w + 24 * C₁ * M₁ * x * rho w ≤
              C_step * M₁ * x * rho w := by
            have hnn : 0 ≤ M₁ * x * rho w := mul_nonneg (mul_nonneg hM₁_nn hx0.le) (rho_nonneg w)
            have hcoef : (4 / 3 : ℝ) + 512 + 24 * C₁ ≤ C_step := by dsimp only [C_step]; linarith
            have := mul_le_mul_of_nonneg_right hcoef hnn
            linarith only [this]
          linarith only [hident, hT1, hT2, hmain_ub, hmul_mix, hrew, hC_ge]
        rw [halpha_eq, div_le_iff₀ hden_pos]
        have hdiv_err : C_step * M₁ * x * rho w ≤ (C_step / (u * Real.log (y : ℝ))) * M₁ * (x * rho w * Real.log x) := by
          rw [hlogx_eq]
          have h1 : C_step * M₁ * x * rho w * u ≤ C_step * M₁ * x * rho w * w :=
            mul_le_mul_of_nonneg_left hw_lo (mul_nonneg (mul_nonneg (mul_nonneg hC_step_pos.le hM₁_nn) hx0.le) (rho_nonneg w))
          have heq : (C_step / (u * Real.log (y : ℝ))) * M₁ * (x * rho w * (w * Real.log (y : ℝ))) =
              C_step * M₁ * x * rho w * w / u := by field_simp [hu_pos.ne', hly.ne']
          rw [heq, le_div_iff₀ hu_pos]
          exact h1
        linarith only [htot_ub, hdiv_err]
      · -- Lower bound on alpha y x
        have hT1_nn : 0 ≤ ∫ t in (1 : ℝ)..x, psiSmooth y t / t :=
          intervalIntegral.integral_nonneg (by linarith only [hyR, hx.1])
            fun t ht => div_nonneg (psiSmooth_nonneg y t) (by linarith [ht.1])
        have hT2_nn : 0 ≤ ∑ k ∈ (Finset.Ioc y (Nat.floor x)).filter (fun k => ¬ k.Prime),
            (if ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ y then ArithmeticFunction.vonMangoldt k else 0) *
              psiSmooth y (x / (k : ℝ)) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (by split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl)
            (psiSmooth_nonneg _ _)
        have hS_lo_lb : I_lo - 12 * C₁ * rho w ≤ S_lo := by linarith only [(abs_le.mp hS_lo_err).1]
        have hS_hi_lb : I_hi - 12 * C₁ * rho w ≤ S_hi := by linarith only [(abs_le.mp hS_hi_err).1]
        have hm₀_nn : 0 ≤ m₀ := hm₁_nn.trans hm₁_le_m₀
        have hmain_lb : x * (m₁ * I_lo + m₀ * I_hi) - 24 * C₁ * M₁ * x * rho w ≤
            ∑ k ∈ Finset.Ioc 1 y, ArithmeticFunction.vonMangoldt k * psiSmooth y (x / (k : ℝ)) := by
          rw [hmain_sum_split]
          have h1 : m₁ * x * (I_lo - 12 * C₁ * rho w) ≤ m₁ * x * S_lo :=
            mul_le_mul_of_nonneg_left hS_lo_lb (mul_nonneg hm₁_nn hx0.le)
          have h2 : m₀ * x * (I_hi - 12 * C₁ * rho w) ≤ m₀ * x * S_hi :=
            mul_le_mul_of_nonneg_left hS_hi_lb (mul_nonneg hm₀_nn hx0.le)
          have h3 : m₁ * x * (12 * C₁ * rho w) ≤ M₁ * x * (12 * C₁ * rho w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm₁_le_m₀.trans hm₀_le_M₁) hx0.le)
              (by have := rho_nonneg w; positivity)
          have h4 : m₀ * x * (12 * C₁ * rho w) ≤ M₁ * x * (12 * C₁ * rho w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₀_le_M₁ hx0.le)
              (by have := rho_nonneg w; positivity)
          linarith only [hmain_lo_bounds.1, hmain_hi_bounds.1, h1, h2, h3, h4]
        have hmix : ((1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₀) * (I_lo + I_hi) ≤ m₁ * I_lo + m₀ * I_hi := by
          have h := mul_nonneg (sub_nonneg.mpr hm₁_le_m₀) (sub_nonneg.mpr hI_le)
          linarith only [h]
        have htot_lb : ((1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₀) * (x * rho w * Real.log x) - C_step * M₁ * x * rho w ≤
            psiSmooth y x * Real.log x := by
          have hmul_mix := mul_le_mul_of_nonneg_left hmix hx0.le
          have hrew : x * (((1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₀) * (I_lo + I_hi)) =
              ((1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₀) * (x * rho w * Real.log x) := by
            rw [hI_sum, hlogx_eq]; ring
          have hM₁_nn : 0 ≤ M₁ := by linarith only [hM₀_ge1, hM₀_le_M₁]
          have hC_ge : 24 * C₁ * M₁ * x * rho w ≤ C_step * M₁ * x * rho w := by
            have hnn : 0 ≤ M₁ * x * rho w := mul_nonneg (mul_nonneg hM₁_nn hx0.le) (rho_nonneg w)
            have hcoef : 24 * C₁ ≤ C_step := by dsimp only [C_step]; linarith
            have := mul_le_mul_of_nonneg_right hcoef hnn
            linarith only [this]
          linarith only [hident, hT1_nn, hT2_nn, hmain_lb, hmul_mix, hrew, hC_ge]
        rw [halpha_eq, le_div_iff₀ hden_pos]
        have hM₁_nn : 0 ≤ M₁ := by linarith only [hM₀_ge1, hM₀_le_M₁]
        have hdiv_err : C_step * M₁ * x * rho w ≤ (C_step / (u * Real.log (y : ℝ))) * M₁ * (x * rho w * Real.log x) := by
          rw [hlogx_eq]
          have h1 : C_step * M₁ * x * rho w * u ≤ C_step * M₁ * x * rho w * w :=
            mul_le_mul_of_nonneg_left hw_lo (mul_nonneg (mul_nonneg (mul_nonneg hC_step_pos.le hM₁_nn) hx0.le) (rho_nonneg w))
          have heq : (C_step / (u * Real.log (y : ℝ))) * M₁ * (x * rho w * (w * Real.log (y : ℝ))) =
              C_step * M₁ * x * rho w * w / u := by field_simp [hu_pos.ne', hly.ne']
          rw [heq, le_div_iff₀ hu_pos]
          exact h1
        linarith only [htot_lb, hdiv_err]
  constructor
  · -- M₁ bound
    by_cases hM1_eq : M_sup y (u + 1 / 2) ≤ 1
    · have hM1_one : M₁ = 1 := max_eq_left hM1_eq
      change M₁ ≤ Real.exp (4 * C_step / (u * Real.log (y : ℝ))) * M₀
      rw [hM1_one]
      have hexp1 : (1 : ℝ) ≤ Real.exp (4 * C_step / (u * Real.log (y : ℝ))) :=
        Real.one_le_exp (by positivity)
      nlinarith only [hexp1, hM₀_ge1]
    · have hM1_gt : 1 < M_sup y (u + 1 / 2) := lt_of_not_ge hM1_eq
      have hM1_sup : M₁ = M_sup y (u + 1 / 2) := max_eq_right hM1_gt.le
      have hsup_le : M_sup y (u + 1 / 2) ≤ (1 / 2 : ℝ) * M₁ + (1 / 2 : ℝ) * M₀ + (C_step / (u * Real.log (y : ℝ))) * M₁ := by
        refine csSup_le (alpha_set_nonempty hy2 (by linarith)) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (hpt x hx).1
      rw [← hM1_sup] at hsup_le
      let r : ℝ := 2 * C_step / (u * Real.log (y : ℝ))
      have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
      have hr_le : r ≤ 1 / 4 := by
        have h2r : 4 * (24 * C₁ + 520) / (u * Real.log (y : ℝ)) = 2 * r := by
          dsimp only [r, C_step]; ring
        linarith only [hstep_small, h2r]
      have h1r_mul : (1 - r) * M₁ ≤ M₀ := by
        have hrew : (1 - r) * M₁ = M₁ - 2 * ((C_step / (u * Real.log (y : ℝ))) * M₁) := by
          dsimp only [r]; ring
        linarith only [hsup_le, hrew]
      have hexp_ge : 1 ≤ (1 - r) * Real.exp (2 * r) := by
        have h1 : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith only [Real.add_one_le_exp (2 * r)]
        have h2 : (1 - r) * (1 + 2 * r) ≤ (1 - r) * Real.exp (2 * r) :=
          mul_le_mul_of_nonneg_left h1 (by linarith only [hr_le])
        nlinarith only [h2, hr_nn, hr_le]
      have hM₁_nn : 0 ≤ M₁ := by linarith only [hM₀_ge1, hM₀_le_M₁]
      have hmul := mul_le_mul_of_nonneg_right h1r_mul (Real.exp_pos (2 * r)).le
      have hrew : (1 - r) * M₁ * Real.exp (2 * r) = ((1 - r) * Real.exp (2 * r)) * M₁ := by ring
      have h2r : 2 * r = 4 * C_step / (u * Real.log (y : ℝ)) := by dsimp only [r]; ring
      rw [h2r] at hmul hrew hexp_ge
      nlinarith only [hmul, hrew, hexp_ge, hM₁_nn]
  · -- m₁ bound
    have hinf_ge : (1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₀ - (C_step / (u * Real.log (y : ℝ))) * M₁ ≤ m₁ := by
      refine le_csInf (alpha_set_nonempty hy2 (by linarith)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hpt x hx).2
    have hrew : 2 * ((C_step / (u * Real.log (y : ℝ))) * M₁) = 2 * C_step * M₁ / (u * Real.log (y : ℝ)) := by ring
    linarith only [hinf_ge, hrew]

private lemma inv_half_step_le_three_log_diff (j : ℕ) :
    1 / (2 + (j : ℝ) / 2) ≤ 3 * (Real.log (2 + ((j + 1 : ℕ) : ℝ) / 2) - Real.log (2 + (j : ℝ) / 2)) := by
  let a : ℝ := 2 + (j : ℝ) / 2
  have ha2 : 2 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsub : Real.log (2 + ((j + 1 : ℕ) : ℝ) / 2) - Real.log a = Real.log (1 + 1 / (2 * a)) := by
    rw [← Real.log_div (by positivity) (by linarith)]
    congr 1
    dsimp only [a]
    push_cast
    field_simp
    ring
  rw [hsub]
  have hge := exp_sub_one_ge_div (t := 1 / (2 * a)) (by positivity)
  have hsimp : (1 / (2 * a)) / (1 + 1 / (2 * a)) = 1 / (2 * a + 1) := by
    field_simp
  rw [hsimp] at hge
  have h3 : 1 / a ≤ 3 * (1 / (2 * a + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith

private lemma hildebrand_iterated {C₁ : ℝ} {y : ℕ}
    (hC₁ : 1 ≤ C₁) (hpsi : ∀ t : ℝ, 1 ≤ t → |psiReal t - t| ≤ C₁ * t ^ (5 / 8 : ℝ))
    (hy : 16 ≤ y) :
    let C_base : ℝ := 50 * C₁ + 400
    let C_step : ℝ := 24 * C₁ + 520
    ∀ k : ℕ,
      6 * Real.log (2 + (k : ℝ) / 2 + 13 / 2) / Real.log (y : ℝ) ≤ 1 / 4 →
      (C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤ 1 / 2 →
      max 1 (M_sup y (2 + (k : ℝ) / 2)) ≤
        Real.exp ((C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ)) ∧
      1 - (C_base + 18 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤
        m_inf y (2 + (k : ℝ) / 2) := by
  intro C_base C_step k
  have hy2 : 2 ≤ y := by omega
  have hyR : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hC_base_pos : 0 < C_base := by dsimp only [C_base]; linarith
  have hC_step_pos : 0 < C_step := by dsimp only [C_step]; linarith
  induction k with
  | zero =>
    intro _ _
    simp only [Nat.cast_zero, zero_div, add_zero]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbase := base_case_alpha_error hC₁ hpsi y hy
    have hM2 : M_sup y 2 ≤ 1 + C_base / Real.log (y : ℝ) := by
      refine csSup_le (alpha_set_nonempty hy2 (by norm_num)) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx2 : x ≤ (y : ℝ) ^ 2 := by simpa only [Real.rpow_two] using hx.2
      have hb := (abs_le.mp (hbase x hx.1 hx2)).2
      dsimp only [alpha, C_base] at hb ⊢
      linarith only [hb]
    have hm2 : 1 - C_base / Real.log (y : ℝ) ≤ m_inf y 2 := by
      refine le_csInf (alpha_set_nonempty hy2 (by norm_num)) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx2 : x ≤ (y : ℝ) ^ 2 := by simpa only [Real.rpow_two] using hx.2
      have hb := (abs_le.mp (hbase x hx.1 hx2)).1
      dsimp only [alpha, C_base] at hb ⊢
      linarith only [hb]
    constructor
    · have hexp1 : 1 + C_base / Real.log (y : ℝ) ≤ Real.exp (C_base / Real.log (y : ℝ)) := by
        linarith only [Real.add_one_le_exp (C_base / Real.log (y : ℝ))]
      have hexp2 : Real.exp (C_base / Real.log (y : ℝ)) ≤
          Real.exp ((C_base + 12 * C_step * Real.log 2) / Real.log (y : ℝ)) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hly.le
        nlinarith only [hC_step_pos, hlog2_nn]
      have h1_le : (1 : ℝ) ≤ Real.exp ((C_base + 12 * C_step * Real.log 2) / Real.log (y : ℝ)) :=
        Real.one_le_exp (by positivity)
      exact max_le h1_le (hM2.trans (hexp1.trans hexp2))
    · have hle : C_base / Real.log (y : ℝ) ≤ (C_base + 18 * C_step * Real.log 2) / Real.log (y : ℝ) := by
        apply div_le_div_of_nonneg_right _ hly.le
        nlinarith only [hC_step_pos, hlog2_nn]
      linarith only [hm2, hle]
  | succ k ih =>
    intro hη_next hsmall_next
    let uk : ℝ := 2 + (k : ℝ) / 2
    have huk2 : 2 ≤ uk := by dsimp only [uk]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have huk_next : 2 + ((k + 1 : ℕ) : ℝ) / 2 = uk + 1 / 2 := by dsimp only [uk]; push_cast; ring
    have hlog_mono : Real.log uk ≤ Real.log (uk + 1 / 2) := Real.log_le_log (by linarith) (by linarith)
    have hη_k : 6 * Real.log (uk + 13 / 2) / Real.log (y : ℝ) ≤ 1 / 4 := by
      have h1 : Real.log (uk + 13 / 2) ≤ Real.log (2 + ((k + 1 : ℕ) : ℝ) / 2 + 13 / 2) :=
        Real.log_le_log (by linarith) (by rw [huk_next]; linarith)
      exact (div_le_div_of_nonneg_right (by linarith only [h1]) hly.le).trans hη_next
    have hsmall_k : (C_base + 12 * C_step * Real.log uk) / Real.log (y : ℝ) ≤ 1 / 2 := by
      rw [huk_next] at hsmall_next
      have h1 : C_base + 12 * C_step * Real.log uk ≤ C_base + 12 * C_step * Real.log (uk + 1 / 2) := by
        nlinarith only [hC_step_pos, hlog_mono]
      exact (div_le_div_of_nonneg_right h1 hly.le).trans hsmall_next
    obtain ⟨hM_k, hm_k⟩ := ih hη_k hsmall_k
    have hstep_small : 4 * C_step / (uk * Real.log (y : ℝ)) ≤ 1 / 2 := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log uk := by
        have h1 : Real.log 2 ≤ Real.log uk := Real.log_le_log (by norm_num) huk2
        linarith only [h1, Real.log_two_gt_d9]
      have hnum : 4 * C_step / uk ≤ C_base + 12 * C_step * Real.log uk := by
        have h2 : 4 * C_step / uk ≤ 2 * C_step := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith only [hC_step_pos, huk2]
        nlinarith only [h2, hC_base_pos, hC_step_pos, hlog2]
      have hrew : 4 * C_step / (uk * Real.log (y : ℝ)) = (4 * C_step / uk) / Real.log (y : ℝ) := by
        rw [div_div]
      rw [hrew]
      exact (div_le_div_of_nonneg_right hnum hly.le).trans hsmall_k
    obtain ⟨hM_step, hm_step⟩ := hildebrand_step_half hC₁ hpsi hy huk2 hη_k hstep_small
    have hlog_step := inv_half_step_le_three_log_diff k
    rw [huk_next] at hlog_step ⊢
    have hM_next : max 1 (M_sup y (uk + 1 / 2)) ≤
        Real.exp ((C_base + 12 * C_step * Real.log (uk + 1 / 2)) / Real.log (y : ℝ)) := by
      have h1 := hM_step.trans (mul_le_mul_of_nonneg_left hM_k (Real.exp_pos _).le)
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hrew : 4 * C_step / (uk * Real.log (y : ℝ)) +
          (C_base + 12 * C_step * Real.log uk) / Real.log (y : ℝ) =
          (C_base + 12 * C_step * Real.log uk + 4 * C_step * (1 / uk)) / Real.log (y : ℝ) := by
        field_simp [hly.ne', (show uk ≠ 0 by linarith)]
        ring
      rw [hrew]
      apply div_le_div_of_nonneg_right _ hly.le
      have h4 := mul_le_mul_of_nonneg_left hlog_step (by linarith only [hC_step_pos] : 0 ≤ 4 * C_step)
      dsimp only [uk] at h4 ⊢
      linarith only [h4]
    refine ⟨hM_next, ?_⟩
    have hM_le3 : max 1 (M_sup y (uk + 1 / 2)) ≤ 3 := by
      rw [huk_next] at hsmall_next
      have h1 : Real.exp ((C_base + 12 * C_step * Real.log (uk + 1 / 2)) / Real.log (y : ℝ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith only [hsmall_next])
      linarith only [hM_next, h1, Real.exp_one_lt_d9]
    have hstep_m : 2 * C_step * max 1 (M_sup y (uk + 1 / 2)) / (uk * Real.log (y : ℝ)) ≤
        18 * C_step * (Real.log (uk + 1 / 2) - Real.log uk) / Real.log (y : ℝ) := by
      have h1 : 2 * C_step * max 1 (M_sup y (uk + 1 / 2)) ≤ 6 * C_step := by
        nlinarith only [hC_step_pos, hM_le3]
      have h2 : 2 * C_step * max 1 (M_sup y (uk + 1 / 2)) / (uk * Real.log (y : ℝ)) ≤
          6 * C_step * (1 / uk) / Real.log (y : ℝ) := by
        have hrew : 6 * C_step * (1 / uk) / Real.log (y : ℝ) = 6 * C_step / (uk * Real.log (y : ℝ)) := by
          field_simp [hly.ne', (show uk ≠ 0 by linarith)]
        rw [hrew]
        exact div_le_div_of_nonneg_right h1 (mul_nonneg (by linarith) hly.le)
      have h3 := mul_le_mul_of_nonneg_left hlog_step (by linarith only [hC_step_pos] : 0 ≤ 6 * C_step)
      have h4 : 6 * C_step * (1 / uk) / Real.log (y : ℝ) ≤
          18 * C_step * (Real.log (uk + 1 / 2) - Real.log uk) / Real.log (y : ℝ) := by
        apply div_le_div_of_nonneg_right _ hly.le
        dsimp only [uk] at h3 ⊢
        linarith only [h3]
      exact h2.trans h4
    have hsub_eq : (C_base + 18 * C_step * Real.log uk) / Real.log (y : ℝ) +
        18 * C_step * (Real.log (uk + 1 / 2) - Real.log uk) / Real.log (y : ℝ) =
        (C_base + 18 * C_step * Real.log (uk + 1 / 2)) / Real.log (y : ℝ) := by
      field_simp [hly.ne']
      ring
    linarith only [hm_step, hm_k, hstep_m, hsub_eq]

private lemma exp_le_one_add_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + 2 * z := by
  have hneg : 1 - z ≤ Real.exp (-z) := by linarith only [Real.add_one_le_exp (-z)]
  have h1z : 0 < 1 - z := by linarith
  have hexp_inv : Real.exp z ≤ (1 - z)⁻¹ := by
    rw [← inv_inv (Real.exp z), ← Real.exp_neg]
    exact inv_anti₀ h1z hneg
  have hinv_le : (1 - z)⁻¹ ≤ 1 + 2 * z := by
    rw [inv_le_comm₀ h1z (by linarith)]
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith only [hz0, hz]
  exact hexp_inv.trans hinv_le

theorem hildebrand_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    letI := Classical.propDecidable;
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → ρ t > 0) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ρ t = 1) ∧
      (∀ t : ℝ, t > 1 → HasDerivAt ρ (-ρ (t - 1) / t) t) ∧
      ∀ ε : ℝ, ε > 0 → ∃ C : ℝ, C > 0 ∧ ∃ N₀ : ℕ, N₀ ≥ 16 ∧
        ∀ N y : ℕ, N ≥ N₀ → y ≥ 3 → y ≤ N →
          (y : ℝ) ≥ Real.exp ((Real.log (Real.log (N : ℝ))) ^ ((5 : ℝ) / 3 + ε)) →
          let u : ℝ := Real.log (N : ℝ) / Real.log (y : ℝ)
          |((((Finset.Icc 1 N).filter (fun n : ℕ =>
              ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)).card : ℝ) / ((N : ℝ) * ρ u)) - 1|
            ≤ C * Real.log (u + 1) / Real.log (y : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hpsi⟩ := grh_psiReal_bound hGRH
  refine ⟨rho, fun t _ => rho_pos t, fun t _ ht => rho_initial ht, fun _ ht => rho_hasDerivAt ht, ?_⟩
  intro ε hε
  let C_base : ℝ := 50 * C₁ + 400
  let C_step : ℝ := 24 * C₁ + 520
  let C_out : ℝ := 4 * C_base + 72 * C_step
  have hC_base_pos : 0 < C_base := by dsimp only [C_base]; linarith
  have hC_step_pos : 0 < C_step := by dsimp only [C_step]; linarith
  have hC_out_pos : 0 < C_out := by dsimp only [C_out]; linarith
  let L₀ : ℝ := max 10 ((12 * C_base + 240 * C_step + 1000) ^ (2 : ℕ))
  have hL₀_ge10 : 10 ≤ L₀ := le_max_left _ _
  let N₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp L₀)))
  refine ⟨C_out, hC_out_pos, N₀, le_max_left _ _, fun N y hN hy3 hyN hy_exp => ?_⟩
  intro u
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNR_ge : Real.exp (Real.exp L₀) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hN))
  have hlogN_ge : Real.exp L₀ ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hNR_ge
    rwa [Real.log_exp] at h1
  let L : ℝ := Real.log (Real.log (N : ℝ))
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at h1
  have hL_ge10 : 10 ≤ L := hL₀_ge10.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hlogN_eq : Real.log (N : ℝ) = Real.exp L := (Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hlogN_ge)).symm
  have hly_ge : L ^ (5 / 3 : ℝ) ≤ Real.log (y : ℝ) := by
    have h1 : (L ^ ((5 : ℝ) / 3 + ε)) ≤ Real.log (y : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hy_exp
      rwa [Real.log_exp] at h
    have h2 : L ^ (5 / 3 : ℝ) ≤ L ^ ((5 : ℝ) / 3 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact h2.trans h1
  have hly_pos : 0 < Real.log (y : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) hly_ge
  have hy16 : 16 ≤ y := by
    have hly_gt3 : (3 : ℝ) < Real.log (y : ℝ) := by
      have h1 : (10 : ℝ) ^ (1 : ℝ) ≤ L ^ (5 / 3 : ℝ) := by
        calc
          (10 : ℝ) ^ (1 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL_ge10 (by norm_num)
          _ ≤ L ^ (5 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1
      linarith
    have hy_gt16 : (16 : ℝ) < (y : ℝ) := by
      have he3 : (16 : ℝ) < Real.exp 3 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (2.7 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2
        linarith
      have h3 := Real.exp_lt_exp.mpr hly_gt3
      rw [Real.exp_log (by exact_mod_cast (by omega : 0 < y))] at h3
      linarith
    exact_mod_cast hy_gt16.le
  have hyR : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy16
  have hu1 : 1 ≤ u := (one_le_div hly_pos).mpr (Real.log_le_log (by linarith) (by exact_mod_cast hyN))
  have hL_ratio : L / Real.log (y : ℝ) ≤ L ^ (-(2 / 3 : ℝ)) := by
    rw [div_le_iff₀ hly_pos]
    calc
      L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ = L ^ (-(2 / 3 : ℝ)) * L ^ (5 / 3 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      _ ≤ L ^ (-(2 / 3 : ℝ)) * Real.log (y : ℝ) := mul_le_mul_of_nonneg_left hly_ge (Real.rpow_nonneg hL_pos.le _)
  have hL_inv_sqrt : L ^ (-(2 / 3 : ℝ)) ≤ 1 / (12 * C_base + 240 * C_step + 1000) := by
    have hM_pos : 0 < 12 * C_base + 240 * C_step + 1000 := by positivity
    have hM2 : (12 * C_base + 240 * C_step + 1000) ^ (2 : ℕ) ≤ L := (le_max_right _ _).trans hL_ge
    have hM_le_Lhalf : 12 * C_base + 240 * C_step + 1000 ≤ L ^ (1 / 2 : ℝ) := by
      calc
        12 * C_base + 240 * C_step + 1000
            = ((12 * C_base + 240 * C_step + 1000) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
        _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hM2 (by norm_num)
    have hL23 : L ^ (1 / 2 : ℝ) ≤ L ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg hL_pos.le, ← one_div]
    exact one_div_le_one_div_of_le hM_pos (hM_le_Lhalf.trans hL23)
  let k : ℕ := Nat.ceil (2 * u)
  have hu_le_uk : u ≤ 2 + (k : ℝ) / 2 := by
    have h1 : 2 * u ≤ (k : ℝ) := Nat.le_ceil (2 * u)
    linarith
  have huk_le_u3 : 2 + (k : ℝ) / 2 ≤ u + 3 := by
    have h1 : (k : ℝ) < 2 * u + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hlog_u10_le : Real.log (2 + (k : ℝ) / 2 + 13 / 2) ≤ 2 * L := by
    have hu_le_expL : u ≤ Real.exp L := by
      dsimp only [u]
      rw [hlogN_eq]
      have hly1 : 1 ≤ Real.log (y : ℝ) := by
        have h1 : (10 : ℝ) ^ (1 : ℝ) ≤ L ^ (5 / 3 : ℝ) :=
          (Real.rpow_le_rpow (by norm_num) hL_ge10 (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        rw [Real.rpow_one] at h1
        linarith
      exact div_le_self (Real.exp_pos L).le hly1
    have h10_le : (10 : ℝ) ≤ Real.exp L := by
      have h1 : (1 + L) ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
      linarith
    have hbound : 2 + (k : ℝ) / 2 + 13 / 2 ≤ Real.exp (2 * L) := by
      have h1 : 2 + (k : ℝ) / 2 + 13 / 2 ≤ 2 * Real.exp L := by linarith only [huk_le_u3, hu_le_expL, h10_le]
      have h2 : 2 ≤ Real.exp L := by linarith only [h10_le]
      have h3 : 2 * Real.exp L ≤ Real.exp L * Real.exp L := mul_le_mul_of_nonneg_right h2 (Real.exp_pos L).le
      rw [← Real.exp_add, show L + L = 2 * L by ring] at h3
      exact h1.trans h3
    have hlog := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) k]) hbound
    rwa [Real.log_exp] at hlog
  have hη_k : 6 * Real.log (2 + (k : ℝ) / 2 + 13 / 2) / Real.log (y : ℝ) ≤ 1 / 4 := by
    have h1 : 6 * Real.log (2 + (k : ℝ) / 2 + 13 / 2) / Real.log (y : ℝ) ≤ 12 * (L / Real.log (y : ℝ)) := by
      have h2 : 12 * (L / Real.log (y : ℝ)) = 12 * L / Real.log (y : ℝ) := by ring
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith only [hlog_u10_le]) hly_pos.le
    have h2 : 12 * (L / Real.log (y : ℝ)) ≤ 12 / (12 * C_base + 240 * C_step + 1000) := by
      have := mul_le_mul_of_nonneg_left (hL_ratio.trans hL_inv_sqrt) (by norm_num : (0 : ℝ) ≤ 12)
      linarith only [this, show (12 : ℝ) * (1 / (12 * C_base + 240 * C_step + 1000)) =
        12 / (12 * C_base + 240 * C_step + 1000) by ring]
    have h3 : 12 / (12 * C_base + 240 * C_step + 1000) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hC_base_pos, hC_step_pos]
    exact h1.trans (h2.trans h3)
  have hsmall_k : (C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤ 1 / 2 := by
    have hlog_uk : Real.log (2 + (k : ℝ) / 2) ≤ 2 * L :=
      (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)).trans hlog_u10_le
    have hnum : C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2) ≤ (C_base + 24 * C_step) * L := by
      nlinarith only [hC_base_pos, hC_step_pos, hL_ge10, hlog_uk]
    have h1 : (C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤
        (C_base + 24 * C_step) * (L / Real.log (y : ℝ)) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hnum hly_pos.le
    have h2 : (C_base + 24 * C_step) * (L / Real.log (y : ℝ)) ≤
        (C_base + 24 * C_step) / (12 * C_base + 240 * C_step + 1000) := by
      have := mul_le_mul_of_nonneg_left (hL_ratio.trans hL_inv_sqrt)
        (show (0 : ℝ) ≤ C_base + 24 * C_step by linarith only [hC_base_pos, hC_step_pos])
      rwa [mul_one_div] at this
    have h3 : (C_base + 24 * C_step) / (12 * C_base + 240 * C_step + 1000) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hC_base_pos, hC_step_pos]
    exact h1.trans (h2.trans h3)
  obtain ⟨hM_k, hm_k⟩ := hildebrand_iterated hC₁ hpsi hy16 k hη_k hsmall_k
  have hN_le_yuk : (N : ℝ) ≤ (y : ℝ) ^ (2 + (k : ℝ) / 2) := by
    have hN_eq : (N : ℝ) = (y : ℝ) ^ u := by
      dsimp only [u]
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hly_pos.ne',
        Real.exp_log (by exact_mod_cast (by omega : 0 < N))]
    rw [hN_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hu_le_uk
  have ha_ub : alpha y (N : ℝ) ≤
      1 + 2 * (C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) := by
    have h1 : alpha y (N : ℝ) ≤ max 1 (M_sup y (2 + (k : ℝ) / 2)) :=
      (alpha_le_M_sup (by omega) (by exact_mod_cast hyN) hN_le_yuk).trans (le_max_right _ _)
    have h2 := exp_le_one_add_two_mul
      (div_nonneg (by
        have hlk : 0 ≤ Real.log (2 + (k : ℝ) / 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        nlinarith only [hC_base_pos, hC_step_pos, hlk]) hly_pos.le)
      hsmall_k
    have hrew : 2 * ((C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ)) =
        2 * (C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) := by ring
    linarith only [h1, hM_k, h2, hrew]
  have ha_lb : 1 - (C_base + 18 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤ alpha y (N : ℝ) :=
    hm_k.trans (m_inf_le_alpha (by omega) (by exact_mod_cast hyN) hN_le_yuk)
  have hlog_u1_ge : (1 / 2 : ℝ) ≤ Real.log (u + 1) := by
    have h1 : Real.log 2 ≤ Real.log (u + 1) := Real.log_le_log (by norm_num) (by linarith)
    linarith only [h1, Real.log_two_gt_d9]
  have hlog_uk_le : Real.log (2 + (k : ℝ) / 2) ≤ 2 * Real.log (u + 1) := by
    have hsq : 2 + (k : ℝ) / 2 ≤ (u + 1) ^ (2 : ℕ) := by nlinarith only [hu1, huk_le_u3]
    have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) k]) hsq
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hbound_C : 2 * (C_base + 12 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤
      C_out * Real.log (u + 1) / Real.log (y : ℝ) := by
    apply div_le_div_of_nonneg_right _ hly_pos.le
    dsimp only [C_out]
    nlinarith only [hC_base_pos, hC_step_pos, hlog_u1_ge, hlog_uk_le]
  have hbound_C' : (C_base + 18 * C_step * Real.log (2 + (k : ℝ) / 2)) / Real.log (y : ℝ) ≤
      C_out * Real.log (u + 1) / Real.log (y : ℝ) := by
    apply div_le_div_of_nonneg_right _ hly_pos.le
    dsimp only [C_out]
    nlinarith only [hC_base_pos, hC_step_pos, hlog_u1_ge, hlog_uk_le]
  have halpha_eq_target :
      ((((Finset.Icc 1 N).filter (fun n : ℕ =>
          ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)).card : ℝ) / ((N : ℝ) * rho u)) =
      alpha y (N : ℝ) := by
    unfold alpha psiSmooth smoothSet
    rw [Nat.floor_natCast]
  rw [halpha_eq_target, abs_le]
  constructor <;> linarith only [ha_ub, ha_lb, hbound_C, hbound_C']

end Conjectures.Goldbach.Hildebrand1986Aux

theorem Conjectures.Goldbach.Hildebrand1986SmoothNumbersUniformDickman : (letI := Classical.propDecidable;
∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → ρ t > 0) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ρ t = 1) ∧
  (∀ t : ℝ, t > 1 → HasDerivAt ρ (-ρ (t - 1) / t) t) ∧
  ∀ ε : ℝ, ε > 0 → ∃ C : ℝ, C > 0 ∧ ∃ N₀ : ℕ, N₀ ≥ 16 ∧
    ∀ N y : ℕ, N ≥ N₀ → y ≥ 3 → y ≤ N →
      (y : ℝ) ≥ Real.exp ((Real.log (Real.log (N : ℝ))) ^ ((5 : ℝ) / 3 + ε)) →
      let u : ℝ := Real.log (N : ℝ) / Real.log (y : ℝ)
      |((((Finset.Icc 1 N).filter (fun n : ℕ =>
          ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)).card : ℝ) / ((N : ℝ) * ρ u)) - 1|
        ≤ C * Real.log (u + 1) / Real.log (y : ℝ)) := by
  exact Conjectures.Goldbach.Hildebrand1986Aux.hildebrand_of_grh LFunction_eq_zero_re
