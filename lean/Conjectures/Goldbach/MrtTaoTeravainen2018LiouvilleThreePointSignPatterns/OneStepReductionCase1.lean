import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionSplit

/-!
# One-Step Reduction Case 1: Rough Model Large

Handles the case where the Bohr-localized locally quadratic correlation with `lambdaQ (roughQ H)`
is at least `ε / 4`, using the Fundamental Lemma of the sieve (`lambdaQW_fl_approx`) to split into
Small-`d` Type I (`d ≤ min D D_cut`) and Large-`d` Type II (`D_cut < d ≤ D`, `k > D_cut`).
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

set_option maxHeartbeats 600000 in
/-- Case 1 of the One-Step Reduction: if the Bohr-localized locally quadratic correlation with
`lambdaQ (roughQ H)` exceeds `ε / 4`, then either the Small-`d` Type I trigger or the dyadic
Type II trigger fires. -/
theorem lambdaQ_case_to_corr_le {W H P N b w D_cut : ℕ} [NeZero P]
    (hWpos : 1 ≤ W) (hW_eq : primorial w = W) (hH16 : 16 ≤ H)
    (hb1 : 1 ≤ b) (hb : b < W) (hN : N = W * H + b)
    (hDcut_1 : 1 ≤ D_cut) (hDcut2_H : D_cut * D_cut ≤ H)
    {L ε c_II : ℝ} (hL : L = Real.log (H : ℝ)) (hL16 : (16 : ℝ) ≤ L)
    (hε : 0 < ε) (hcII_pos : 0 < c_II)
    (hcII_le1 : c_II ≤ ε / (32 * (W : ℝ) * Real.exp 8))
    (hDcut_sq : (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε) ≤ Real.sqrt (H : ℝ))
    (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hψ_b : ∀ z, ‖ψ z‖ ≤ 1) (hF_ap_le1 : ∀ n, ‖F_ap W b H P ψ φ t n‖ ≤ 1)
    (hCase1 : ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      (lambdaQ (roughQ H) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖)
    (hwt_b : ∀ d, |brunWtUpper ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H)) d| ≤ 1)
    (hwt_supp : ∀ d,
      brunWtUpper ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H)) d ≠ 0 →
      d ∣ (∏ p ∈ (Ioc w (roughQ H)).filter Nat.Prime, p) ∧ d ≤ sieveD H)
    (hsand : ∀ n,
      sieveTypeI ((Ioc w (roughQ H)).filter Nat.Prime)
        (brunWtLower ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H))) (W * n + b) ≤
        lambdaQW (roughQ H) w b n ∧
      lambdaQW (roughQ H) w b n ≤
        sieveTypeI ((Ioc w (roughQ H)).filter Nat.Prime)
          (brunWtUpper ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H))) (W * n + b))
    (hfl_err : (H : ℝ)⁻¹ * ∑ n ∈ Icc 1 H,
      (sieveTypeI ((Ioc w (roughQ H)).filter Nat.Prime)
        (brunWtUpper ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H))) (W * n + b) -
       sieveTypeI ((Ioc w (roughQ H)).filter Nat.Prime)
        (brunWtLower ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H))) (W * n + b)) ≤
      ε / (16 * (W : ℝ)))
    {Goal : Prop}
    (hTypeI_run : ∀ {D₁ : ℕ}, 1 ≤ D₁ → D₁ ≤ D_cut * D_cut →
      ∀ (wt_bd : ℕ → ℝ) {W_max η_I : ℝ}, 1 ≤ W_max → W_max ≤ 4 * L → 0 < η_I → c_II / L ^ 3 ≤ η_I →
      (∀ r ∈ Icc 1 D₁, wt_bd r ≤ W_max) → ∀ (lo hi : ℕ → ℕ),
      η_I * (H : ℝ) ≤ ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ →
      Goal)
    (hTypeII_run : ∀ {j₁ j₂ ℓ₁ ℓ₂ : ℕ}, j₁ ≤ j₂ → ℓ₁ ≤ ℓ₂ → j₂ ≤ Nat.log 2 N → ℓ₂ ≤ Nat.log 2 N →
      D_cut / 2 ≤ 2 ^ j₁ → D_cut / 2 ≤ 2 ^ ℓ₁ →
      ∀ (α_j β_ℓ : ℕ → ℕ → ℂ),
      (∀ j ∈ Icc j₁ j₂, ∀ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ‖α_j j u‖ ≤ 1) →
      (∀ ℓ ∈ Icc ℓ₁ ℓ₂, ∀ v ∈ Icc (2 ^ ℓ) (2 * 2 ^ ℓ), ‖β_ℓ ℓ v‖ ≤ 1) →
      (c_II / L ^ 9) * (H : ℝ) ≤ ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ →
      Goal) :
    Goal := by
  classical
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith only [hL16]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL16]
  set Q₁ := roughQ H
  set D := sieveD H
  set S_p := (Ioc w Q₁).filter Nat.Prime
  set P_I := ∏ p ∈ S_p, p
  set k := brunK Q₁ D
  have hSp : ∀ p ∈ S_p, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hQ_to_QW : ε / (4 * (W : ℝ)) ≤
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    have hφW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hWpos)
    have hφW_ge1 : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hWpos
    have hfac_eq :
        ((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) =
        (((Nat.totient W : ℝ) / (W : ℝ) : ℝ) : ℂ) *
          (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQ Q₁ (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold lambdaQW; rw [hW_eq, Complex.ofReal_mul]; ring
    rw [hfac_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hφW_pos hWposR)]
    calc ε / (4 * (W : ℝ)) = (1 / (W : ℝ)) * (ε / 4) := by ring
      _ ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * _ :=
          mul_le_mul (div_le_div_of_nonneg_right hφW_ge1 hWposR.le) hCase1 (by positivity) (by positivity)
  have hsieve_lb : (ε / (8 * (W : ℝ))) * (H : ℝ) ≤
      ‖∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    have hdiff :
        ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ ≤ ε / (16 * (W : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
      calc _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H,
              (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - sieveTypeI S_p (brunWtLower S_p k) (W * h + b)) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => by
              rw [norm_mul, norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
              have hnn : 0 ≤ sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h :=
                sub_nonneg.mpr (hsand h).2
              rw [abs_of_nonneg hnn]
              exact (mul_le_mul_of_nonneg_left (hψ_b _) hnn).trans (by rw [mul_one]; linarith [(hsand h).1])))
              (by positivity)
        _ ≤ ε / (16 * (W : ℝ)) := hfl_err
    have hrew :
        ((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) =
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) +
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun h _ => by push_cast; ring
    have htri := norm_sub_le
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
          ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
    have hsub :
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) -
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) - lambdaQW Q₁ w b h : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) =
        ((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQW Q₁ w b h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) := by
      linear_combination hrew
    rw [hsub] at htri
    have havg : ε / (8 * (W : ℝ)) ≤
        ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (sieveTypeI S_p (brunWtUpper S_p k) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
      have h48 : ε / (4 * (W : ℝ)) = ε / (8 * (W : ℝ)) + 2 * (ε / (16 * (W : ℝ))) := by ring
      have h16p : 0 < ε / (16 * (W : ℝ)) := by positivity
      linarith only [hQ_to_QW, htri, hdiff, h48, h16p]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos] at havg
    have hm := mul_le_mul_of_nonneg_right havg hHpos.le
    rw [mul_comm (H : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hHpos.ne', mul_one] at hm
    exact hm
  rw [sieveTypeI_sum_eq_F_ap hWpos hb1 hb hN S_p hSp (brunWtUpper S_p k) hwt_supp ψ φ t] at hsieve_lb
  set M_Sp : ℝ := (P_I : ℝ) / (Nat.totient P_I : ℝ)
  have hM_Sp_ge1 : 1 ≤ M_Sp := prod_primes_div_totient_ge_one hSp
  have hM_Sp_ub : M_Sp ≤ Real.exp 8 * L ^ 3 := by
    have hQ₁2 : 2 ≤ Q₁ := roughQ_ge_two hH16
    have hM := prod_primes_div_totient_le (S := S_p) hQ₁2 fun _ hp =>
      ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
    have hlogQ₁ : Real.log (Q₁ : ℝ) ≤ L := by
      have h1 : Real.log (Q₁ : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
        have hfl := Nat.floor_le (Real.exp_pos (L ^ (1 / 10 : ℝ))).le
        have hq : (Q₁ : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) := by simpa [Q₁, roughQ, hL] using hfl
        have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q₁)) hq
        rwa [Real.log_exp] at this
      have h2 := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h2; exact h1.trans h2
    exact hM.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₁))) hlogQ₁ 3) (Real.exp_pos 8).le)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hM_Sp_ge1])] at hsieve_lb
  have hDsum_lb : (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
      ‖∑ d ∈ Icc 1 D, (if d ∣ P_I then (brunWtUpper S_p k d : ℂ) else 0) *
        ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')‖ := by
    have h1 : (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) * M_Sp ≤ (ε / (8 * (W : ℝ))) * (H : ℝ) := by
      calc _ ≤ (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) * (Real.exp 8 * L ^ 3) :=
            mul_le_mul_of_nonneg_left hM_Sp_ub (by positivity)
        _ = (ε / (8 * (W : ℝ))) * (H : ℝ) := by field_simp [hWposR.ne', (Real.exp_pos 8).ne', hLpos.ne']
    exact le_of_mul_le_mul_left (by linarith [h1.trans hsieve_lb]) (by linarith only [hM_Sp_ge1] : 0 < M_Sp)
  let wtC : ℕ → ℂ := fun d => if d ∣ P_I then (brunWtUpper S_p k d : ℂ) else 0
  have hwtC_le1 : ∀ d, ‖wtC d‖ ≤ 1 := fun d => by
    dsimp [wtC]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hwt_b d
    · simp
  set D_sm := min D D_cut
  have hD1_pos : 1 ≤ D_sm := le_min (sieveD_ge_one (by omega)) hDcut_1
  have hsplit_D : ∑ d ∈ Icc 1 D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k') =
      (∑ d ∈ Icc 1 D_sm, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')) +
      (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')) := by
    rw [← Finset.sum_union]
    · congr 1; ext d; simp only [mem_Icc, mem_Ioc, mem_union, D_sm]; omega
    · exact Finset.disjoint_left.mpr fun d h1 h2 => by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; dsimp [D_sm] at *; omega
  rw [hsplit_D] at hDsum_lb
  by_cases hsm_big : (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
      ‖∑ d ∈ Icc 1 D_sm, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')‖
  · refine hTypeI_run hD1_pos ((min_le_right D D_cut).trans (Nat.le_mul_of_pos_right D_cut hDcut_1))
      (fun _ => 1) (W_max := 1) (η_I := ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3))
      le_rfl (by linarith only [hL16]) (by positivity) ?_ (fun _ _ => le_rfl)
      (fun _ => 1) (fun d => N / d) ?_
    · have h1 : c_II ≤ ε / (16 * (W : ℝ) * Real.exp 8) := hcII_le1.trans (div_le_div_of_nonneg_left hε.le
        (by positivity) (by linarith [show 0 < (W : ℝ) * Real.exp 8 by positivity]))
      calc c_II / L ^ 3 ≤ (ε / (16 * (W : ℝ) * Real.exp 8)) / L ^ 3 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3) := by ring
    · exact hsm_big.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
        rw [one_mul, norm_mul]; exact (mul_le_mul_of_nonneg_right (hwtC_le1 d) (norm_nonneg _)).trans_eq (one_mul _)))
  · push Not at hsm_big
    have hlg_lb : (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
        ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k')‖ := by
      have htr := norm_add_le
        (∑ d ∈ Icc 1 D_sm, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k'))
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k'))
      have h816 : (ε / (8 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) =
          2 * ((ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ)) := by ring
      linarith only [hDsum_lb, hsm_big, htr, h816]
    have hD_gt_cut : D_cut < D := by
      by_contra hle; push Not at hle
      have hemp : Ioc D_cut D = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, norm_zero] at hlg_lb
      have hpos : 0 < (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) := by positivity
      linarith only [hlg_lb, hpos]
    have hsplit_k : ∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k') =
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')) +
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Ioc D_cut (N / d), F_ap W b H P ψ φ t (d * k')) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_add, ← Finset.sum_union]
      · congr 2; ext k'; simp only [mem_Icc, mem_Ioc, mem_union]; omega
      · exact Finset.disjoint_left.mpr fun k' h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
    have hktail : ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')‖ ≤
        (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) := by
      have hD_sq : (D : ℝ) ≤ Real.sqrt (H : ℝ) := by
        have h1 : (D : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
        have h2 : (H : ℝ) ^ (1 / 100 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        rw [Real.sqrt_eq_rpow]; exact h1.trans h2
      have hstep1 : ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')‖ ≤
          ∑ _d ∈ Ioc D_cut D, (D_cut : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
          rw [norm_mul]
          have hin : ‖∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k')‖ ≤ (D_cut : ℝ) :=
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hF_ap_le1 _)).trans (by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
              exact_mod_cast min_le_right (N / d) D_cut)
          exact (mul_le_mul (hwtC_le1 d) hin (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hstep2 : ∑ _d ∈ Ioc D_cut D, (D_cut : ℝ) ≤ (D : ℝ) * (D_cut : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : D - D_cut ≤ D)) (Nat.cast_nonneg _)
      refine (hstep1.trans hstep2).trans ?_
      rw [show (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) =
          (H : ℝ) / (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε) by
            field_simp [hε.ne', hWposR.ne', (Real.exp_pos 8).ne', hLpos.ne'],
        le_div_iff₀ (by positivity)]
      calc (D : ℝ) * (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε)
          = (D : ℝ) * ((D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε)) := by ring
        _ ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := mul_le_mul hD_sq hDcut_sq (by positivity) (by positivity)
        _ = (H : ℝ) := Real.mul_self_sqrt hHpos.le
    rw [hsplit_k] at hlg_lb
    have hII_lb : (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) ≤
        ‖∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Ioc D_cut (N / d), F_ap W b H P ψ φ t (d * k')‖ := by
      have htr := norm_add_le
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Icc 1 (min (N / d) D_cut), F_ap W b H P ψ φ t (d * k'))
        (∑ d ∈ Ioc D_cut D, wtC d * ∑ k' ∈ Ioc D_cut (N / d), F_ap W b H P ψ φ t (d * k'))
      have h1632 : (ε / (16 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) =
          2 * ((ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ)) := by ring
      linarith only [hlg_lb, hktail, htr, h1632]
    have hDcut2_N : D_cut * D_cut ≤ N := hDcut2_H.trans (by rw [hN]; nlinarith)
    have hdyad := double_dyadic_Ioc_bound hDcut_1 hD_gt_cut.le hDcut2_N wtC (F_ap W b H P ψ φ t)
    have hD_leN : D ≤ N := by
      have h1 : (D : ℝ) ≤ (H : ℝ) := (Nat.floor_le (by positivity)).trans <| by
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H))
          (by norm_num : (1 / 100 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      exact (by exact_mod_cast h1 : D ≤ H).trans (by rw [hN]; nlinarith)
    have hcut_pow : D_cut / 2 ≤ 2 ^ Nat.log 2 D_cut := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D_cut
      rw [pow_succ, mul_comm] at h; omega
    have hη_weak : (c_II / L ^ 9) * (H : ℝ) ≤ (ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3)) * (H : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hHpos.le
      calc c_II / L ^ 9 ≤ (ε / (32 * (W : ℝ) * Real.exp 8)) / L ^ 3 :=
            div_le_div₀ (by positivity) hcII_le1 (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
        _ = ε / (32 * (W : ℝ) * Real.exp 8 * L ^ 3) := by ring
    exact hTypeII_run (Nat.log_mono_right hD_gt_cut.le)
      (Nat.log_mono_right ((Nat.le_div_iff_mul_le hDcut_1).mpr hDcut2_N))
      (Nat.log_mono_right hD_leN) (Nat.log_mono_right (Nat.div_le_self N D_cut)) hcut_pow hcut_pow
      (fun j u => if u ∈ dyadicSlice D_cut D j then wtC u else 0)
      (fun ℓ v => if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (1 : ℂ) else 0)
      (fun j _ u _ => by by_cases h : u ∈ dyadicSlice D_cut D j <;> simp [h, hwtC_le1])
      (fun _ _ _ _ => by split_ifs <;> simp)
      (hη_weak.trans (hII_lb.trans hdyad))

end

end MrtTt2018
