import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionSplit

/-!
# One-Step Reduction Case 2: Von Mangoldt Large

Handles the case where the Bohr-localized locally quadratic correlation with `vonMangoldt`
is at least `ε / 4`, using Vaughan's identity (`vaughan_typeI_typeII_split`) at `U = V = D_cut`
to split into Small-`d` Type I (`S₁` via Abel summation, `S₂`) and truncated dyadic Type II.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

set_option maxHeartbeats 600000 in
/-- Case 2 of the One-Step Reduction: if the Bohr-localized locally quadratic correlation with
`vonMangoldt` exceeds `ε / 4`, then either the Small-`d` Type I trigger or the dyadic
Type II trigger fires. -/
theorem vonMangoldt_case_to_corr_le {W H P N b D_cut : ℕ} [NeZero P]
    (hWpos : 1 ≤ W) (hH16 : 16 ≤ H) (hb1 : 1 ≤ b) (hb : b < W) (hN : N = W * H + b)
    (hDcut_1 : 1 ≤ D_cut) (hDcut2_H : D_cut * D_cut ≤ H)
    {L ε c_II : ℝ} (hL16 : (16 : ℝ) ≤ L)
    (hlogN_ge : L ≤ Real.log (N : ℝ)) (hlogN_le : Real.log (N : ℝ) ≤ 2 * L)
    (hε : 0 < ε) (hcII_pos : 0 < c_II)
    (hcII_le2 : c_II ≤ ε / (32 * 512))
    (hS0_bd : (D_cut : ℝ) * (2 * L) ≤ (ε / 32) * (H : ℝ))
    (hL_sq_T : 300000 * (W : ℝ) / ε ≤ (Real.log (N : ℝ)) ^ 2)
    (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hF_ap_le1 : ∀ n, ‖F_ap W b H P ψ φ t n‖ ≤ 1)
    (hCase2 : ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖)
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
  have hN16 : 16 ≤ N := by rw [hN]; nlinarith
  have hDcut2_N : D_cut * D_cut ≤ N := hDcut2_H.trans (by rw [hN]; nlinarith)
  have hlam_lb : (ε / 4) * (H : ℝ) ≤
      ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F_ap W b H P ψ φ t n‖ := by
    rw [sum_F_ap_eq hWpos hb1 hb hN ψ φ t (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos] at hCase2
    have hm := mul_le_mul_of_nonneg_right hCase2 hHpos.le
    rw [mul_comm (H : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hHpos.ne', mul_one] at hm
    exact hm
  have hvaugh := vaughan_typeI_typeII_split hDcut_1 hDcut_1 hDcut2_N (F_ap W b H P ψ φ t)
  have hS0 : ‖∑ n ∈ Icc 1 (min D_cut N), (ArithmeticFunction.vonMangoldt n : ℂ) * F_ap W b H P ψ φ t n‖ ≤
      (ε / 32) * (H : ℝ) := by
    calc _ ≤ ∑ _n ∈ Icc 1 (min D_cut N), (2 * L) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => by
            have hnI := mem_Icc.mp hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hL' : ArithmeticFunction.vonMangoldt n ≤ 2 * L :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                ((Real.log_le_log (Nat.cast_pos.mpr hnI.1) (by exact_mod_cast (hnI.2.trans (min_le_right _ _)))).trans hlogN_le)
            exact (mul_le_mul hL' (hF_ap_le1 n) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      _ = ((Icc 1 (min D_cut N)).card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D_cut : ℝ) * (2 * L) := mul_le_mul_of_nonneg_right
          (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact_mod_cast min_le_left D_cut N) (by positivity)
      _ ≤ (ε / 32) * (H : ℝ) := hS0_bd
  by_cases hS1_big : (ε / 16) * (H : ℝ) ≤
      ‖∑ d ∈ Icc 1 D_cut, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k' ∈ Icc (D_cut / d + 1) (N / d), (Real.log (k' : ℝ) : ℂ) * F_ap W b H P ψ φ t (d * k')‖
  · let hi_s1 : ℕ → ℕ := fun d =>
      if hne : (Icc (D_cut / d + 1) (N / d)).Nonempty then
        (Finset.exists_max_image (Icc (D_cut / d + 1) (N / d))
          (fun t' => ‖∑ k' ∈ Icc (D_cut / d + 1) t', F_ap W b H P ψ φ t (d * k')‖) hne).choose
      else 0
    have habel : ∀ d ∈ Icc 1 D_cut,
        ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k' ∈ Icc (D_cut / d + 1) (N / d), (Real.log (k' : ℝ) : ℂ) * F_ap W b H P ψ φ t (d * k')‖ ≤
        (4 * L) * ‖∑ k' ∈ Icc (D_cut / d + 1) (hi_s1 d), F_ap W b H P ψ φ t (d * k')‖ := by
      intro d _
      rw [norm_mul]
      have hmu1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact abs_moebius_le_one d
      refine ((mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
      by_cases hne : (Icc (D_cut / d + 1) (N / d)).Nonempty
      · have hab : D_cut / d + 1 ≤ N / d := by obtain ⟨x, hx⟩ := hne; have := mem_Icc.mp hx; omega
        have hspec := (Finset.exists_max_image (Icc (D_cut / d + 1) (N / d))
          (fun t' => ‖∑ k' ∈ Icc (D_cut / d + 1) t', F_ap W b H P ψ φ t (d * k')‖) hne).choose_spec
        have hhi_eq : hi_s1 d = (Finset.exists_max_image (Icc (D_cut / d + 1) (N / d))
          (fun t' => ‖∑ k' ∈ Icc (D_cut / d + 1) t', F_ap W b H P ψ φ t (d * k')‖) hne).choose :=
          dif_pos hne
        have ha1 : 1 ≤ D_cut / d + 1 := Nat.succ_pos (D_cut / d)
        have hnd_pos : 1 ≤ N / d := ha1.trans hab
        have hlog_nd : Real.log ((N / d : ℕ) : ℝ) ≤ 2 * L :=
          (Real.log_le_log (Nat.cast_pos.mpr hnd_pos) (by exact_mod_cast Nat.div_le_self N d)).trans hlogN_le
        have hns := norm_sum_log_mul_le ha1 hab
          (fun k' => F_ap W b H P ψ φ t (d * k')) (norm_nonneg _) hspec.2
        rw [← hhi_eq] at hns
        exact hns.trans (mul_le_mul_of_nonneg_right (by linarith only [hlog_nd]) (norm_nonneg _))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
    refine hTypeI_run hDcut_1 (Nat.le_mul_of_pos_right D_cut hDcut_1)
      (fun _ => 4 * L) (W_max := 4 * L) (η_I := ε / 16)
      (by linarith only [hL16]) le_rfl (by positivity) ?_ (fun _ _ => le_rfl)
      (fun d => D_cut / d + 1) hi_s1 (hS1_big.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum habel)))
    calc c_II / L ^ 3 ≤ c_II := div_le_self hcII_pos.le (one_le_pow₀ hL1)
      _ ≤ ε / (32 * 512) := hcII_le2
      _ ≤ ε / 16 := by linarith only [hε]
  · by_cases hS2_big : (ε / 16) * (H : ℝ) ≤
        ‖∑ r ∈ Icc 1 (D_cut * D_cut), (vaughanConvCoeff D_cut D_cut r : ℂ) *
          ∑ k' ∈ Icc (D_cut / r + 1) (N / r), F_ap W b H P ψ φ t (r * k')‖
    · refine hTypeI_run (by nlinarith) le_rfl (fun _ => 2 * L) (W_max := 2 * L) (η_I := ε / 16)
        (by linarith only [hL16]) (by linarith only [hL16])
        (by positivity) ?_ (fun _ _ => le_rfl) (fun r => D_cut / r + 1) (fun r => N / r) ?_
      · calc c_II / L ^ 3 ≤ c_II := div_le_self hcII_pos.le (one_le_pow₀ hL1)
          _ ≤ ε / (32 * 512) := hcII_le2
          _ ≤ ε / 16 := by linarith only [hε]
      · exact hS2_big.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hrN : r ≤ N := (mem_Icc.mp hr).2.trans hDcut2_N
          have hconv : |vaughanConvCoeff D_cut D_cut r| ≤ 2 * L :=
            (abs_vaughanConvCoeff_le_log D_cut D_cut r).trans
              ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hr).1) (show (r : ℝ) ≤ (N : ℝ) by exact_mod_cast hrN)).trans hlogN_le)
          exact mul_le_mul_of_nonneg_right hconv (norm_nonneg _)))
    · push Not at hS1_big hS2_big
      have hTII_sum : (ε / 16) * (H : ℝ) ≤
          ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
            ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
                (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) *
                F_ap W b H P ψ φ t (u * v)‖ := by
        have hεH : 0 < ε * (H : ℝ) := mul_pos hε hHpos
        linarith only [hlam_lb, hvaugh, hS0, hS1_big, hS2_big, hεH]
      let T : ℝ := (Real.log (N : ℝ)) ^ 8
      have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := hL1.trans hlogN_ge
      have hT_pos : 0 < T := by dsimp [T]; positivity
      have htail := vaughan_typeII_trunc_tail_le hDcut_1 hDcut_1 hN16 (F_ap W b H P ψ φ t) hF_ap_le1 hT_pos
      have htail_small : (9 * (Real.log (N : ℝ)) ^ 2) * (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) ≤
          (ε / 32) * (H : ℝ) := by
        have hN2 : (N : ℝ) ≤ 2 * (W : ℝ) * (H : ℝ) := by
          rw [hN]; push_cast; have : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
          nlinarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)]
        have h1log : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith only [hlogN1]
        have h1 : (9 * (Real.log (N : ℝ)) ^ 2) * (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) ≤
            (9216 * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) * (H : ℝ) := by
          calc _ ≤ (9 * (Real.log (N : ℝ)) ^ 2) *
                (32 * (2 * (W : ℝ) * (H : ℝ)) * (2 * Real.log (N : ℝ)) ^ 4 / (Real.log (N : ℝ)) ^ 8) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num))
                    (pow_le_pow_left₀ (by positivity) h1log 4) (by positivity) (by positivity)) hT_pos.le) (by positivity)
            _ = (9216 * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) * (H : ℝ) := by
                have hne : Real.log (N : ℝ) ≠ 0 := (by linarith only [hlogN1] : 0 < Real.log (N : ℝ)).ne'
                field_simp [hne]; ring
        have h2 : 9216 * (W : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ε / 32 := by
          rw [div_le_iff₀ (by positivity)]
          have hm := (div_le_iff₀ hε).mp hL_sq_T
          linarith only [hm, hWposR]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hHpos.le)
      let α_n : ℕ → ℕ → ℂ := fun j u =>
        ((Real.log (N : ℝ))⁻¹ : ℂ) *
          (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0)
      let β_n : ℕ → ℕ → ℂ := fun ℓ v =>
        ((T⁻¹ : ℝ) : ℂ) * (if (v.divisors.card : ℝ) ≤ T then
          (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) else 0)
      have hnorm_pull :
          ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
            ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
                (if (v.divisors.card : ℝ) ≤ T then
                  (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) else 0) *
                F_ap W b H P ψ φ t (u * v)‖ =
          (Real.log (N : ℝ) * T) *
            ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
                ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                  α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hln_ne : (Real.log (N : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith only [hlogN1] : Real.log (N : ℝ) ≠ 0)
        have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
        have hin : ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
              (if u ∈ dyadicSlice D_cut (N / D_cut) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
              (if (v.divisors.card : ℝ) ≤ T then
                (if v ∈ dyadicSlice D_cut (N / D_cut) ℓ then (vaughanTypeIICoeff D_cut v : ℂ) else 0) else 0) *
              F_ap W b H P ψ φ t (u * v) =
            ((Real.log (N : ℝ) * T : ℝ) : ℂ) *
              ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [α_n, β_n]; rw [Complex.ofReal_mul, Complex.ofReal_inv]
          field_simp [hln_ne, hT_ne]
        rw [hin, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith only [hlogN1]) hT_pos)]
      have htrunc_lb : (ε / 32) * (H : ℝ) ≤
          (Real.log (N : ℝ) * T) *
            ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
                ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                  α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
        rw [← hnorm_pull]; linarith only [hTII_sum, htail, htail_small]
      have hnorm_lb : (c_II / L ^ 9) * (H : ℝ) ≤
          ∑ j ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
            ∑ ℓ ∈ Icc (Nat.log 2 D_cut) (Nat.log 2 (N / D_cut)),
              ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                α_n j u * β_n ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
        have hlnT : Real.log (N : ℝ) * T ≤ 512 * L ^ 9 := by
          calc Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 8 = (Real.log (N : ℝ)) ^ 9 := by ring
            _ ≤ (2 * L) ^ 9 := pow_le_pow_left₀ (by linarith only [hlogN1]) hlogN_le 9
            _ = 512 * L ^ 9 := by ring
        have h1 : (Real.log (N : ℝ) * T) * ((c_II / L ^ 9) * (H : ℝ)) ≤ (ε / 32) * (H : ℝ) := by
          calc (Real.log (N : ℝ) * T) * ((c_II / L ^ 9) * (H : ℝ))
              ≤ (512 * L ^ 9) * ((ε / (32 * 512) / L ^ 9) * (H : ℝ)) :=
                mul_le_mul hlnT (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcII_le2 (by positivity)) hHpos.le)
                  (by positivity) (by positivity)
            _ = (ε / 32) * (H : ℝ) := by field_simp [hLpos.ne']
        exact le_of_mul_le_mul_left (h1.trans htrunc_lb) (mul_pos (by linarith only [hlogN1]) hT_pos)
      have hcut_pow : D_cut / 2 ≤ 2 ^ Nat.log 2 D_cut := by
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D_cut
        rw [pow_succ, mul_comm] at h; omega
      have hD_le_ND : D_cut ≤ N / D_cut := (Nat.le_div_iff_mul_le hDcut_1).mpr hDcut2_N
      exact hTypeII_run (Nat.log_mono_right hD_le_ND) (Nat.log_mono_right hD_le_ND)
        (Nat.log_mono_right (Nat.div_le_self N D_cut)) (Nat.log_mono_right (Nat.div_le_self N D_cut))
        hcut_pow hcut_pow α_n β_n
        (fun j _ u _ => by
          dsimp [α_n]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith only [hlogN1])]
          split_ifs with hu
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hu1 : 1 ≤ u := by have := (mem_filter.mp hu).2.1; omega
            have huN : u ≤ N := (mem_filter.mp hu).2.2.trans (Nat.div_le_self N D_cut)
            have hle : ArithmeticFunction.vonMangoldt u ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (Nat.cast_pos.mpr hu1) (show (u : ℝ) ≤ (N : ℝ) by exact_mod_cast huN))
            exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (inv_mul_cancel₀ (by linarith only [hlogN1]))
          · rw [norm_zero, mul_zero]; exact zero_le_one)
        (fun ℓ _ v _ => by
          dsimp [β_n]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos)]
          split_ifs with hvT hv
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left ((abs_vaughanTypeIICoeff_le_card_divisors D_cut v).trans hvT)
              (by positivity)).trans_eq (inv_mul_cancel₀ hT_pos.ne')
          · rw [norm_zero, mul_zero]; exact zero_le_one
          · rw [norm_zero, mul_zero]; exact zero_le_one)
        hnorm_lb

end

end MrtTt2018
