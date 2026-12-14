import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV3

/-!
# Bilinear Bombieri-Vinogradov on `𝓞 K7` - Part 4 (Main Theorem)

Assembles `shanks_bilinear_bv` on any balanced thin 3D embedding box `embBox L U` in `𝓞 K7`
by combining `bilinear_char_sum_reduction`, `kShiftedBilinSum_split`,
`boundary_strip_total_bound`, `separated_large_cond_bound`, and `separated_small_cond_bound`.
-/

namespace Shanks7

open NumberField Finset Complex Real
open scoped BigOperators Classical

noncomputable section

private lemma shanks_bilinear_bv_small_S {A B c_lo c_hi C_α C_β S0 S : ℝ}
    (hA : 0 < A) (hBpos : 0 < B) (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hS0_ge8 : 8 ≤ S0) (hS : 2 ≤ S) (hsmall : S ≤ S0)
    {L U : InfinitePlace K7 → ℝ}
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q : ℕ} (_hQ : 1 ≤ Q) (hQ_le : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) / (Real.log S) ^ B)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    (a : 𝓞 K7) :
    ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤
    (4000 * (2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β *
      (Real.log S0 + 1) * (Real.log S0) ^ A) * S ^ 3 / (Real.log S) ^ A := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hS0_pos : 0 < S0 := by linarith
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith)
  have hLpos : ∀ v, 0 < L v := fun v => lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
  have hlogS_le : Real.log S ≤ Real.log S0 := Real.log_le_log hSpos hsmall
  have hlogS0_pos : 0 < Real.log S0 := lt_of_lt_of_le hlogS_pos hlogS_le
  have hcard_box : ((embBox L U).card : ℝ) ≤ 1001 * (c_hi * S0) ^ 3 := by
    have hSbox : (1 : ℝ) ≤ c_hi * S0 := by nlinarith only [hhi, hS0_ge8]
    have hLU_box : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S0 := fun v =>
      ⟨(hLU v).2.1, by
        have hUv : U v ≤ c_hi * S0 :=
          (hLU v).2.2.2.trans (mul_le_mul_of_nonneg_left hsmall (by linarith))
        linarith [hLpos v]⟩
    have happ := (abs_le.1 (card_embBox_approx (by linarith) hLU_box)).2
    have hvol : ∏ v : InfinitePlace K7, (U v - L v) ≤ (c_hi * S0) ^ 3 := by
      rw [← prod_const_infinitePlace]
      exact Finset.prod_le_prod₀ (fun v _ => sub_nonneg.2 (hLU v).2.1) (fun v _ => (hLU_box v).2)
    have h12 : 1 + (c_hi * S0) ^ 2 ≤ 2 * (c_hi * S0) ^ 3 := by
      nlinarith only [hSbox, sq_nonneg (c_hi * S0)]
    have hnn : 0 ≤ (c_hi * S0) ^ 3 := by positivity
    linarith [div_le_self hnn (by norm_num : (1 : ℝ) ≤ 7)]
  have htau_box : ∀ x ∈ embBox L U, (kTau x : ℝ) ≤ kBallConst * (c_hi * S0) ^ 3 := by
    intro x hx
    have hx0 : x ≠ 0 := embBox_ne_zero hLpos hx
    have hsub : kDivisors x ⊆ kPrimaryBall (CMGold.nrm x) := fun d hd =>
      mem_kPrimaryBall.2 ⟨(mem_kDivisors.1 hd).2.1, CMGold.nrm_le_of_dvd hx0 (mem_kDivisors.1 hd).2.2⟩
    have hcard : (kTau x : ℝ) ≤ kBallConst * (CMGold.nrm x : ℝ) := by
      calc (kTau x : ℝ) ≤ ((kPrimaryBall (CMGold.nrm x)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ kBallConst * (CMGold.nrm x : ℝ) := card_kPrimaryBall_le _
    have hnrm : (CMGold.nrm x : ℝ) ≤ (c_hi * S0) ^ 3 := by
      have hnb := (embBox_nrm_bounds hLpos hx).2
      have hprod : ∏ v : InfinitePlace K7, U v ≤ (c_hi * S0) ^ 3 := by
        rw [← prod_const_infinitePlace]
        exact Finset.prod_le_prod₀ (fun v _ => (hLpos v).le.trans (hLU v).2.1)
          (fun v _ => (hLU v).2.2.2.trans (mul_le_mul_of_nonneg_left hsmall (by linarith)))
      exact hnb.trans hprod
    exact hcard.trans (mul_le_mul_of_nonneg_left hnrm kBallConst_pos.le)
  have hconv_bd : ∀ x ∈ embBox L U,
      ‖kConv α β x‖ ≤ kBallConst ^ 2 * (c_hi * S0) ^ 6 * C_α * C_β * (Real.log S0 + 1) := by
    intro x hx
    have hx0 : x ≠ 0 := embBox_ne_zero hLpos hx
    unfold kConv
    calc ‖∑ m ∈ kDivisors x, α m * β (kDiv x m)‖
        ≤ ∑ m ∈ kDivisors x, ‖α m * β (kDiv x m)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ kDivisors x,
            (C_α * (kBallConst * (c_hi * S0) ^ 3)) * (C_β * (Real.log S0 + 1)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul]
          have htm : (kTau m : ℝ) ≤ (kTau x : ℝ) := by
            exact_mod_cast kTau_le_of_dvd hx0 (mem_kDivisors.1 hm).2.2
          exact mul_le_mul
            ((hα m).trans (mul_le_mul_of_nonneg_left (htm.trans (htau_box x hx)) (by linarith)))
            ((hβ _).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
            (norm_nonneg _) (by have := kBallConst_pos; positivity)
      _ = (kTau x : ℝ) * ((C_α * (kBallConst * (c_hi * S0) ^ 3)) * (C_β * (Real.log S0 + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ (kBallConst * (c_hi * S0) ^ 3) *
            ((C_α * (kBallConst * (c_hi * S0) ^ 3)) * (C_β * (Real.log S0 + 1))) :=
          mul_le_mul_of_nonneg_right (htau_box x hx) (by have := kBallConst_pos; positivity)
      _ = kBallConst ^ 2 * (c_hi * S0) ^ 6 * C_α * C_β * (Real.log S0 + 1) := by ring
  have hsum_conv : ∑ x ∈ embBox L U, ‖kConv α β x‖ ≤
      1001 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1) := by
    calc ∑ x ∈ embBox L U, ‖kConv α β x‖
        ≤ ∑ _x ∈ embBox L U, (kBallConst ^ 2 * (c_hi * S0) ^ 6 * C_α * C_β * (Real.log S0 + 1)) :=
          Finset.sum_le_sum hconv_bd
      _ = ((embBox L U).card : ℝ) * (kBallConst ^ 2 * (c_hi * S0) ^ 6 * C_α * C_β * (Real.log S0 + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1001 * (c_hi * S0) ^ 3) * (kBallConst ^ 2 * (c_hi * S0) ^ 6 * C_α * C_β * (Real.log S0 + 1)) :=
          mul_le_mul_of_nonneg_right hcard_box (by have := kBallConst_pos; positivity)
      _ = 1001 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1) := by ring
  have hper_d : ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤
      2002 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1) := by
    intro d hd
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
    have hphi1 : (1 : ℝ) ≤ (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd0
    have hcong : ‖kBilinCong L U α β d a‖ ≤ ∑ x ∈ embBox L U, ‖kConv α β x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => norm_nonneg _)
    have hmain : ‖kBilinMain L U α β d‖ ≤ ∑ x ∈ embBox L U, ‖kConv α β x‖ := by
      unfold kBilinMain
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      have hinv : (kPhi d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi1
      calc (kPhi d : ℝ)⁻¹ * ‖∑ x ∈ (embBox L U).filter (fun x => IsCoprime x d), kConv α β x‖
          ≤ 1 * ∑ x ∈ embBox L U, ‖kConv α β x‖ :=
            mul_le_mul hinv ((norm_sum_le _ _).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => norm_nonneg _)) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc ‖kBilinCong L U α β d a - kBilinMain L U α β d‖
        ≤ ‖kBilinCong L U α β d a‖ + ‖kBilinMain L U α β d‖ := norm_sub_le _ _
      _ ≤ 2 * ∑ x ∈ embBox L U, ‖kConv α β x‖ := by linarith
      _ ≤ 2 * (1001 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1)) :=
          mul_le_mul_of_nonneg_left hsum_conv (by norm_num)
      _ = _ := by ring
  have hQ_bd : (Q : ℝ) ≤ (2 : ℝ) ^ B * (c_hi * S0) ^ 2 := by
    have hlogS_ge : (1 / 2 : ℝ) ≤ Real.log S := by
      have h2 := Real.log_two_gt_d9
      have hlg := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hS
      linarith
    have hQ1 : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) / (1 / 2 : ℝ) ^ B :=
      hQ_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by norm_num) hlogS_ge hBpos.le))
    have hinv2 : S ^ (3 / (2 : ℝ)) / (1 / 2 : ℝ) ^ B = (2 : ℝ) ^ B * S ^ (3 / (2 : ℝ)) := by
      rw [one_div, Real.inv_rpow (by norm_num), div_inv_eq_mul, mul_comm]
    rw [hinv2] at hQ1
    have hS32 : S ^ (3 / (2 : ℝ)) ≤ (c_hi * S0) ^ 2 := by
      have h1 : S ^ (3 / (2 : ℝ)) ≤ S ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : S ≤ c_hi * S0 := by nlinarith only [hhi, hsmall, hS0_pos]
      exact h1.trans (pow_le_pow_left₀ hSpos.le h2 2)
    exact hQ1.trans (mul_le_mul_of_nonneg_left hS32 (by positivity))
  have hcardQ : (((kPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤
      kBallConst * (2 : ℝ) ^ B * (c_hi * S0) ^ 2 := by
    calc (((kPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ)
        ≤ ((kPrimaryBall Q).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ kBallConst * (Q : ℝ) := card_kPrimaryBall_le Q
      _ ≤ kBallConst * ((2 : ℝ) ^ B * (c_hi * S0) ^ 2) :=
          mul_le_mul_of_nonneg_left hQ_bd kBallConst_pos.le
      _ = kBallConst * (2 : ℝ) ^ B * (c_hi * S0) ^ 2 := by ring
  have hratio : (1 : ℝ) ≤ S ^ 3 * ((Real.log S0) ^ A / (Real.log S) ^ A) := by
    have hS3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    have hlog_rat : (1 : ℝ) ≤ (Real.log S0) ^ A / (Real.log S) ^ A :=
      (one_le_div (Real.rpow_pos_of_pos hlogS_pos A)).2
        (Real.rpow_le_rpow hlogS_pos.le hlogS_le hA.le)
    nlinarith only [hS3, hlog_rat]
  calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖kBilinCong L U α β d a - kBilinMain L U α β d‖
      ≤ ∑ _d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
          (2002 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1)) :=
        Finset.sum_le_sum hper_d
    _ = (((kPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) *
          (2002 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (kBallConst * (2 : ℝ) ^ B * (c_hi * S0) ^ 2) *
          (2002 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1)) :=
        mul_le_mul_of_nonneg_right hcardQ (by have := kBallConst_pos; positivity)
    _ ≤ 4000 * (2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β * (Real.log S0 + 1) := by
        have hnn : 0 ≤ (2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β *
            (Real.log S0 + 1) := by have := kBallConst_pos; positivity
        have : (kBallConst * (2 : ℝ) ^ B * (c_hi * S0) ^ 2) *
            (2002 * kBallConst ^ 2 * (c_hi * S0) ^ 9 * C_α * C_β * (Real.log S0 + 1)) =
            2002 * ((2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β *
              (Real.log S0 + 1)) := by ring
        linarith
    _ ≤ (4000 * (2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β *
          (Real.log S0 + 1)) * (S ^ 3 * ((Real.log S0) ^ A / (Real.log S) ^ A)) :=
        le_mul_of_one_le_right (by have := kBallConst_pos; positivity) hratio
    _ = (4000 * (2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β *
          (Real.log S0 + 1) * (Real.log S0) ^ A) * S ^ 3 / (Real.log S) ^ A := by ring

theorem shanks_bilinear_bv (A δ c_lo c_hi C_α C_β : ℝ)
    (hA : 0 < A) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) :
    ∃ B E : ℝ, 0 < B ∧ 0 < E ∧ ∀ C_sw : ℝ, 1 ≤ C_sw → ∃ C : ℝ, 0 < C ∧
    ∀ S : ℝ, 2 ≤ S →
    ∀ L U : InfinitePlace K7 → ℝ,
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S) →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ S ^ (3 / 2 : ℝ) / (Real.log S) ^ B →
    ∀ α β : 𝓞 K7 → ℂ,
      (∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ)) →
      (∀ m, α m ≠ 0 → S ^ (3 * δ) ≤ (CMGold.nrm m : ℝ) ∧ (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - δ))) →
      (∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1)) →
      (∀ k, β k ≠ 0 → Prime k) →
      (∀ S' : ℝ, S ^ δ ≤ S' → S' ≤ S → ∀ L' U' : InfinitePlace K7 → ℝ,
        (∀ v, c_lo / (2 * cmax7) * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v < 2 * L' v ∧ U' v ≤ (2 * c_hi / cmin7) * S') →
        ∀ c : 𝓞 K7, c ≠ 0 → (CMGold.nrm c : ℝ) ≤ (Real.log S) ^ B →
        ∀ χ : CMGold.QChar c, χ ≠ 1 →
          ‖∑ k ∈ embBox L' U', β k * CMGold.qCharEval χ k‖ ≤ C_sw * S' ^ 3 / (Real.log S) ^ E) →
      ∀ a : 𝓞 K7,
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤ C * S ^ 3 / (Real.log S) ^ A := by
  let B : ℝ := 15 * A + 1800
  let E : ℝ := 16 * A + 2000
  have hBpos : 0 < B := by dsimp only [B]; linarith
  have hEpos : 0 < E := by dsimp only [E]; linarith
  refine ⟨B, E, hBpos, hEpos, ?_⟩
  intro C_sw hCsw
  let eps : ℝ := min (1 / 4 : ℝ) (3 * δ / 2)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by linarith)
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (20 * A + 3000) heps_pos
  have hev2 := Filter.eventually_ge_atTop (max (Real.exp 2) ((cmax7 / cmin7) ^ 2))
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S0_raw, hS0_raw⟩ := hev
  let S0 : ℝ := max 8 S0_raw
  have hS0_ge8 : 8 ≤ S0 := le_max_left 8 S0_raw
  have hS0_pos : 0 < S0 := by linarith
  let K_hi : ℝ := c_hi / cmin7 ^ 2
  let K_M : ℝ := max (cmax7 / cmin7) K_hi
  let C_bd : ℝ := kBdryConst c_hi
  let C_lg : ℝ := 10 ^ 5 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 10
  let C_sm : ℝ := 10 * kBallConst * (12 * kBallConst) ^ 6
  have hKM1 : (1 : ℝ) ≤ K_M := le_trans cmin7_le_cmax7_div (le_max_left _ _)
  have hCbd_pos : 0 < C_bd := kBdryConst_pos hhi
  have hClg_pos : 0 < C_lg := by
    dsimp only [C_lg]
    have := kBallConst_pos; have := kLSBoxC_pos
    positivity
  have hCsm_pos : 0 < C_sm := by
    dsimp only [C_sm]
    have := kBallConst_pos
    positivity
  let Csmall : ℝ :=
    4000 * (2 : ℝ) ^ B * kBallConst ^ 3 * (c_hi * S0) ^ 11 * C_α * C_β *
      (Real.log S0 + 1) * (Real.log S0) ^ A
  let Cbig : ℝ :=
    (12 * kBallConst) ^ 2 *
      (4 * ((2 : ℝ) ^ 8) ^ 9 * C_bd * C_α * C_β +
       4 * 216 * 2 ^ 12 * C_lg * C_α * C_β +
       2 * 2 ^ 9 * C_sm * C_α * (C_sw + C_β))
  have hCbig_pos : 0 < Cbig := by
    dsimp only [Cbig]
    have := kBallConst_pos
    positivity
  refine ⟨max Csmall Cbig, lt_of_lt_of_le hCbig_pos (le_max_right Csmall Cbig), ?_⟩
  intro S hS L U hLU Q hQ hQ_le α β hα hα_supp hβ hβ_prime hsw a
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith)
  have hLpos : ∀ v, 0 < L v := fun v => lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
  by_cases hsmall : S ≤ S0
  · exact (shanks_bilinear_bv_small_S hA hBpos hlo hhi hCα hCβ hS0_ge8 hS hsmall hLU hQ hQ_le hα hβ a).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Csmall Cbig) (by positivity))
        (by positivity))
  · -- Large-S regime (`S > S0`): combine Pieces 1, 2, 3
    push Not at hsmall
    have hS_ge_raw : S0_raw ≤ S := (le_max_right 8 S0_raw).trans hsmall.le
    obtain ⟨hlog_rpow, hS_ge_max⟩ := hS0_raw S hS_ge_raw
    have hS_ge_exp2 : Real.exp 2 ≤ S := (le_max_left _ _).trans hS_ge_max
    have hS_ge_rat : (cmax7 / cmin7) ^ 2 ≤ S := (le_max_right _ _).trans hS_ge_max
    let lS : ℝ := Real.log S
    have hlS2 : (2 : ℝ) ≤ lS := by
      dsimp only [lS]
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 2) hS_ge_exp2
    have hlS1 : (1 : ℝ) ≤ lS := by linarith
    have hlS0 : 0 < lS := by linarith
    have hL_le : Real.log S + 1 ≤ 2 * lS := by dsimp only [lS]; linarith
    have hQ_le_S32 : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) :=
      hQ_le.trans (div_le_self (by positivity) (Real.one_le_rpow hlS1 hBpos.le))
    have hQS3 : (Q : ℝ) ≤ S ^ 3 := by
      refine hQ_le_S32.trans ?_
      rw [← Real.rpow_natCast S 3]
      exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 6 * lS := by
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have hlg := Real.log_le_log hQpos hQS3
      rw [Real.log_pow] at hlg; push_cast at hlg; dsimp only [lS]; linarith
    -- Parameters `Δ`, `R`, `J`, `L₀`
    let Δ : ℝ := lS ^ (-(4 * A + 400))
    have hΔpos : 0 < Δ := Real.rpow_pos_of_pos hlS0 _
    have hΔ1 : Δ ≤ 1 := by
      dsimp only [Δ]
      rw [Real.rpow_neg hlS0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlS1 (by linarith))
    let R : ℝ := 1 + Δ
    have hR1 : 1 < R := by dsimp only [R]; linarith
    have hlogR_ge : Δ / 2 ≤ Real.log R := by
      have h1 : 1 - 1 / R ≤ Real.log R := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith : 0 < R))
        rw [Real.log_inv] at this
        linarith [one_div R]
      have h2 : 1 - 1 / R = Δ / R := by
        dsimp only [R]; field_simp [(by linarith : (1 : ℝ) + Δ ≠ 0)]; ring
      have h3 : Δ / 2 ≤ Δ / R :=
        div_le_div_of_nonneg_left hΔpos.le (by linarith) (by dsimp only [R]; linarith)
      linarith
    have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le (by positivity) hlogR_ge
    let J : ℕ := ⌈Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R⌉₊ + 1
    have hJ_gt : (cmax7 / cmin7) ^ 2 * S < R ^ J := by
      have hlt : Real.log ((cmax7 / cmin7) ^ 2 * S) < (J : ℝ) * Real.log R := by
        have hc := Nat.le_ceil (Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R)
        have hJeq : (J : ℝ) = (⌈Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R⌉₊ : ℝ) + 1 := by
          dsimp only [J]; push_cast; ring
        have hmul := (div_le_iff₀ hlogR_pos).1 hc
        nlinarith only [hJeq, hmul, hlogR_pos]
      calc (cmax7 / cmin7) ^ 2 * S
          = Real.exp (Real.log ((cmax7 / cmin7) ^ 2 * S)) :=
            (Real.exp_log (mul_pos (sq_pos_of_pos (div_pos cmax7_pos cmin7_pos)) hSpos)).symm
        _ < Real.exp ((J : ℝ) * Real.log R) := Real.exp_lt_exp.2 hlt
        _ = R ^ J := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) J)]
    have hJ_le : (J : ℝ) ≤ 6 * lS ^ (4 * A + 401) := by
      have hlog_num : Real.log ((cmax7 / cmin7) ^ 2 * S) ≤ 2 * lS := by
        have hprod_le : (cmax7 / cmin7) ^ 2 * S ≤ S * S :=
          mul_le_mul_of_nonneg_right hS_ge_rat hSpos.le
        have hlg := Real.log_le_log
          (mul_pos (sq_pos_of_pos (div_pos cmax7_pos cmin7_pos)) hSpos) hprod_le
        rw [Real.log_mul hSpos.ne' hSpos.ne'] at hlg
        dsimp only [lS]; linarith
      have hlog_nn : 0 ≤ Real.log ((cmax7 / cmin7) ^ 2 * S) := by
        refine Real.log_nonneg ?_
        have h1 : (1 : ℝ) ≤ (cmax7 / cmin7) ^ 2 := one_le_pow₀ cmin7_le_cmax7_div
        nlinarith only [h1, hS1]
      have h1 : (J : ℝ) ≤ Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R + 2 := by
        have := Nat.ceil_lt_add_one (div_nonneg hlog_nn hlogR_pos.le)
        have hJeq : (J : ℝ) = (⌈Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R⌉₊ : ℝ) + 1 := by
          dsimp only [J]; push_cast; ring
        linarith
      have h2 : Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R ≤ 4 * lS ^ (4 * A + 401) := by
        calc Real.log ((cmax7 / cmin7) ^ 2 * S) / Real.log R
            ≤ (2 * lS) / (Δ / 2) :=
              div_le_div₀ (by positivity) hlog_num (by positivity) hlogR_ge
          _ = 4 * (lS * lS ^ (4 * A + 400)) := by
              dsimp only [Δ]; rw [Real.rpow_neg hlS0.le, div_div_eq_mul_div,
                div_inv_eq_mul]; ring
          _ = 4 * lS ^ (4 * A + 401) := by
              have h1 : lS * lS ^ (4 * A + 400) = lS ^ (1 : ℝ) * lS ^ (4 * A + 400) := by
                rw [Real.rpow_one]
              rw [h1, ← Real.rpow_add hlS0]; congr 2; ring
      have hge1 : (1 : ℝ) ≤ lS ^ (4 * A + 401) := Real.one_le_rpow hlS1 (by linarith)
      linarith
    let L₀ : ℕ := ⌊lS ^ B⌋₊
    have hlSB_ge2 : (2 : ℝ) ≤ lS ^ B := by
      have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ lS ^ B := by
        calc (2 : ℝ) ^ (1 : ℝ) ≤ lS ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hlS2 (by norm_num)
          _ ≤ lS ^ B := Real.rpow_le_rpow_of_exponent_le hlS1 (by dsimp only [B]; linarith)
      simpa using h1
    have hL₀1 : 1 ≤ L₀ := Nat.le_floor (by push_cast; linarith only [hlSB_ge2])
    have hL₀_le : (L₀ : ℝ) ≤ lS ^ B := Nat.floor_le (by positivity)
    have hL₀_ge : lS ^ B / 2 ≤ (L₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (lS ^ B)
      linarith
    -- Step 1: Primitive character reduction
    have hred := bilinear_char_sum_reduction (U := U) hLpos hS1 hδ2 hQ α β hα_supp a
    -- Step 2: Split each `‖kShiftedBilinSum‖` into separated sum + boundary strip
    have hsplit_all :
        ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
                (fun c => 1 < CMGold.nrm c),
              (1 / (kPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                  ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                    ‖kShiftedBilinSum L U S δ α β g h χ‖) ≤
        (∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
                (fun c => 1 < CMGold.nrm c),
              (1 / (kPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                  ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                    ‖∑ z' ∈ kBoundarySet L U g h R,
                      kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖)) +
        (∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
                (fun c => L₀ < CMGold.nrm c),
              (1 / (kPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                  ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                    ∑ j ∈ gridIdx J,
                      ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                      ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)) +
        (∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
                (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
              (1 / (kPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                  ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                    ∑ j ∈ gridIdx J,
                      ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                      ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hgB => ?_
      refine Finset.sum_le_sum fun h hhB => ?_
      have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
      have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set Qgh := Q / CMGold.nrm (kPrimaryLcm g h)
      let f_sep (c : 𝓞 K7) : ℝ :=
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ∑ j ∈ gridIdx J,
              ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
              ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)
      have hf_sep_nn : ∀ c, 0 ≤ f_sep c := fun c => by
        dsimp only [f_sep]; refine mul_nonneg (by positivity) ?_
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsplit_c :
          ∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c), f_sep c ≤
          (∑ c ∈ (kPrimaryBall Qgh).filter (fun c => L₀ < CMGold.nrm c), f_sep c) +
          (∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀), f_sep c) := by
        have hsub : (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c) ⊆
            ((kPrimaryBall Qgh).filter (fun c => L₀ < CMGold.nrm c)) ∪
            ((kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀)) := by
          intro c hc
          rcases Finset.mem_filter.1 hc with ⟨hcB, hgt1⟩
          rw [Finset.mem_union]
          by_cases hle : CMGold.nrm c ≤ L₀
          · right; exact Finset.mem_filter.2 ⟨hcB, hgt1, hle⟩
          · left; exact Finset.mem_filter.2 ⟨hcB, by omega⟩
        have hdisj : Disjoint ((kPrimaryBall Qgh).filter (fun c => L₀ < CMGold.nrm c))
            ((kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀)) := by
          rw [Finset.disjoint_left]
          intro c h1 h2
          have := (Finset.mem_filter.1 h1).2
          have := (Finset.mem_filter.1 h2).2.2
          omega
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf_sep_nn c
      have htri_c :
          ∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c),
            (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ‖kShiftedBilinSum L U S δ α β g h χ‖) ≤
          (∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c),
            (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ‖∑ z' ∈ kBoundarySet L U g h R,
                  kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖)) +
          ∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c), f_sep c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        dsimp only [f_sep]
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs with hc
        · simp
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [kShiftedBilinSum_split hLpos (fun v => (hLU v).2.1) hS1 hδ hδ2 hgp hhp χ hΔpos J hJ_gt]
          have h1 := norm_add_le
            (∑ j ∈ gridIdx J,
              (∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m') *
              (∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'))
            (∑ z' ∈ kBoundarySet L U g h R,
              kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z')
          have h2 : ‖∑ j ∈ gridIdx J,
                (∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m') *
                (∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k')‖ ≤
              ∑ j ∈ gridIdx J,
                ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
          linarith
      linarith
    -- Apply Piece 1, Piece 2, Piece 3
    have hP1 := boundary_strip_total_bound hS hδ2 hlo hhi hCα hCβ hΔpos hΔ1 hLU hQ hQS3 hα hβ J
    have hP2 := separated_large_cond_bound hS hδ hδ2 hlo hhi hCα hCβ hΔpos hΔ1 hLU hQ hL₀1 hQS3 hα hβ J
    have hP3 := separated_small_cond_bound hS hδ hδ2 hlo hhi hCα hCβ hCsw hΔpos hΔ1 hLU hQ hL₀1 hQS3
      hL₀_le hα hβ hβ_prime hsw J
    -- Helper: power saving `lS ^ p ≤ S ^ q` whenever `p ≤ 20 * A + 3000` and `eps ≤ q`
    have hpow_save : ∀ p q : ℝ, p ≤ 20 * A + 3000 → eps ≤ q → lS ^ p ≤ S ^ q := by
      intro p q hp hq
      calc lS ^ p ≤ lS ^ (20 * A + 3000) := Real.rpow_le_rpow_of_exponent_le hlS1 hp
        _ ≤ S ^ eps := hlog_rpow
        _ ≤ S ^ q := Real.rpow_le_rpow_of_exponent_le hS1 hq
    -- Bound Piece 1 * lS^2
    set L_log : ℝ := Real.log S + 1
    have hL_le' : L_log ≤ 2 * lS := hL_le
    have hP1_final : lS ^ 2 *
        (C_bd * C_α * C_β * (L_log ^ 8) ^ 9 *
          (Δ ^ (1 / (4 : ℝ)) * S ^ 3 +
           Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
           S ^ (11 / (4 : ℝ)) +
           (Q : ℝ) * S ^ (5 / (4 : ℝ)))) ≤
        (4 * ((2 : ℝ) ^ 8) ^ 9 * C_bd * C_α * C_β) * (S ^ 3 / lS ^ A) := by
      have hlog72 : (L_log ^ 8) ^ 9 ≤ ((2 : ℝ) ^ 8) ^ 9 * (lS ^ 8) ^ 9 := by
        have hL_nn : 0 ≤ L_log := by dsimp only [L_log]; positivity
        calc (L_log ^ 8) ^ 9 ≤ ((2 * lS) ^ 8) ^ 9 :=
              pow_le_pow_left₀ (pow_nonneg hL_nn 8) (pow_le_pow_left₀ hL_nn hL_le' 8) 9
          _ = ((2 : ℝ) ^ 8) ^ 9 * (lS ^ 8) ^ 9 := by rw [mul_pow, mul_pow]
      have hl74_eq : lS ^ 2 * (lS ^ 8) ^ 9 = lS ^ (74 : ℝ) := by
        rw [← Real.rpow_natCast lS 2, ← Real.rpow_natCast lS 8,
          ← Real.rpow_natCast _ 9, ← Real.rpow_mul hlS0.le, ← Real.rpow_add hlS0]
        congr 1; norm_num
      have hΔ14 : Δ ^ (1 / (4 : ℝ)) = lS ^ (-(A + 100)) := by
        dsimp only [Δ]; rw [← Real.rpow_mul hlS0.le]; congr 1; ring
      have ht1 : lS ^ (74 : ℝ) * (Δ ^ (1 / (4 : ℝ)) * S ^ 3) ≤ S ^ 3 / lS ^ A := by
        rw [hΔ14]
        have h1 : lS ^ (74 : ℝ) * lS ^ (-(A + 100)) = lS ^ (-(A + 26)) := by
          rw [← Real.rpow_add hlS0]; congr 1; ring
        have h2 : lS ^ (-(A + 26)) ≤ lS ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le hlS1 (by linarith)
        rw [← mul_assoc, h1]
        calc lS ^ (-(A + 26)) * S ^ 3 ≤ lS ^ (-A) * S ^ 3 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = S ^ 3 / lS ^ A := by rw [Real.rpow_neg hlS0.le, inv_mul_eq_div]
      have ht2 : lS ^ (74 : ℝ) * (Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ))) ≤ S ^ 3 / lS ^ A := by
        have hQS3_eq : (Q : ℝ) * S ^ (3 / (2 : ℝ)) ≤ S ^ 3 := by
          calc (Q : ℝ) * S ^ (3 / (2 : ℝ)) ≤ S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hQ_le_S32 (by positivity)
            _ = S ^ 3 := by
                rw [← Real.rpow_add hSpos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = (3 : ℕ) by norm_num,
                  Real.rpow_natCast]
        have hle : lS ^ (74 : ℝ) * (Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ))) ≤
            lS ^ (74 : ℝ) * (Δ ^ (1 / (4 : ℝ)) * S ^ 3) := by
          rw [mul_assoc (Δ ^ (1 / (4 : ℝ)))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQS3_eq (by positivity))
            (by positivity)
        exact hle.trans ht1
      have ht3 : lS ^ (74 : ℝ) * S ^ (11 / (4 : ℝ)) ≤ S ^ 3 / lS ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlS0 A)]
        have hps := hpow_save (A + 74) (1 / 4 : ℝ) (by linarith) (min_le_left _ _)
        calc lS ^ (74 : ℝ) * S ^ (11 / (4 : ℝ)) * lS ^ A
            = lS ^ (A + 74) * S ^ (11 / (4 : ℝ)) := by
              rw [Real.rpow_add hlS0]; ring
          _ ≤ S ^ (1 / (4 : ℝ)) * S ^ (11 / (4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hps (by positivity)
          _ = S ^ 3 := by
              rw [← Real.rpow_add hSpos, show (1 / (4 : ℝ)) + (11 / (4 : ℝ)) = (3 : ℕ) by norm_num,
                Real.rpow_natCast]
      have ht4 : lS ^ (74 : ℝ) * ((Q : ℝ) * S ^ (5 / (4 : ℝ))) ≤ S ^ 3 / lS ^ A := by
        have h1 : (Q : ℝ) * S ^ (5 / (4 : ℝ)) ≤ S ^ (11 / (4 : ℝ)) := by
          calc (Q : ℝ) * S ^ (5 / (4 : ℝ)) ≤ S ^ (3 / (2 : ℝ)) * S ^ (5 / (4 : ℝ)) :=
                mul_le_mul_of_nonneg_right hQ_le_S32 (by positivity)
            _ = S ^ (11 / (4 : ℝ)) := by rw [← Real.rpow_add hSpos]; norm_num
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ht3
      have hrearr_p1' : ∀ (a b c d e f t1 t2 t3 t4 : ℝ),
          a * (b * c * d * (e * f) * (t1 + t2 + t3 + t4)) =
          (e * b * c * d) * ((a * f) * t1 + (a * f) * t2 + (a * f) * t3 + (a * f) * t4) := by
        intro a b c d e f t1 t2 t3 t4; ring
      calc lS ^ 2 * (C_bd * C_α * C_β * (L_log ^ 8) ^ 9 *
            (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
              S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))))
          ≤ lS ^ 2 * (C_bd * C_α * C_β * (((2 : ℝ) ^ 8) ^ 9 * (lS ^ 8) ^ 9) *
            (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
              S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ)))) := by gcongr
        _ = (((2 : ℝ) ^ 8) ^ 9 * C_bd * C_α * C_β) *
            (lS ^ (74 : ℝ) * (Δ ^ (1 / (4 : ℝ)) * S ^ 3) +
             lS ^ (74 : ℝ) * (Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ))) +
             lS ^ (74 : ℝ) * S ^ (11 / (4 : ℝ)) +
             lS ^ (74 : ℝ) * ((Q : ℝ) * S ^ (5 / (4 : ℝ)))) := by
            rw [hrearr_p1', hl74_eq]
        _ ≤ (((2 : ℝ) ^ 8) ^ 9 * C_bd * C_α * C_β) * (4 * (S ^ 3 / lS ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4]) (by positivity)
        _ = (4 * ((2 : ℝ) ^ 8) ^ 9 * C_bd * C_α * C_β) * (S ^ 3 / lS ^ A) := by ring
    -- Bound Piece 2 * lS^2
    have hP2_final : lS ^ 2 *
        (C_lg * C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 10 *
          ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) ≤
        (4 * 216 * 2 ^ 12 * C_lg * C_α * C_β) * (S ^ 3 / lS ^ A) := by
      have hJ3 : (J : ℝ) ^ 3 ≤ 216 * lS ^ (12 * A + 1203) := by
        calc (J : ℝ) ^ 3 ≤ (6 * lS ^ (4 * A + 401)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ_le 3
          _ = 216 * (lS ^ (4 * A + 401)) ^ (3 : ℕ) := by ring
          _ = 216 * lS ^ (12 * A + 1203) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlS0.le]; congr 2; ring
      have hlog10 : (Real.log S + 1) ^ 10 ≤ 2 ^ 10 * lS ^ 10 := by
        calc (Real.log S + 1) ^ 10 ≤ (2 * lS) ^ 10 := pow_le_pow_left₀ (by positivity) hL_le 10
          _ = 2 ^ 10 * lS ^ 10 := by ring
      have hfac_eq : lS ^ 2 * (lS ^ (12 * A + 1203) * lS ^ 10) = lS ^ (12 * A + 1215) := by
        have h12 : lS ^ 2 * lS ^ 10 = lS ^ (12 : ℝ) := by
          rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        calc lS ^ 2 * (lS ^ (12 * A + 1203) * lS ^ 10)
            = lS ^ (12 * A + 1203) * (lS ^ 2 * lS ^ 10) := by ring
          _ = lS ^ (12 * A + 1203) * lS ^ (12 : ℝ) := by rw [h12]
          _ = lS ^ (12 * A + 1215) := by rw [← Real.rpow_add hlS0]; congr 1; ring
      have ht1 : lS ^ (12 * A + 1215) * ((Q : ℝ) * S ^ (3 / (2 : ℝ))) ≤ S ^ 3 / lS ^ A := by
        have hQS : (Q : ℝ) * S ^ (3 / (2 : ℝ)) ≤ S ^ 3 / lS ^ B := by
          calc (Q : ℝ) * S ^ (3 / (2 : ℝ)) ≤ (S ^ (3 / (2 : ℝ)) / lS ^ B) * S ^ (3 / (2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hQ_le (by positivity)
            _ = (S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ))) / lS ^ B := by ring
            _ = S ^ 3 / lS ^ B := by
                rw [← Real.rpow_add hSpos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = (3 : ℕ) by norm_num,
                  Real.rpow_natCast]
        have hlog_le : lS ^ (12 * A + 1215) * lS ^ A ≤ lS ^ B := by
          rw [← Real.rpow_add hlS0]
          exact Real.rpow_le_rpow_of_exponent_le hlS1 (by dsimp only [B]; linarith)
        calc lS ^ (12 * A + 1215) * ((Q : ℝ) * S ^ (3 / (2 : ℝ)))
            ≤ lS ^ (12 * A + 1215) * (S ^ 3 / lS ^ B) :=
              mul_le_mul_of_nonneg_left hQS (by positivity)
          _ ≤ S ^ 3 / lS ^ A := by
              rw [le_div_iff₀ (Real.rpow_pos_of_pos hlS0 A)]
              calc lS ^ (12 * A + 1215) * (S ^ 3 / lS ^ B) * lS ^ A
                  = S ^ 3 * (lS ^ (12 * A + 1215) * lS ^ A / lS ^ B) := by ring
                _ ≤ S ^ 3 * 1 := mul_le_mul_of_nonneg_left
                      ((div_le_one (Real.rpow_pos_of_pos hlS0 B)).2 hlog_le) (by positivity)
                _ = S ^ 3 := mul_one _
      have ht2 : lS ^ (12 * A + 1215) * S ^ (3 - 3 * δ / 2) ≤ S ^ 3 / lS ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlS0 A)]
        have hps := hpow_save (13 * A + 1215) (3 * δ / 2) (by linarith only [hA]) (min_le_right _ _)
        calc lS ^ (12 * A + 1215) * S ^ (3 - 3 * δ / 2) * lS ^ A
            = lS ^ (13 * A + 1215) * S ^ (3 - 3 * δ / 2) := by
              rw [show (13 * A + 1215 : ℝ) = (12 * A + 1215) + A by ring,
                Real.rpow_add hlS0 (12 * A + 1215) A]; ring
          _ ≤ S ^ (3 * δ / 2) * S ^ (3 - 3 * δ / 2) :=
              mul_le_mul_of_nonneg_right hps (by positivity)
          _ = S ^ 3 := by
              rw [← Real.rpow_add hSpos, show 3 * δ / 2 + (3 - 3 * δ / 2) = ((3 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
      have ht3 : lS ^ (12 * A + 1215) * (S ^ 3 / (L₀ : ℝ)) ≤ 2 * (S ^ 3 / lS ^ A) := by
        have hdiv : S ^ 3 / (L₀ : ℝ) ≤ 2 * (S ^ 3 / lS ^ B) := by
          calc S ^ 3 / (L₀ : ℝ) ≤ S ^ 3 / (lS ^ B / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hL₀_ge
            _ = 2 * (S ^ 3 / lS ^ B) := by ring
        have hlog_le : lS ^ (12 * A + 1215) * lS ^ A ≤ lS ^ B := by
          rw [← Real.rpow_add hlS0]
          exact Real.rpow_le_rpow_of_exponent_le hlS1 (by dsimp only [B]; linarith only [hA])
        have h1 : lS ^ (12 * A + 1215) * (S ^ 3 / lS ^ B) ≤ S ^ 3 / lS ^ A := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hlS0 A)]
          calc lS ^ (12 * A + 1215) * (S ^ 3 / lS ^ B) * lS ^ A
              = S ^ 3 * (lS ^ (12 * A + 1215) * lS ^ A / lS ^ B) := by ring
            _ ≤ S ^ 3 * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (Real.rpow_pos_of_pos hlS0 B)).2 hlog_le) (by positivity)
            _ = S ^ 3 := mul_one _
        calc lS ^ (12 * A + 1215) * (S ^ 3 / (L₀ : ℝ))
            ≤ lS ^ (12 * A + 1215) * (2 * (S ^ 3 / lS ^ B)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 2 * (lS ^ (12 * A + 1215) * (S ^ 3 / lS ^ B)) := by ring
          _ ≤ 2 * (S ^ 3 / lS ^ A) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      calc lS ^ 2 * (C_lg * C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 10 *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)))
          ≤ lS ^ 2 * (C_lg * C_α * C_β * (216 * lS ^ (12 * A + 1203)) * (2 ^ 10 * lS ^ 10) *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) := by gcongr
        _ = (216 * 2 ^ 10 * C_lg * C_α * C_β) *
            ((lS ^ 2 * (lS ^ (12 * A + 1203) * lS ^ 10)) *
              ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) := by ring
        _ = (216 * 2 ^ 10 * C_lg * C_α * C_β) *
            (lS ^ (12 * A + 1215) * ((Q : ℝ) * S ^ (3 / (2 : ℝ))) +
             lS ^ (12 * A + 1215) * S ^ (3 - 3 * δ / 2) +
             lS ^ (12 * A + 1215) * (S ^ 3 / (L₀ : ℝ))) := by rw [hfac_eq]; ring
        _ ≤ (216 * 2 ^ 10 * C_lg * C_α * C_β) * (4 * (S ^ 3 / lS ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3]) (by positivity)
        _ ≤ (4 * 216 * 2 ^ 12 * C_lg * C_α * C_β) * (S ^ 3 / lS ^ A) := by
            have hnn : 0 ≤ C_lg * C_α * C_β * (S ^ 3 / lS ^ A) := by positivity
            have h1 : (216 * 2 ^ 10 : ℝ) * 4 ≤ 4 * 216 * 2 ^ 12 := by norm_num
            nlinarith only [h1, hnn]
    -- Bound Piece 3 * lS^2
    have hP3_final : lS ^ 2 *
        (C_sm * C_α * (C_sw + C_β) * (L₀ : ℝ) * (Real.log S + 1) ^ 7 *
          (S ^ 3 / (Real.log S) ^ E + S ^ (3 * (1 - δ)))) ≤
        (2 * 2 ^ 9 * C_sm * C_α * (C_sw + C_β)) * (S ^ 3 / lS ^ A) := by
      have hlog7 : (Real.log S + 1) ^ 7 ≤ 2 ^ 7 * lS ^ 7 := by
        calc (Real.log S + 1) ^ 7 ≤ (2 * lS) ^ 7 := pow_le_pow_left₀ (by positivity) hL_le 7
          _ = 2 ^ 7 * lS ^ 7 := by ring
      have hfac_eq : lS ^ 2 * (lS ^ B * lS ^ 7) = lS ^ (B + 9) := by
        have h9 : lS ^ 2 * lS ^ 7 = lS ^ (9 : ℝ) := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        calc lS ^ 2 * (lS ^ B * lS ^ 7) = lS ^ B * (lS ^ 2 * lS ^ 7) := by ring
          _ = lS ^ B * lS ^ (9 : ℝ) := by rw [h9]
          _ = lS ^ (B + 9) := (Real.rpow_add hlS0 B 9).symm
      have ht1 : lS ^ (B + 9) * (S ^ 3 / lS ^ E) ≤ S ^ 3 / lS ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlS0 A)]
        have hle : lS ^ (B + 9) * lS ^ A ≤ lS ^ E := by
          rw [← Real.rpow_add hlS0]
          exact Real.rpow_le_rpow_of_exponent_le hlS1 (by dsimp only [B, E]; linarith only [hA])
        calc lS ^ (B + 9) * (S ^ 3 / lS ^ E) * lS ^ A
            = S ^ 3 * (lS ^ (B + 9) * lS ^ A / lS ^ E) := by ring
          _ ≤ S ^ 3 * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (Real.rpow_pos_of_pos hlS0 E)).2 hle) (by positivity)
          _ = S ^ 3 := mul_one _
      have ht2 : lS ^ (B + 9) * S ^ (3 * (1 - δ)) ≤ S ^ 3 / lS ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlS0 A)]
        have hps := hpow_save (B + 9 + A) (3 * δ) (by dsimp only [B]; linarith only [hA])
          ((min_le_right _ _).trans (by linarith only [hδ]))
        calc lS ^ (B + 9) * S ^ (3 * (1 - δ)) * lS ^ A
            = lS ^ (B + 9 + A) * S ^ (3 * (1 - δ)) := by
              rw [Real.rpow_add hlS0 (B + 9) A]; ring
          _ ≤ S ^ (3 * δ) * S ^ (3 * (1 - δ)) :=
              mul_le_mul_of_nonneg_right hps (by positivity)
          _ = S ^ 3 := by
              rw [← Real.rpow_add hSpos, show 3 * δ + 3 * (1 - δ) = ((3 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
      calc lS ^ 2 * (C_sm * C_α * (C_sw + C_β) * (L₀ : ℝ) * (Real.log S + 1) ^ 7 *
            (S ^ 3 / lS ^ E + S ^ (3 * (1 - δ))))
          ≤ lS ^ 2 * (C_sm * C_α * (C_sw + C_β) * lS ^ B * (2 ^ 7 * lS ^ 7) *
            (S ^ 3 / lS ^ E + S ^ (3 * (1 - δ)))) := by gcongr
        _ = (2 ^ 7 * C_sm * C_α * (C_sw + C_β)) *
            ((lS ^ 2 * (lS ^ B * lS ^ 7)) * (S ^ 3 / lS ^ E + S ^ (3 * (1 - δ)))) := by ring
        _ = (2 ^ 7 * C_sm * C_α * (C_sw + C_β)) *
            (lS ^ (B + 9) * (S ^ 3 / lS ^ E) + lS ^ (B + 9) * S ^ (3 * (1 - δ))) := by
            rw [hfac_eq]; ring
        _ ≤ (2 ^ 7 * C_sm * C_α * (C_sw + C_β)) * (2 * (S ^ 3 / lS ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) (by positivity)
        _ ≤ (2 * 2 ^ 9 * C_sm * C_α * (C_sw + C_β)) * (S ^ 3 / lS ^ A) := by
            have hnn : 0 ≤ C_sm * C_α * (C_sw + C_β) * (S ^ 3 / lS ^ A) := by positivity
            have h1 : (2 ^ 7 : ℝ) * 2 ≤ 2 * 2 ^ 9 := by norm_num
            nlinarith only [h1, hnn]
    -- Assemble everything!
    have houter : (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (12 * kBallConst) ^ 2 * lS ^ 2 := by
      have h1 : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ (12 * kBallConst) * lS := by
        have hkb := kBallConst_pos; nlinarith only [hlogQ_le, hkb]
      have hnn : 0 ≤ 2 * kBallConst * (Real.log (Q : ℝ) + 1) := by
        have := kBallConst_pos
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        have := Real.log_nonneg this
        positivity
      calc (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2
          ≤ ((12 * kBallConst) * lS) ^ 2 := pow_le_pow_left₀ hnn h1 2
        _ = (12 * kBallConst) ^ 2 * lS ^ 2 := by ring
    have hsum_nn : 0 ≤
        ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
                (fun c => 1 < CMGold.nrm c),
              (1 / (kPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                  ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                    ‖kShiftedBilinSum L U S δ α β g h χ‖) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by positivity) (by split_ifs; exact le_rfl; exact Finset.sum_nonneg fun _ _ => norm_nonneg _))
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖kBilinCong L U α β d a - kBilinMain L U α β d‖
        ≤ (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 * _ := hred
      _ ≤ ((12 * kBallConst) ^ 2 * lS ^ 2) *
          (C_bd * C_α * C_β * (L_log ^ 8) ^ 9 *
            (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
              S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) +
          C_lg * C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 10 *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) +
          C_sm * C_α * (C_sw + C_β) * (L₀ : ℝ) * (Real.log S + 1) ^ 7 *
            (S ^ 3 / (Real.log S) ^ E + S ^ (3 * (1 - δ)))) :=
          mul_le_mul houter (hsplit_all.trans (add_le_add (add_le_add hP1 hP2) hP3))
            hsum_nn (by have := kBallConst_pos; positivity)
      _ = (12 * kBallConst) ^ 2 *
          (lS ^ 2 * (C_bd * C_α * C_β * (L_log ^ 8) ^ 9 *
            (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
              S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ)))) +
          lS ^ 2 * (C_lg * C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 10 *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) +
          lS ^ 2 * (C_sm * C_α * (C_sw + C_β) * (L₀ : ℝ) * (Real.log S + 1) ^ 7 *
            (S ^ 3 / (Real.log S) ^ E + S ^ (3 * (1 - δ))))) := by
          have hdist : ∀ (u v x y z : ℝ), (u * v) * (x + y + z) = u * (v * x + v * y + v * z) :=
            fun _ _ _ _ _ => by ring
          exact hdist _ _ _ _ _
      _ ≤ (12 * kBallConst) ^ 2 *
          ((4 * ((2 : ℝ) ^ 8) ^ 9 * C_bd * C_α * C_β) * (S ^ 3 / lS ^ A) +
           (4 * 216 * 2 ^ 12 * C_lg * C_α * C_β) * (S ^ 3 / lS ^ A) +
           (2 * 2 ^ 9 * C_sm * C_α * (C_sw + C_β)) * (S ^ 3 / lS ^ A)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hP1_final hP2_final) hP3_final)
            (sq_nonneg _)
      _ = Cbig * S ^ 3 / (Real.log S) ^ A := by dsimp only [Cbig, lS]; ring
      _ ≤ max Csmall Cbig * S ^ 3 / (Real.log S) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right Csmall Cbig) (by positivity))
            (by positivity)

end

end Shanks7
