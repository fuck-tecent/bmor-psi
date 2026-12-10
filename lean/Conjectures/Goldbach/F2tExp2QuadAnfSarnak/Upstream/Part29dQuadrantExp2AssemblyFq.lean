import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29dQuadrantExp2AssemblyFqSlice1
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29bTDualSubBoxAndCRTFq
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29c1GoodSetsAndPackingFq

namespace Char2Chowla.Part29d

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem thm_exp2_odd_large_m_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      oddFullSpaceFibreL1K h m ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := badDensityConstK K L
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L))
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstK_pos L
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by
    dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by omega)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
    dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : oddFullSpaceFibreL1K h m =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold oddFullSpaceFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold oddFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_le_one_29d _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 :=
      fun F₁ hF₁ => by
        have hg : ¬ isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddFibreSumK h m F₁.1| : ℝ) := by
          unfold oddFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤
            (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) := by
          refine le_trans ?_ P.hqmb16_1
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
        exact good_row_odd_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
          (by have := P.hm49; omega) (by have := P.hmH; omega) P.hj1_1 le_rfl
          (by have := P.hK1_le; omega)
          (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
          ((Nat.add_le_add_right (Nat.add_le_add_right (badShiftPolyK_natDegree_le_max h) _) _).trans
            (P.hR1.trans (Nat.div_le_div_right (by omega))))
          ((Nat.mul_le_mul_left (2 * L + 1) (Nat.le_add_left P.j₁ (2 * P.κ₀))).trans P.hpack1)
          P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1)) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨_, _, hδ1, hδ0⟩ := exp2_bad_densities_le hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hm_box48
      (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

theorem thm_exp2_fibreL1_char2_chowla_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      fullSpaceFibreL1K K h n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, hMe, Ce, hCe_pos, hCe⟩ := thm_exp2_even_large_m_Fq (K := K) hL h hh
  obtain ⟨Mo, hMo, Co, hCo_pos, hCo⟩ := thm_exp2_odd_large_m_Fq (K := K) hL h hh
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  by_cases hn_small : n < N₀
  · have hle1 : fullSpaceFibreL1K K h n ≤ 1 := by
      unfold fullSpaceFibreL1K; split_ifs
      · exact evenFullSpaceFibreL1K_le_one h (n / 2)
      · exact oddFullSpaceFibreL1K_le_one h (n / 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_small
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_fin]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (sq_nonneg _)) (sq_nonneg _)))
  · push Not at hn_small
    set m := n / 2
    have hm_ge_Me : Me ≤ m := by omega
    have hm_ge_Mo : Mo ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
    have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
      have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogm_nn hlog_le 2
      have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
        nlinarith
      calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2
          ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hstep : fullSpaceFibreL1K K h n ≤ (Ce + Co) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
      unfold fullSpaceFibreL1K; split_ifs
      · exact (hCe m hm_ge_Me).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · exact (hCo m hm_ge_Mo).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpaceFibreL1K K h n
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

theorem thm_exp2_corr_char2_chowla_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |fullSpaceCorrK K h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_fibreL1_char2_chowla_Fq (K := K) hL h hh
  exact ⟨C, hCpos, fun n hn =>
    (abs_fullSpaceCorrK_le_fullSpaceFibreL1K h (by omega)).trans (hC n hn)⟩

theorem cor_prime_fibre_char2_chowla_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK K m, |(oddFibreSumK h m P : ℝ)| / (qK K : ℝ) ^ (m + 1)) / (Iq K m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set Cδ : ℝ := badDensityConstK K L
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L))
  have hCδ_pos : 0 < Cδ := badDensityConstK_pos L
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (M₀ : ℝ) / Real.log 2
  set C : ℝ := Cδ + Real.sqrt (2 * CL2) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun m hm2 => ?_⟩
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hIq_lb : qK K ^ m ≤ 2 * (m * Iq K m) := Iq_lower_bound (by omega)
  have hIq_pos_nat : 0 < Iq K m := by
    by_contra h0; push Not at h0
    have h0' : Iq K m = 0 := by omega
    rw [h0', mul_zero, mul_zero] at hIq_lb
    have := pow_pos (qK_pos (K := K)) m; omega
  have hIq_pos : (0 : ℝ) < (Iq K m : ℝ) := by exact_mod_cast hIq_pos_nat
  by_cases hm_small : m < M₀
  · have hle1 : (∑ P ∈ monicIrredFinsetK K m, |(oddFibreSumK h m P : ℝ)| / (qK K : ℝ) ^ (m + 1)) /
        (Iq K m : ℝ) ≤ 1 := by
      rw [div_le_one hIq_pos]
      calc _ ≤ ∑ _P ∈ monicIrredFinsetK K m, (1 : ℝ) :=
            Finset.sum_le_sum (fun P _ => abs_oddFibreSumK_div_le_one h m P)
        _ = (Iq K m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hm_small
    have hlog_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have h1_le : 1 ≤ C_fin * Real.log (m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, one_mul]
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul hm_le hlog_ge hlog2_pos.le (by positivity)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg (2 * CL2)]
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (hlog2_pos.le.trans hlog_ge)) hm_pos.le))
  · push Not at hm_small
    obtain ⟨P⟩ := hP_ex m hm_small
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by omega)
    set S₁ : Finset (MonicDegK K m) := Finset.univ
    set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    set I_m := S₁.filter (fun F₁ => Irreducible F₁.1)
    set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
      dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
      dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
    have hIm_card_nat : I_m.card = Iq K m := by
      unfold Iq
      refine Finset.card_bij (fun F₁ _ => F₁.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro F₁ hF₁
        exact mem_monicIrredFinsetK.mpr ⟨F₁.2.1, F₁.2.2, (Finset.mem_filter.mp hF₁).2⟩
      · intro Q hQ
        obtain ⟨hQm, hQd, hQirr⟩ := mem_monicIrredFinsetK.mp hQ
        exact ⟨⟨Q, hQm, hQd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQirr⟩, rfl⟩
    have hIm_card : (I_m.card : ℝ) = (Iq K m : ℝ) := by exact_mod_cast hIm_card_nat
    have hIm_ne : I_m.Nonempty := Finset.card_pos.mp (hIm_card_nat ▸ hIq_pos_nat)
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
    have hlhs_eq : (∑ Q ∈ monicIrredFinsetK K m, |(oddFibreSumK h m Q : ℝ)| / (qK K : ℝ) ^ (m + 1)) /
        (Iq K m : ℝ) = (∑ F₁ ∈ I_m, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((I_m.card : ℝ) * (S₀.card : ℝ)) := by
      rw [← Finset.sum_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1)), hIm_card, hS₀card]
      congr 1
      symm
      refine Finset.sum_bij (fun F₁ _ => F₁.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro F₁ hF₁
        exact mem_monicIrredFinsetK.mpr ⟨F₁.2.1, F₁.2.2, (Finset.mem_filter.mp hF₁).2⟩
      · intro Q hQ
        obtain ⟨hQm, hQd, hQirr⟩ := mem_monicIrredFinsetK.mp hQ
        exact ⟨⟨Q, hQm, hQd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQirr⟩, rfl⟩
      · intro F₁ _
        unfold oddFibreSumK M; rw [Int.cast_sum]
    have hpf := prime_fibre_l1_le_of_l2 S₁ S₀ I_m E₀ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hIm_ne hS₀_ne M (fun F₁ _ F₀ _ => abs_prod_muK_le_one_29d _)
    obtain ⟨_, _, _, hδ0⟩ := exp2_bad_densities_le hL P
    rw [← hS₀card] at hδ0
    have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
        CL2 / (m : ℝ) ^ 4 :=
      gram_l2_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hm_box48
        (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
        P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2
    have hratio_S1 : (S₁.card : ℝ) / (I_m.card : ℝ) ≤ 2 * (m : ℝ) := by
      rw [hS₁card, hIm_card, div_le_iff₀ hIq_pos]
      have hR : (qK K : ℝ) ^ m ≤ 2 * ((m : ℝ) * (Iq K m : ℝ)) := by exact_mod_cast hIq_lb
      linarith
    have hsqrt_le : Real.sqrt (((S₁.card : ℝ) / (I_m.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
        Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) := by
      have hinner : ((S₁.card : ℝ) / (I_m.card : ℝ)) *
          ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
          (2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) ^ 2 := by
        have h1 := mul_le_mul hratio_S1 hB_L2
          (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
        refine h1.trans ?_
        rw [show (2 * (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) = (2 * CL2) * (1 / (m : ℝ) ^ 3) by
          field_simp [hm_pos.ne']]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_pow, div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        exact mul_le_mul (one_le_pow₀ (n := 2) hlog1)
          (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      calc _ ≤ Real.sqrt ((2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) := by ring
    rw [hlhs_eq]
    calc _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) + Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) :=
          hpf.trans (add_le_add hδ0 hsqrt_le)
      _ = (Cδ + Real.sqrt (2 * CL2)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ C * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (M₀ : ℝ) / Real.log 2 by positivity])
            (by positivity)) hm_pos.le

end GeneralChar2Field

section ConcreteFieldCorollaries

theorem cor_exp2_fibreL1_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      fullSpaceFibreL1K (GaloisField 2 r) h n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_fibreL1_char2_chowla_Fq (K := GaloisField 2 r) hL h hh

theorem cor_exp2_corr_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |fullSpaceCorrK (GaloisField 2 r) h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_corr_char2_chowla_Fq (K := GaloisField 2 r) hL h hh

theorem cor_exp2_prime_fibre_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK (GaloisField 2 r) m,
        |(oddFibreSumK h m P : ℝ)| / (qK (GaloisField 2 r) : ℝ) ^ (m + 1)) /
          (Iq (GaloisField 2 r) m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact cor_prime_fibre_char2_chowla_Fq (K := GaloisField 2 r) hL h hh

theorem cor_exp2_fibreL1_F2 {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      fullSpaceFibreL1K (ZMod 2) h n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_fibreL1_char2_chowla_Fq (K := ZMod 2) hL h hh

theorem cor_exp2_corr_F2 {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |fullSpaceCorrK (ZMod 2) h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_corr_char2_chowla_Fq (K := ZMod 2) hL h hh

theorem cor_exp2_prime_fibre_F2 {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK (ZMod 2) m,
        |(oddFibreSumK h m P : ℝ)| / (qK (ZMod 2) : ℝ) ^ (m + 1)) /
          (Iq (ZMod 2) m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) :=
  cor_prime_fibre_char2_chowla_Fq (K := ZMod 2) hL h hh

end ConcreteFieldCorollaries

end Char2Chowla.Part29d
