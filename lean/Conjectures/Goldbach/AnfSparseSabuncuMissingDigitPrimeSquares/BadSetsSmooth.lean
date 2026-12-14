import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.MertensModFour
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDecomp
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDivisors
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.PrimePairsAndFactor
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.DivisorWeights

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset Filter
open scoped BigOperators Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Shared Pruning Parameters for `N = g ^ k` -/

def D_param (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000))
def u_param (N : ℕ) : ℝ := 4 * Real.log (Real.log (N : ℝ))
def z0_param (N : ℕ) : ℝ := (D_param N : ℝ) ^ (1 / u_param N)
def L1_param (N : ℕ) : ℕ := Nat.ceil (4 * Real.log (Real.log (Real.log (N : ℝ))))
def z1_param (N : ℕ) : ℝ := (D_param N : ℝ) ^ (1 / (L1_param N : ℝ))
def M3_param (N : ℕ) : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.log (Real.log (Real.log (N : ℝ))))
def T1_param (N : ℕ) : ℝ := Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10)

/-! ## Generic Divisor-Cover Reduction for `r0Star` on Bad Subsets -/

lemma sum_r0Star_bad_le_of_div_cover {g b k : ℕ} (hN16 : 16 ≤ g ^ k)
    {B 𝒟 : Finset ℕ} (hB_sub : B ⊆ topBox g b k) {M_th : ℝ} (hM_pos : 0 < M_th)
    (hcover : ∀ n ∈ B, M_th ≤ ∑ d ∈ 𝒟, if d ∣ n then (1 : ℝ) else 0) :
    (∑ n ∈ B, (r0Star (g ^ k) n : ℝ)) ≤
      (16 / (M_th * (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2)) *
        ∑ d ∈ 𝒟, repLambda (Nat.sqrt (g ^ k)) (topBoxDiv g b k d) := by
  set N := g ^ k
  set P := Nat.sqrt N
  have h1 : M_th * (∑ n ∈ B, (r0Star N n : ℝ)) ≤
      ∑ d ∈ 𝒟, ∑ n ∈ topBoxDiv g b k d, (r0Star N n : ℝ) := by
    rw [Finset.mul_sum]
    calc (∑ n ∈ B, M_th * (r0Star N n : ℝ))
        ≤ ∑ n ∈ B, (∑ d ∈ 𝒟, if d ∣ n then (1 : ℝ) else 0) * (r0Star N n : ℝ) :=
          Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (hcover n hn) (Nat.cast_nonneg _))
      _ = ∑ n ∈ B, ∑ d ∈ 𝒟, if d ∣ n then (r0Star N n : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> ring)
      _ ≤ ∑ n ∈ topBox g b k, ∑ d ∈ 𝒟, if d ∣ n then (r0Star N n : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      _ = ∑ d ∈ 𝒟, ∑ n ∈ topBox g b k, if d ∣ n then (r0Star N n : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ 𝒟, ∑ n ∈ topBoxDiv g b k d, (r0Star N n : ℝ) := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          unfold topBoxDiv
          rw [Finset.sum_filter]
  have h2 : (∑ d ∈ 𝒟, ∑ n ∈ topBoxDiv g b k d, (r0Star N n : ℝ)) ≤
      (16 / (Real.log (N : ℝ)) ^ 2) * ∑ d ∈ 𝒟, repLambda P (topBoxDiv g b k d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun d _ => sum_r0Star_le_div_log_sq hN16 (topBoxDiv g b k d))
  have h3 := h1.trans h2
  rw [← le_div_iff₀' hM_pos] at h3
  calc (∑ n ∈ B, (r0Star N n : ℝ))
      ≤ ((16 / (Real.log (N : ℝ)) ^ 2) * ∑ d ∈ 𝒟, repLambda P (topBoxDiv g b k d)) / M_th := h3
    _ = (16 / (M_th * (Real.log (N : ℝ)) ^ 2)) * ∑ d ∈ 𝒟, repLambda P (topBoxDiv g b k d) := by ring

lemma card_topBox_ge_rpow {g b k : ℕ} (hg25 : 25 ≤ g) (hb : b < g) (hk1 : 1 ≤ k)
    (hg_ratio : (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000)) :
    (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g ^ k : ℕ) : ℝ) ^ ((99999 : ℝ) / 100000) ≤
      ((topBox g b k).card : ℝ) := by
  set N := g ^ k
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [card_topBox (by omega) hb hk1, Nat.cast_mul]
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  conv_rhs => rw [Nat.cast_pow, hcast]
  have htd : ((g : ℝ) - 1) / 2 ≤ ((topDigitSet g b).card : ℝ) := by
    have h1 : g - 2 ≤ (topDigitSet g b).card := card_topDigitSet_ge (by omega) hb
    have h1R : ((g - 2 : ℕ) : ℝ) ≤ ((topDigitSet g b).card : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at h1R
    have : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
    linarith
  have hgg1 : (N : ℝ) / ((g : ℝ) - 1) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 100000) := by
    have h1 : (N : ℝ) / ((g : ℝ) - 1) ^ k = ((g : ℝ) / ((g : ℝ) - 1)) ^ k := by
      dsimp only [N]; rw [Nat.cast_pow, div_pow]
    rw [h1]
    calc ((g : ℝ) / ((g : ℝ) - 1)) ^ k
        ≤ ((g : ℝ) ^ ((1 : ℝ) / 100000)) ^ k := pow_le_pow_left₀ (by positivity) hg_ratio k
      _ = (N : ℝ) ^ ((1 : ℝ) / 100000) := by
          dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le]; congr 1; ring
  have hgm1_k : (N : ℝ) ^ ((99999 : ℝ) / 100000) ≤ ((g : ℝ) - 1) ^ k := by
    have h1 : (N : ℝ) ≤ ((g : ℝ) - 1) ^ k * (N : ℝ) ^ ((1 : ℝ) / 100000) := by
      rwa [div_le_iff₀ (pow_pos hg1_pos k), mul_comm] at hgg1
    have h2 : (N : ℝ) = (N : ℝ) ^ ((99999 : ℝ) / 100000) * (N : ℝ) ^ ((1 : ℝ) / 100000) := by
      rw [← Real.rpow_add hNpos]; norm_num
    conv_lhs at h1 => rw [h2]
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hNpos _)
  have hpow_split : ((g : ℝ) - 1) ^ k = ((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hcoef_pos : (0 : ℝ) < ((g : ℝ) - 1) / (2 * (g : ℝ)) := by positivity
  have h2 : (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1) ^ k ≤
      ((topDigitSet g b).card : ℝ) * ((g : ℝ) - 1) ^ (k - 1) := by
    rw [hpow_split]
    have hcoef : (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1) ≤ ((g : ℝ) - 1) / 2 := by
      have : ((g : ℝ) - 1) / (g : ℝ) ≤ 1 := (div_le_one hg_pos).mpr (by linarith)
      calc (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1)
          = (((g : ℝ) - 1) / 2) * (((g : ℝ) - 1) / (g : ℝ)) := by ring
        _ ≤ (((g : ℝ) - 1) / 2) * 1 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = ((g : ℝ) - 1) / 2 := mul_one _
    calc (((g : ℝ) - 1) / (2 * (g : ℝ))) * (((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1))
        = ((((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1)) * ((g : ℝ) - 1) ^ (k - 1) := by ring
      _ ≤ (((g : ℝ) - 1) / 2) * ((g : ℝ) - 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg hg1_pos.le _)
      _ ≤ ((topDigitSet g b).card : ℝ) * ((g : ℝ) - 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right htd (pow_nonneg hg1_pos.le _)
  exact (mul_le_mul_of_nonneg_left hgm1_k hcoef_pos.le).trans h2

/-! ## Bad Set 1 (`B_sq_hi`): Large Square Prime Factors `p > √D` -/

lemma sum_r0Star_B_sq_hi_le {g b : ℕ} (hg25 : 25 ≤ g) (hb : b < g)
    (hg_ratio : (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000)) :
    ∃ k_hi : ℕ, 20 ≤ k_hi ∧ ∀ k : ℕ, k_hi ≤ k →
      let N := g ^ k
      let D := D_param N
      let B_sq_hi := (topBox g b k).filter (fun n =>
        0 < r0Star N n ∧ ∃ p : ℕ, p.Prime ∧ Real.sqrt (D : ℝ) < (p : ℝ) ∧ p ^ 2 ∣ n)
      (∑ n ∈ B_sq_hi, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow ((1 : ℝ) / 100000) (by norm_num)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have hcoef_pos : (0 : ℝ) < ((g : ℝ) - 1) / (2 * (g : ℝ)) := by
    have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
    have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
    positivity
  -- Bound: ∑ r0Star ≤ 4 C_d (2N)^(1/100000) * ∑_{r > √D} (2N / r^2) ≤ 32 C_d N^(1 + 1/100000 - 1/16000)
  have hlog_o : (fun x : ℝ => (Real.log x) ^ 2) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 100000)) := by
    have h1 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200000)
    have h2 := h1.mul h1
    refine h2.congr' (Eventually.of_forall (fun x => by ring)) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]; norm_num
  have ht_pow : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40000)).comp htend_gk
  let K_hi : ℝ := 20 * 64 * C_d / (((g : ℝ) - 1) / (2 * (g : ℝ)))
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      20 ≤ k ∧
      (4 : ℝ) ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) ∧
      (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2 ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100000) ∧
      K_hi ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000) := by
    have ht_D : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
    filter_upwards [Filter.eventually_ge_atTop 20, ht_D.eventually_ge_atTop 4,
      htend_gk.eventually (hlog_o.bound (by norm_num : (0 : ℝ) < 1)),
      ht_pow.eventually_ge_atTop K_hi] with k hk20 hD4 hlogb hK
    refine ⟨hk20, hD4, ?_, hK⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), one_mul] at hlogb
    exact hlogb
  obtain ⟨k_hi, hk_hi⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_hi, (hk_hi k_hi le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk20, hD4, hlog_le, hK_le⟩ := hk_hi k hk
  set N := g ^ k
  set D := D_param N
  set B_sq_hi := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ ∃ p : ℕ, p.Prime ∧ Real.sqrt (D : ℝ) < (p : ℝ) ∧ p ^ 2 ∣ n)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_pow k g (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by
    have : 25 ≤ g ^ k := by
      calc 25 ≤ g := hg25
        _ = g ^ 1 := (pow_one g).symm
        _ ≤ g ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (show 1 < N by omega))
  have hD_ge_half : (N : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 8000))
    dsimp only [D, D_param]
    linarith
  have hD_ge2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  -- Every n ∈ B_sq_hi has n ≤ 2*N and r0Star N n ≤ 4 * C_d * (2*N)^(1/100000) ≤ 8 * C_d * N^(1/100000)
  have hr0_ub : ∀ n ∈ B_sq_hi, (r0Star N n : ℝ) ≤ 8 * C_d * (N : ℝ) ^ ((1 : ℝ) / 100000) := by
    intro n hn
    obtain ⟨hn_tb, hr0_pos, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn_tb
    have hn1 : 1 ≤ n := (Nat.one_le_pow (k - 1) g (by omega)).trans hn_lo
    have h1 := r0Star_le_four_divisors (N := N) hn1
    have h2 := hCd n hn1
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_hi.le
    have h3 : (n : ℝ) ^ ((1 : ℝ) / 100000) ≤ (N : ℝ) ^ ((1 : ℝ) / 100000) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
    have h4 : 4 * (n.divisors.card : ℝ) ≤ 4 * C_d * (N : ℝ) ^ ((1 : ℝ) / 100000) := by
      have := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCd_pos.le)) (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have hnn : 0 ≤ C_d * (N : ℝ) ^ ((1 : ℝ) / 100000) := by positivity
    linarith
  -- Count |B_sq_hi| ≤ ∑_{r = Nat.sqrt D + 1}^{Nat.sqrt N} (N / r^2) ≤ 2 * N / √D
  set R_lo : ℕ := Nat.sqrt D + 1
  set R_hi : ℕ := Nat.sqrt N
  have hRlo_ge2 : 2 ≤ R_lo := by
    have : 1 ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by omega)
    omega
  have hcard_B : (B_sq_hi.card : ℝ) ≤ 4 * (N : ℝ) / Real.sqrt (D : ℝ) := by
    have hsub : B_sq_hi ⊆ (Finset.Icc R_lo R_hi).biUnion (fun r =>
        (Finset.Icc 1 (N / r ^ 2)).image (fun m => r ^ 2 * m)) := by
      intro n hn
      obtain ⟨hn_tb, _, p, hp, hp_gt, hp2_dvd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_lo, hn_hi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn_tb
      have hn1 : 1 ≤ n := (Nat.one_le_pow (k - 1) g (by omega)).trans hn_lo
      obtain ⟨m, hm_eq⟩ := hp2_dvd
      have hp_ge_Rlo : R_lo ≤ p := by
        have hsqrt_le : (Nat.sqrt D : ℝ) ≤ Real.sqrt (D : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact_mod_cast (show (Nat.sqrt D) ^ 2 ≤ D by rw [sq]; exact Nat.sqrt_le D)
        have hlt : (Nat.sqrt D : ℝ) < (p : ℝ) := hsqrt_le.trans_lt hp_gt
        have hnat : Nat.sqrt D < p := by exact_mod_cast hlt
        omega
      have hp_le_Rhi : p ≤ R_hi := by
        have hp2_le : p ^ 2 ≤ N := (Nat.le_of_dvd hn1 ⟨m, hm_eq⟩).trans hn_hi.le
        exact Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · rw [mul_zero] at hm_eq; omega
        · exact hpos
      have hm_le : m ≤ N / p ^ 2 := by
        rw [Nat.le_div_iff_mul_le (pow_pos hp.pos 2)]
        rw [mul_comm, ← hm_eq]; exact hn_hi.le
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_ge_Rlo, hp_le_Rhi⟩,
        Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_eq.symm⟩⟩
    have hcard_nat : B_sq_hi.card ≤ ∑ r ∈ Finset.Icc R_lo R_hi, N / r ^ 2 := by
      calc B_sq_hi.card
          ≤ ((Finset.Icc R_lo R_hi).biUnion (fun r =>
              (Finset.Icc 1 (N / r ^ 2)).image (fun m => r ^ 2 * m))).card := Finset.card_le_card hsub
        _ ≤ ∑ r ∈ Finset.Icc R_lo R_hi, ((Finset.Icc 1 (N / r ^ 2)).image (fun m => r ^ 2 * m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Finset.Icc R_lo R_hi, (Finset.Icc 1 (N / r ^ 2)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = ∑ r ∈ Finset.Icc R_lo R_hi, N / r ^ 2 := by
            refine Finset.sum_congr rfl (fun r _ => by simp [Nat.card_Icc])
    have hsum_R : (∑ r ∈ Finset.Icc R_lo R_hi, ((N / r ^ 2 : ℕ) : ℝ)) ≤
        (N : ℝ) * (1 / ((R_lo : ℝ) - 1)) := by
      have hterm : ∀ r ∈ Finset.Icc R_lo R_hi,
          ((N / r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) * (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
        intro r hr
        have hr2 : 2 ≤ r := hRlo_ge2.trans (Finset.mem_Icc.mp hr).1
        have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hdiv : ((N / r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((r : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N (r ^ 2)
        have hdiff : 1 / ((r : ℝ) ^ 2) ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
          have heq : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
            field_simp [(show (r : ℝ) ≠ 0 by linarith), (show (r : ℝ) - 1 ≠ 0 by linarith)]; ring
          rw [heq]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        calc ((N / r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((r : ℝ) ^ 2) := hdiv
          _ = (N : ℝ) * (1 / ((r : ℝ) ^ 2)) := by ring
          _ ≤ (N : ℝ) * (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := mul_le_mul_of_nonneg_left hdiff hNpos.le
      have htel : ∀ A B : ℕ, 2 ≤ A →
          (∑ r ∈ Finset.Icc A B, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ))) ≤ 1 / ((A : ℝ) - 1) := by
        intro A B hA
        by_cases hAB : B < A
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
          have hAm : (0 : ℝ) < (A : ℝ) - 1 := by linarith
          positivity
        · have hle : A ≤ B := not_lt.mp hAB
          have hclosed : ∀ K : ℕ, A ≤ K →
              (∑ r ∈ Finset.Icc A K, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ))) =
                1 / ((A : ℝ) - 1) - 1 / (K : ℝ) := by
            intro K hK
            induction K, hK using Nat.le_induction with
            | base => simp
            | succ j hj ih =>
              have hsp : Finset.Icc A (j + 1) = insert (j + 1) (Finset.Icc A j) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnt : j + 1 ∉ Finset.Icc A j := by simp only [Finset.mem_Icc]; omega
              rw [hsp, Finset.sum_insert hnt, ih]
              push_cast; ring
          rw [hclosed B hle]
          have : 0 ≤ 1 / (B : ℝ) := by positivity
          linarith
      calc (∑ r ∈ Finset.Icc R_lo R_hi, ((N / r ^ 2 : ℕ) : ℝ))
          ≤ ∑ r ∈ Finset.Icc R_lo R_hi, (N : ℝ) * (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (N : ℝ) * ∑ r ∈ Finset.Icc R_lo R_hi, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ) * (1 / ((R_lo : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (htel R_lo R_hi hRlo_ge2) hNpos.le
    have hRlo_ge_sqrt : Real.sqrt (D : ℝ) / 2 ≤ (R_lo : ℝ) - 1 := by
      have h1 : Real.sqrt (D : ℝ) < (Nat.sqrt D + 1 : ℝ) := by
        have hlt : D < (Nat.sqrt D + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt D; rw [sq]; exact this
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast hlt
      have hsq1 : (1 : ℝ) ≤ (Nat.sqrt D : ℝ) := by
        exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt D)
      have hRlo_eq : (R_lo : ℝ) - 1 = (Nat.sqrt D : ℝ) := by dsimp only [R_lo]; push_cast; ring
      rw [hRlo_eq]
      linarith
    have hinv_le : 1 / ((R_lo : ℝ) - 1) ≤ 2 / Real.sqrt (D : ℝ) := by
      have hpos1 : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < D by omega))
      rw [div_le_div_iff₀ (by linarith) hpos1]
      linarith
    have hcast_card : (B_sq_hi.card : ℝ) ≤ ∑ r ∈ Finset.Icc R_lo R_hi, ((N / r ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hcard_nat
    calc (B_sq_hi.card : ℝ) ≤ (N : ℝ) * (1 / ((R_lo : ℝ) - 1)) := hcast_card.trans hsum_R
      _ ≤ (N : ℝ) * (2 / Real.sqrt (D : ℝ)) := mul_le_mul_of_nonneg_left hinv_le hNpos.le
      _ ≤ 4 * (N : ℝ) / Real.sqrt (D : ℝ) := by
          have : 0 ≤ (N : ℝ) / Real.sqrt (D : ℝ) := by positivity
          linarith [show (N : ℝ) * (2 / Real.sqrt (D : ℝ)) = 2 * ((N : ℝ) / Real.sqrt (D : ℝ)) by ring,
            show 4 * (N : ℝ) / Real.sqrt (D : ℝ) = 4 * ((N : ℝ) / Real.sqrt (D : ℝ)) by ring]
  -- Bound √D ≥ N^(1/16000) / 2
  have hsqrtD_ge : (N : ℝ) ^ ((1 : ℝ) / 16000) / 2 ≤ Real.sqrt (D : ℝ) := by
    have h1 : Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 8000) / 2) ≤ Real.sqrt (D : ℝ) :=
      Real.sqrt_le_sqrt hD_ge_half
    have h2 : Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 8000) / 2) = (N : ℝ) ^ ((1 : ℝ) / 16000) / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 16000) / 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 16000) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
    linarith
  have hsum_B : (∑ n ∈ B_sq_hi, (r0Star N n : ℝ)) ≤
      64 * C_d * (N : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 100000 - (1 : ℝ) / 16000) := by
    have hcard_rpow : (B_sq_hi.card : ℝ) ≤ 8 * (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 16000) := by
      have hdiv : 4 * (N : ℝ) / Real.sqrt (D : ℝ) ≤ 4 * (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 16000) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtD_ge
      have heq : 4 * (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 16000) / 2) = 8 * (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 16000) := by
        rw [Real.rpow_sub hNpos, Real.rpow_one]; ring
      linarith
    calc (∑ n ∈ B_sq_hi, (r0Star N n : ℝ))
        ≤ ∑ _n ∈ B_sq_hi, (8 * C_d * (N : ℝ) ^ ((1 : ℝ) / 100000)) := Finset.sum_le_sum hr0_ub
      _ = (B_sq_hi.card : ℝ) * (8 * C_d * (N : ℝ) ^ ((1 : ℝ) / 100000)) := by simp
      _ ≤ (8 * (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 16000)) * (8 * C_d * (N : ℝ) ^ ((1 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_right hcard_rpow (by positivity)
      _ = 64 * C_d * ((N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 16000) * (N : ℝ) ^ ((1 : ℝ) / 100000)) := by ring
      _ = 64 * C_d * (N : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 100000 - (1 : ℝ) / 16000) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
  have hcard_tb := card_topBox_ge_rpow (k := k) hg25 hb (by omega) hg_ratio
  have hK_mul : 20 * 64 * C_d ≤ (((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 40000) := by
    dsimp only [K_hi] at hK_le
    have := (div_le_iff₀ hcoef_pos).mp hK_le
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
  calc (∑ n ∈ B_sq_hi, (r0Star N n : ℝ)) * (Real.log (N : ℝ)) ^ 2
      ≤ (64 * C_d * (N : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 100000 - (1 : ℝ) / 16000)) * (N : ℝ) ^ ((1 : ℝ) / 100000) :=
        mul_le_mul hsum_B hlog_le (sq_nonneg _) (by positivity)
    _ = (1 / 20 : ℝ) * ((20 * 64 * C_d) * (N : ℝ) ^ ((1 : ℝ) + (2 : ℝ) / 100000 - (1 : ℝ) / 16000)) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        have hexp : (1 : ℝ) + (1 : ℝ) / 100000 - (1 : ℝ) / 16000 + (1 : ℝ) / 100000 =
            (1 : ℝ) + (2 : ℝ) / 100000 - (1 : ℝ) / 16000 := by ring
        rw [hexp]; ring
    _ ≤ (1 / 20 : ℝ) * (((((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 40000)) *
          (N : ℝ) ^ ((1 : ℝ) + (2 : ℝ) / 100000 - (1 : ℝ) / 16000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_mul (by positivity)) (by norm_num)
    _ = (1 / 20 : ℝ) * ((((g : ℝ) - 1) / (2 * (g : ℝ))) *
          (N : ℝ) ^ ((1 : ℝ) / 40000 + ((1 : ℝ) + (2 : ℝ) / 100000 - (1 : ℝ) / 16000))) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
    _ ≤ (1 / 20 : ℝ) * ((((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((99999 : ℝ) / 100000)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)) hcoef_pos.le)
          (by norm_num)
    _ ≤ (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) := mul_le_mul_of_nonneg_left hcard_tb (by norm_num)

/-! ## Bad Set 2 (`B_sq_lo`): Medium Square Prime Factors `z₀ < p ≤ √D` -/

set_option maxHeartbeats 800000 in
lemma sum_r0Star_B_sq_lo_le (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_lo : ℕ, 20 ≤ k_lo ∧ ∀ k : ℕ, k_lo ≤ k →
        let N := g ^ k
        let D := D_param N
        let z₀ := z0_param N
        let B_sq_lo := (topBox g b k).filter (fun n =>
          0 < r0Star N n ∧ ∃ p : ℕ, p.Prime ∧ z₀ < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (D : ℝ) ∧ p ^ 2 ∣ n)
        (∑ n ∈ B_sq_lo, (r0Star N n : ℝ)) ≤
          (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C_div, hCdiv_pos, hmaster⟩ := master_divisor_sum_bound hGRH hg₁25 hg₁_prop
  obtain ⟨C4, hC4_pos, hC4⟩ := card_divisors_le_rpow ((1 : ℝ) / 4) (by norm_num)
  intro g b hg hb
  obtain ⟨k₂, hk₂20, hk₂⟩ := hmaster g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  -- Show z0_param (g^k) → ∞ as k → ∞!
  have htend_logN : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_gk
  have htend_z0 : Tendsto (fun k : ℕ => z0_param (g ^ k)) atTop atTop := by
    -- log(z0) = log(D) / (4 log log N) ≥ (log N / 10000) / (4 log log N) → ∞
    have hlog_div : Tendsto (fun x : ℝ => x / (40000 * Real.log x)) atTop atTop := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 40000)
      refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [ho, Filter.eventually_gt_atTop (2 : ℝ)] with x hlo hx2
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity)] at hlo
      rw [le_div_iff₀ (by positivity)]
      have hmul : x ^ ((1 : ℝ) / 2) * (40000 * Real.log x) ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [← Real.rpow_add (by linarith)] at hmul
      norm_num at hmul
      exact hmul
    have hcomp : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ) / (40000 * Real.log (Real.log ((g ^ k : ℕ) : ℝ)))) atTop atTop :=
      hlog_div.comp htend_logN
    have hexp : Tendsto (fun k : ℕ => Real.exp (Real.log ((g ^ k : ℕ) : ℝ) / (40000 * Real.log (Real.log ((g ^ k : ℕ) : ℝ))))) atTop atTop :=
      Real.tendsto_exp_atTop.comp hcomp
    refine tendsto_atTop_mono' atTop ?_ hexp
    have ht_D : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
    filter_upwards [ht_D.eventually_ge_atTop 10, htend_logN.eventually_ge_atTop 100000] with k hD10 hlog10
    set N := g ^ k
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hD_ge : (N : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D_param N : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 8000)); dsimp only [D_param]; linarith
    have hD_pos : (0 : ℝ) < (D_param N : ℝ) := by linarith
    have hlogD_ge : Real.log (N : ℝ) / 10000 ≤ Real.log (D_param N : ℝ) := by
      have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 8000) / 2) ≤ Real.log (D_param N : ℝ) :=
        Real.log_le_log (by positivity) hD_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
    have hu_pos : 0 < u_param N := by dsimp only [u_param]; linarith
    dsimp only [z0_param]
    rw [Real.rpow_def_of_pos hD_pos]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [u_param]
    have hdiv : Real.log (N : ℝ) / (40000 * Real.log (Real.log (N : ℝ))) =
        (Real.log (N : ℝ) / 10000) * (1 / (4 * Real.log (Real.log (N : ℝ)))) := by ring
    rw [hdiv]
    exact mul_le_mul_of_nonneg_right hlogD_ge (by positivity)
  let K_sq : ℝ := (16 * C_div * (8 + (g : ℝ) ^ ((1 : ℝ) / 50) * (8 + 8 * C4))) * 60
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      k₂ ≤ k ∧
      256 ≤ g ^ k ∧
      4 ≤ z0_param (g ^ k) ∧
      K_sq ≤ Real.sqrt (z0_param (g ^ k)) ∧
      16 * C_div * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 / 60 := by
    have ht_sqrt : Tendsto (fun k : ℕ => Real.sqrt (z0_param (g ^ k))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp htend_z0
    have ht_N : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp htend_gk
    filter_upwards [Filter.eventually_ge_atTop k₂, htend_gk.eventually_ge_atTop 256,
      htend_z0.eventually_ge_atTop 4, ht_sqrt.eventually_ge_atTop (max 1 K_sq),
      ht_N.eventually_ge_atTop (max 1 (60 * 16 * C_div))] with k hk2 h256 hz4 hsq hNbig
    refine ⟨hk2, by exact_mod_cast h256, hz4, (le_max_right 1 K_sq).trans hsq, ?_⟩
    have hNpos : (0 : ℝ) < ((g ^ k : ℕ) : ℝ) := by linarith
    have hinv : ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) = (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000))⁻¹ := by
      rw [show -(1 : ℝ) / 10000 = -((1 : ℝ) / 10000) by ring, Real.rpow_neg hNpos.le]
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 := (le_max_right 1 (60 * 16 * C_div)).trans hNbig
    linarith
  obtain ⟨k_lo, hk_lo⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_lo, hk₂20.trans (hk_lo k_lo le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk2, hN256, hz4, hsq_ge, hNerr⟩ := hk_lo k hk
  set N := g ^ k
  set P := Nat.sqrt N
  set D := D_param N
  set Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  set z₀ := z0_param N
  set B_sq_lo := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ ∃ p : ℕ, p.Prime ∧ z₀ < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (D : ℝ) ∧ p ^ 2 ∣ n)
  set P_med := (Finset.Icc 1 (Nat.sqrt D)).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1 ∧ z₀ < (p : ℝ))
  set 𝒟 := P_med.image (fun p => p ^ 2)
  have h𝒟_prop : ∀ d ∈ 𝒟, 1 ≤ d ∧ d ≤ D ∧ Odd d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hpI, hpr, hp4, _⟩ := Finset.mem_filter.mp hp
    refine ⟨pow_pos hpr.pos 2, ?_, ?_⟩
    · exact (Nat.pow_le_pow_left (Finset.mem_Icc.mp hpI).2 2).trans (by rw [sq]; exact Nat.sqrt_le D)
    · rw [Nat.odd_iff]; have : p % 2 = 1 := by omega
      rw [sq, Nat.mul_mod, this]
  have hcover : ∀ n ∈ B_sq_lo, (1 : ℝ) ≤ ∑ d ∈ 𝒟, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨_, hr0_pos, p, hpr, hp_gt, hp_le, hp2_dvd⟩ := Finset.mem_filter.mp hn
    have hprops := r0Star_pos_props hN256 hr0_pos
    have hp_mem_pf : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p (by norm_num)).trans hp2_dvd, by omega⟩
    have hp4 : p % 4 = 1 := by
      rcases hprops.2.2.2 p hp_mem_pf with rfl | h1
      · norm_num at hp_gt; linarith
      · exact h1
    have hp_le_sqrtD : p ≤ Nat.sqrt D := by
      rw [Nat.le_sqrt, ← sq]
      have hsq : (p : ℝ) ^ 2 ≤ (D : ℝ) := by
        calc (p : ℝ) ^ 2 ≤ (Real.sqrt (D : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
          _ = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
      exact_mod_cast hsq
    have hp_med : p ∈ P_med :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hp_le_sqrtD⟩, hpr, hp4, hp_gt⟩
    have hd_mem : p ^ 2 ∈ 𝒟 := Finset.mem_image.mpr ⟨p, hp_med, rfl⟩
    have hsingle := Finset.single_le_sum (f := fun d => if d ∣ n then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hd_mem
    simpa [hp2_dvd] using hsingle
  -- Bound main sum ∑_{d ∈ 𝒟} 2^ω(d) / φ(d) ≤ 8 / z₀ ≤ 8 / √z₀
  have hmain_sum : (∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤ 8 / Real.sqrt z₀ := by
    have hinj : Set.InjOn (fun p : ℕ => p ^ 2) (P_med : Set ℕ) := by
      intro a _ b _ hab
      exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hab
    rw [Finset.sum_image hinj]
    have hterm : ∀ p ∈ P_med,
        (2 : ℝ) ^ (p ^ 2).primeFactors.card / (Nat.totient (p ^ 2) : ℝ) ≤
          4 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      intro p hp
      obtain ⟨_, hpr, _, hp_gt⟩ := Finset.mem_filter.mp hp
      have hp_ge4 : (4 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz4 hp_gt
      have hpf : (p ^ 2).primeFactors = {p} := by rw [Nat.primeFactors_pow p (by norm_num), hpr.primeFactors]
      have htot : (Nat.totient (p ^ 2) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hpr (by norm_num), Nat.cast_mul, pow_one, Nat.cast_sub hpr.pos, Nat.cast_one]
      rw [hpf, Finset.card_singleton, pow_one, htot]
      have heq : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
      have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [heq]; have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
      linarith [show 2 / ((p : ℝ) * ((p : ℝ) - 1)) = 2 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) by ring]
    set A0 : ℕ := Nat.floor z₀ + 1
    have hA0_ge4 : 4 ≤ A0 := by
      have : 4 ≤ Nat.floor z₀ := (Nat.le_floor_iff (by linarith)).mpr hz4
      omega
    have hP_sub : P_med ⊆ Finset.Icc A0 (Nat.sqrt D) := by
      intro p hp
      obtain ⟨hpI, _, _, hp_gt⟩ := Finset.mem_filter.mp hp
      have hlt : Nat.floor z₀ < p := Nat.floor_lt (by linarith) |>.mpr hp_gt
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hpI).2⟩
    have htel_le : (∑ p ∈ Finset.Icc A0 (Nat.sqrt D), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) ≤
        1 / ((A0 : ℝ) - 1) := by
      by_cases hAB : Nat.sqrt D < A0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have hA4 : (4 : ℝ) ≤ (A0 : ℝ) := by exact_mod_cast hA0_ge4
        have hAm : (0 : ℝ) < (A0 : ℝ) - 1 := by linarith
        positivity
      · have hclosed : ∀ K : ℕ, A0 ≤ K →
            (∑ r ∈ Finset.Icc A0 K, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ))) = 1 / ((A0 : ℝ) - 1) - 1 / (K : ℝ) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ j hj ih =>
            have hsp : Finset.Icc A0 (j + 1) = insert (j + 1) (Finset.Icc A0 j) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnt : j + 1 ∉ Finset.Icc A0 j := by simp only [Finset.mem_Icc]; omega
            rw [hsp, Finset.sum_insert hnt, ih]; push_cast; ring
        rw [hclosed (Nat.sqrt D) (not_lt.mp hAB)]
        have : 0 ≤ 1 / ((Nat.sqrt D : ℕ) : ℝ) := by positivity
        linarith
    have hA0_ge_half : z₀ / 2 ≤ (A0 : ℝ) - 1 := by
      have h1 : z₀ - 1 < (Nat.floor z₀ : ℝ) := by linarith [Nat.lt_floor_add_one z₀]
      have h2 : (A0 : ℝ) - 1 = (Nat.floor z₀ : ℝ) := by dsimp only [A0]; push_cast; ring
      rw [h2]; linarith
    have hsqrt_le_z0 : Real.sqrt z₀ ≤ z₀ := by
      have h1 : 1 ≤ Real.sqrt z₀ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z₀)]
    calc (∑ p ∈ P_med, (2 : ℝ) ^ (p ^ 2).primeFactors.card / (Nat.totient (p ^ 2) : ℝ))
        ≤ ∑ p ∈ P_med, 4 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Finset.Icc A0 (Nat.sqrt D), 4 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun r hr _ => ?_)
          have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hA0_ge4.trans (Finset.mem_Icc.mp hr).1)
          have : 1 / (r : ℝ) ≤ 1 / ((r : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
      _ = 4 * ∑ p ∈ Finset.Icc A0 (Nat.sqrt D), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (1 / ((A0 : ℝ) - 1)) := mul_le_mul_of_nonneg_left htel_le (by norm_num)
      _ ≤ 4 * (2 / z₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      _ = 8 / z₀ := by ring
      _ ≤ 8 / Real.sqrt z₀ := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsqrt_le_z0
  -- Bound W := (8 + 8 * C4) / √z₀ uniformly over q' ∈ Icc 2 (Q₀ * D)
  let W_sq : ℝ := (8 + 8 * C4) / Real.sqrt z₀
  have hW_bound : ∀ q' ∈ Finset.Icc 2 (Q₀ * D),
      (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
        ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      W_sq * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro q' hq'
    have hq'1 : 1 ≤ q' := by have := (Finset.mem_Icc.mp hq').1; omega
    have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hq'ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
    -- Split 𝒟 into gcd q' d = 1 and gcd q' d > 1
    have hsplit : (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) =
        (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d = 1), ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) +
        (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d ≠ 1), ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) :=
      (Finset.sum_filter_add_sum_filter_not 𝒟 (fun d => Nat.gcd q' d = 1) _).symm
    rw [hsplit]
    have hpart1 : (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d = 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
        (8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
      have heq : (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d = 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) =
          (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d = 1), (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            (q' : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2, Nat.div_one])
      rw [heq]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun d => (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ))
        (Finset.filter_subset (fun d => Nat.gcd q' d = 1) 𝒟) (fun _ _ _ => by positivity)
      have hrpow : (q' : ℝ) ^ (-(3 : ℝ) / 4) ≤ (q' : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq'ge1 (by norm_num)
      exact mul_le_mul (hsub.trans hmain_sum) hrpow (by positivity) (by positivity)
    have hpart2 : (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d ≠ 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
        (8 * C4 / Real.sqrt z₀) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
      -- Every d = p^2 with gcd(q', p^2) ≠ 1 has p ∣ q', so d ∈ (q'.primeFactors).image (fun p => p^2)
      -- and term ≤ (2 / (p(p-1))) * (q'/p^2)^(-3/4) = (2 * p^(3/2) / (p(p-1))) * q'^(-3/4) ≤ (8 / √z₀) * q'^(-3/4)
      have hterm2 : ∀ d ∈ 𝒟.filter (fun d => Nat.gcd q' d ≠ 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
          (8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(3 : ℝ) / 4) := by
        intro d hd
        obtain ⟨hd𝒟, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd𝒟
        obtain ⟨_, hpr, _, hp_gt⟩ := Finset.mem_filter.mp hp
        have hp_ge4 : (4 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz4 hp_gt
        have hpf : (p ^ 2).primeFactors = {p} := by rw [Nat.primeFactors_pow p (by norm_num), hpr.primeFactors]
        have htot : (Nat.totient (p ^ 2) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
          rw [Nat.totient_prime_pow hpr (by norm_num), Nat.cast_mul, pow_one, Nat.cast_sub hpr.pos, Nat.cast_one]
        have hg_dvd : Nat.gcd q' (p ^ 2) ∣ q' := Nat.gcd_dvd_left _ _
        have hg_le : (Nat.gcd q' (p ^ 2) : ℝ) ≤ (p : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_of_dvd (pow_pos hpr.pos 2) (Nat.gcd_dvd_right _ _)
        have hdiv_eq : ((q' / Nat.gcd q' (p ^ 2) : ℕ) : ℝ) = (q' : ℝ) / (Nat.gcd q' (p ^ 2) : ℝ) := by
          have hg_pos : (0 : ℝ) < (Nat.gcd q' (p ^ 2) : ℝ) := by
            exact_mod_cast Nat.gcd_pos_of_pos_left _ hq'1
          rw [eq_div_iff hg_pos.ne']
          exact_mod_cast Nat.div_mul_cancel hg_dvd
        have hpow_g : ((q' / Nat.gcd q' (p ^ 2) : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
            (q' : ℝ) ^ (-(3 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [hdiv_eq, Real.div_rpow hq'pos.le (Nat.cast_nonneg _), div_eq_mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg _), show -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (Nat.gcd q' (p ^ 2) : ℝ) ^ ((3 : ℝ) / 4)
              ≤ ((p : ℝ) ^ 2) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (Nat.cast_nonneg _) hg_le (by norm_num)
            _ = (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
        have hp_ratio : 2 / ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ 8 / Real.sqrt z₀ := by
          have hsqrtp : Real.sqrt z₀ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp_gt.le
          have h1 : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
            rw [Real.sqrt_eq_rpow, show (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2) =
              (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
              ← Real.rpow_add (by linarith)]; norm_num
          rw [h1]
          have h2 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
          have h3 : 2 / ((p : ℝ) * ((p : ℝ) - 1)) * ((p : ℝ) * Real.sqrt (p : ℝ)) =
              2 * Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := by
            field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
          rw [h3]
          have h4 : 2 * Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 4 / Real.sqrt (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
            have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
            nlinarith
          have h5 : 4 / Real.sqrt (p : ℝ) ≤ 4 / Real.sqrt z₀ :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsqrtp
          have : 0 ≤ 1 / Real.sqrt z₀ := by positivity
          linarith [show 4 / Real.sqrt z₀ = 4 * (1 / Real.sqrt z₀) by ring,
            show 8 / Real.sqrt z₀ = 8 * (1 / Real.sqrt z₀) by ring]
        rw [hpf, Finset.card_singleton, pow_one, htot]
        have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        calc (2 / ((p : ℝ) * ((p : ℝ) - 1))) * ((q' / Nat.gcd q' (p ^ 2) : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)
            ≤ (2 / ((p : ℝ) * ((p : ℝ) - 1))) * ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hpow_g (by positivity)
          _ = (2 / ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ ((3 : ℝ) / 2)) * (q' : ℝ) ^ (-(3 : ℝ) / 4) := by ring
          _ ≤ (8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hp_ratio (by positivity)
      have hcard_f : (𝒟.filter (fun d => Nat.gcd q' d ≠ 1)).card ≤ q'.divisors.card := by
        have hsub_f : 𝒟.filter (fun d => Nat.gcd q' d ≠ 1) ⊆ q'.divisors.image (fun p => p ^ 2) := by
          intro d hd
          obtain ⟨hd𝒟, hne1⟩ := Finset.mem_filter.mp hd
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd𝒟
          have hpr := (Finset.mem_filter.mp hp).2.1
          have hp_dvd_q' : p ∣ q' := by
            by_contra hndvd
            have hcop : Nat.Coprime q' (p ^ 2) := (hpr.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
            exact hne1 hcop.gcd_eq_one
          exact Finset.mem_image.mpr ⟨p, Nat.mem_divisors.mpr ⟨hp_dvd_q', by omega⟩, rfl⟩
        exact (Finset.card_le_card hsub_f).trans Finset.card_image_le
      calc (∑ d ∈ 𝒟.filter (fun d => Nat.gcd q' d ≠ 1),
              ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
          ≤ ∑ _d ∈ 𝒟.filter (fun d => Nat.gcd q' d ≠ 1), ((8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(3 : ℝ) / 4)) :=
            Finset.sum_le_sum hterm2
        _ = ((𝒟.filter (fun d => Nat.gcd q' d ≠ 1)).card : ℝ) * ((8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(3 : ℝ) / 4)) := by
            simp
        _ ≤ (q'.divisors.card : ℝ) * ((8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_f) (by positivity)
        _ ≤ (C4 * (q' : ℝ) ^ ((1 : ℝ) / 4)) * ((8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (hC4 q' hq'1) (by positivity)
        _ = (8 * C4 / Real.sqrt z₀) * ((q' : ℝ) ^ ((1 : ℝ) / 4) * (q' : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
        _ = (8 * C4 / Real.sqrt z₀) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_add hq'pos]; congr 2; norm_num
    dsimp only [W_sq]
    linarith [show (8 + 8 * C4) / Real.sqrt z₀ * (q' : ℝ) ^ (-(1 : ℝ) / 2) =
      (8 / Real.sqrt z₀) * (q' : ℝ) ^ (-(1 : ℝ) / 2) + (8 * C4 / Real.sqrt z₀) * (q' : ℝ) ^ (-(1 : ℝ) / 2) by ring]
  have hcov := sum_r0Star_bad_le_of_div_cover (show 16 ≤ N by omega) (Finset.filter_subset _ _)
    (by norm_num : (0 : ℝ) < 1) hcover
  have hms := hk₂ k hk2 𝒟 h𝒟_prop W_sq (by positivity) hW_bound
  have hcomb : 16 * C_div *
      ((∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        (g : ℝ) ^ ((1 : ℝ) / 50) * W_sq + (N : ℝ) ^ (-(1 : ℝ) / 10000)) ≤ 1 / 20 := by
    have h1 : 16 * C_div * (8 / Real.sqrt z₀ + (g : ℝ) ^ ((1 : ℝ) / 50) * W_sq) ≤ 1 / 60 := by
      have heq : 16 * C_div * (8 / Real.sqrt z₀ + (g : ℝ) ^ ((1 : ℝ) / 50) * W_sq) =
          (16 * C_div * (8 + (g : ℝ) ^ ((1 : ℝ) / 50) * (8 + 8 * C4))) / Real.sqrt z₀ := by
        dsimp only [W_sq]; ring
      rw [heq, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      dsimp only [K_sq] at hsq_ge
      linarith
    have h2 : 16 * C_div * (∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤
        16 * C_div * (8 / Real.sqrt z₀) :=
      mul_le_mul_of_nonneg_left hmain_sum (by positivity)
    linarith
  have hlogN_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  calc (∑ n ∈ B_sq_lo, (r0Star N n : ℝ))
      ≤ (16 / (1 * (Real.log (N : ℝ)) ^ 2)) * ∑ d ∈ 𝒟, repLambda P (topBoxDiv g b k d) := hcov
    _ ≤ (16 / (Real.log (N : ℝ)) ^ 2) * (C_div * ((topBox g b k).card : ℝ) *
          ((∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
            (g : ℝ) ^ ((1 : ℝ) / 50) * W_sq + (N : ℝ) ^ (-(1 : ℝ) / 10000))) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hms (by positivity)
    _ = (16 * C_div * ((∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W_sq + (N : ℝ) ^ (-(1 : ℝ) / 10000))) *
          ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hlogN_sq_pos.le

/-! ## Bad Set 3 (`B₁`): Large `z₀`-Smooth Part `n₁ > D` (Rankin's Trick) -/

set_option maxHeartbeats 800000 in
lemma sum_r0Star_B1_le (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_1 : ℕ, 20 ≤ k_1 ∧ ∀ k : ℕ, k_1 ≤ k →
        let N := g ^ k
        let D := D_param N
        let z₀ := z0_param N
        let B₁ := (topBox g b k).filter (fun n =>
          0 < r0Star N n ∧ D < rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀))
        (∑ n ∈ B₁, (r0Star N n : ℝ)) ≤
          (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C_div, hCdiv_pos, hmaster⟩ := master_divisor_sum_bound hGRH hg₁25 hg₁_prop
  obtain ⟨C_w, hCw_pos, hCw⟩ := gcd_sum_weight_rpow_le
  obtain ⟨C_m, hCm_pos, hCm⟩ := sum_inv_prime_mod4_one_asymptotic hGRH
  obtain ⟨C_ψ, hCψ_pos, hCψ⟩ := sum_vonMangoldt_div_le hGRH
  intro g b hg hb
  obtain ⟨k₂, hk₂20, hk₂⟩ := hmaster g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have htend_logN : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_gk
  have htend_u : Tendsto (fun k : ℕ => u_param (g ^ k)) atTop atTop := by
    dsimp only [u_param]
    exact (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      (Real.tendsto_log_atTop.comp htend_logN))
  -- Show Rankin exponent -(1/2)(u-1) log u + u + 4 C_m + 8 C_ψ √u log u → -∞
  let K_r : ℝ := 60 * 16 * C_div * (1 + (g : ℝ) ^ ((1 : ℝ) / 50) * C_w)
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      k₂ ≤ k ∧
      256 ≤ g ^ k ∧
      10 ≤ (D_param (g ^ k) : ℝ) ∧
      (4 : ℝ) ≤ z0_param (g ^ k) ∧
      10 ≤ u_param (g ^ k) ∧
      ((1 / 2 : ℝ) * Real.log (u_param (g ^ k))) / Real.log (z0_param (g ^ k)) ≤ 1 / 4 ∧
      Real.exp (-((u_param (g ^ k) - 1) * ((1 / 2 : ℝ) * Real.log (u_param (g ^ k)))) +
        ((1 / 2 : ℝ) * u_param (g ^ k) + 4 * C_m +
          8 * C_ψ * Real.sqrt (u_param (g ^ k)) * Real.log (u_param (g ^ k)))) ≤ 1 / (max 1 K_r) ∧
      16 * C_div * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 / 60 := by
    -- Asymptotics as u → ∞: √u ≤ u^(1/2), so 8 C_ψ √u log u ≤ (1/8) u log u and u + 4 C_m ≤ (1/8) u log u
    have hlogD_big : ∀ᶠ k : ℕ in atTop, Real.log ((g ^ k : ℕ) : ℝ) / 10000 ≤ Real.log (D_param (g ^ k) : ℝ) ∧
        10 ≤ (D_param (g ^ k) : ℝ) := by
      have ht_D : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
      filter_upwards [ht_D.eventually_ge_atTop 22, htend_logN.eventually_ge_atTop 100000] with k hD22 hlog10
      have hD_ge : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D_param (g ^ k) : ℝ) := by
        have := Nat.lt_floor_add_one (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)); dsimp only [D_param]; linarith
      refine ⟨?_, by linarith⟩
      have h1 : Real.log (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2) ≤ Real.log (D_param (g ^ k) : ℝ) :=
        Real.log_le_log (by positivity) hD_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlogz0_big : ∀ᶠ k : ℕ in atTop,
        4 ≤ z0_param (g ^ k) ∧
        ((1 / 2 : ℝ) * Real.log (u_param (g ^ k))) / Real.log (z0_param (g ^ k)) ≤ 1 / 4 := by
      -- log(z0) = log(D) / u ≥ (log N) / (40000 log log N) ≥ 4 * u eventually!
      have hlog_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 400000)
      filter_upwards [hlogD_big, htend_logN.eventually hlog_o, htend_logN.eventually_ge_atTop 100000,
        htend_u.eventually_ge_atTop 10] with k ⟨hlogD, hD10⟩ hlo hlog10 hu10
      set N := g ^ k
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg hll_pos.le, Real.norm_of_nonneg (by positivity)] at hlo
      have hlogz0_eq : Real.log (z0_param N) = Real.log (D_param N : ℝ) / u_param N := by
        dsimp only [z0_param]
        rw [Real.log_rpow (by linarith)]; ring
      have hlogz0_ge_2u : 2 * u_param N ≤ Real.log (z0_param N) := by
        rw [hlogz0_eq, le_div_iff₀ (by linarith)]
        have h1 : Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ≤
            ((1 / 400000 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 := by
          have := mul_le_mul hlo hlo hll_pos.le (by positivity); linarith
        have h2 : ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log (N : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
        have h3 : 2 * u_param N * u_param N = 32 * (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))) := by
          dsimp only [u_param]; ring
        have h4 : ((1 / 400000 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 =
            (1 / 160000000000 : ℝ) * Real.log (N : ℝ) := by rw [mul_pow, h2]; norm_num
        linarith
      constructor
      · have hz_eq : z0_param N = Real.exp (Real.log (z0_param N)) :=
          (Real.exp_log (Real.rpow_pos_of_pos (by linarith) _)).symm
        rw [hz_eq]
        have h4_le : (4 : ℝ) ≤ Real.exp 20 := by
          have := Real.add_one_le_exp (20 : ℝ); linarith
        exact h4_le.trans (Real.exp_le_exp.mpr (by linarith))
      · rw [div_le_iff₀ (by linarith)]
        have hlu : Real.log (u_param N) ≤ u_param N := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u_param N)]
        linarith
    have hexp_small : ∀ᶠ k : ℕ in atTop,
        Real.exp (-((u_param (g ^ k) - 1) * ((1 / 2 : ℝ) * Real.log (u_param (g ^ k)))) +
          ((1 / 2 : ℝ) * u_param (g ^ k) + 4 * C_m +
            8 * C_ψ * Real.sqrt (u_param (g ^ k)) * Real.log (u_param (g ^ k)))) ≤ 1 / (max 1 K_r) := by
      let B_e : ℝ := Real.log (max 1 K_r) + 4 * C_m + 10
      let U0 : ℝ := max (Real.exp 8) ((64 * C_ψ) ^ 2 + B_e + 10)
      filter_upwards [htend_u.eventually_ge_atTop U0] with k hu
      set u := u_param (g ^ k)
      have hu_ge_e8 : Real.exp 8 ≤ u := (le_max_left _ _).trans hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu_ge_e8
      have hu_ge_big : (64 * C_ψ) ^ 2 + B_e + 10 ≤ u := (le_max_right _ _).trans hu
      have hlog_u_ge8 : (8 : ℝ) ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu_ge_e8
        rwa [Real.log_exp] at this
      have hsqrt_le : 8 * C_ψ * Real.sqrt u ≤ (1 / 8 : ℝ) * u := by
        have h1 : 64 * C_ψ ≤ Real.sqrt u := by
          rw [Real.le_sqrt (by positivity) hu_pos.le]
          linarith [show (0 : ℝ) ≤ B_e by dsimp only [B_e]; linarith [Real.log_nonneg (le_max_left 1 K_r)]]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg u)
        rw [Real.mul_self_sqrt hu_pos.le] at h2
        linarith
      have hterm_psi : 8 * C_ψ * Real.sqrt u * Real.log u ≤ (1 / 8 : ℝ) * u * Real.log u :=
        mul_le_mul_of_nonneg_right hsqrt_le (by linarith)
      have hterm_main : -((u - 1) * ((1 / 2 : ℝ) * Real.log u)) +
          ((1 / 2 : ℝ) * u + 4 * C_m + 8 * C_ψ * Real.sqrt u * Real.log u) ≤
          -Real.log (max 1 K_r) := by
        have hu10 : 10 ≤ u := by
          have : (0 : ℝ) ≤ B_e := by dsimp only [B_e]; linarith [Real.log_nonneg (le_max_left 1 K_r)]
          nlinarith [sq_nonneg (64 * C_ψ)]
        have h1 : (1 / 2 : ℝ) * u ≤ (1 / 16 : ℝ) * u * Real.log u := by nlinarith
        have h2 : (1 / 2 : ℝ) * Real.log u ≤ (1 / 16 : ℝ) * u * Real.log u := by nlinarith
        have h3 : (1 / 4 : ℝ) * u * Real.log u ≥ 2 * u := by nlinarith
        have h4 : B_e ≤ u := by nlinarith [sq_nonneg (64 * C_ψ)]
        dsimp only [B_e] at h4
        linarith
      calc Real.exp (-((u - 1) * ((1 / 2 : ℝ) * Real.log u)) +
              ((1 / 2 : ℝ) * u + 4 * C_m + 8 * C_ψ * Real.sqrt u * Real.log u))
          ≤ Real.exp (-Real.log (max 1 K_r)) := Real.exp_le_exp.mpr hterm_main
        _ = 1 / (max 1 K_r) := by rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), one_div]
    have hN_small : ∀ᶠ k : ℕ in atTop, 16 * C_div * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 / 60 := by
      have ht_N : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp htend_gk
      filter_upwards [ht_N.eventually_ge_atTop (max 1 (60 * 16 * C_div)), htend_gk.eventually_ge_atTop 2] with k hNbig hN2
      have hNpos : (0 : ℝ) < ((g ^ k : ℕ) : ℝ) := by linarith
      have hinv : ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) = (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000))⁻¹ := by
        rw [show -(1 : ℝ) / 10000 = -((1 : ℝ) / 10000) by ring, Real.rpow_neg hNpos.le]
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 := (le_max_right 1 (60 * 16 * C_div)).trans hNbig
      linarith
    filter_upwards [Filter.eventually_ge_atTop k₂, htend_gk.eventually_ge_atTop 256,
      hlogD_big, hlogz0_big, htend_u.eventually_ge_atTop 10, hexp_small, hN_small]
      with k hk2 h256 ⟨_, hD10⟩ ⟨hz4, hη4⟩ hu10 hexps hNs
    exact ⟨hk2, by exact_mod_cast h256, hD10, hz4, hu10, hη4, hexps, hNs⟩
  obtain ⟨k_1, hk_1⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_1, hk₂20.trans (hk_1 k_1 le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk2, hN256, hD10, hz4, hu10, hη4, hexp_small, hNerr⟩ := hk_1 k hk
  set N := g ^ k
  set P := Nat.sqrt N
  set D := D_param N
  set Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  set u := u_param N
  set z₀ := z0_param N
  set B₁ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ D < rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀))
  set 𝒟₁ := (Finset.Icc 1 D).filter (fun (d : ℕ) =>
    Odd d ∧ (D : ℝ) / z₀ < (d : ℝ) ∧ ∀ (p : ℕ), p ∈ d.primeFactors → (p : ℝ) ≤ z₀ ∧ p % 4 = 1)
  have hD1 : 1 ≤ D := by exact_mod_cast (show (1 : ℝ) ≤ (D : ℝ) by linarith)
  have h𝒟₁_prop : ∀ d ∈ 𝒟₁, 1 ≤ d ∧ d ≤ D ∧ Odd d := fun d hd => by
    obtain ⟨hI, hodd, _, _⟩ := Finset.mem_filter.mp hd
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hodd⟩
  have hcover : ∀ n ∈ B₁, (1 : ℝ) ≤ ∑ d ∈ 𝒟₁, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨_, hr0_pos, hgt⟩ := Finset.mem_filter.mp hn
    have hprops := r0Star_pos_props hN256 hr0_pos
    have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hprops.1
    set n₁ := rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)
    have hn₁_smooth : ∀ p ∈ n₁.primeFactors, (p : ℝ) ≤ z₀ := fun p hp => by
      have hm := (rangePart_primeFactors hn_ne0 (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)) ▸ hp
      exact (Finset.mem_filter.mp hm).2.2
    obtain ⟨d, hd_dvd_n1, hd_lo, hd_hi⟩ := exists_smooth_divisor_in_interval hD1 (by linarith) n₁ hgt hn₁_smooth
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_n1 (rangePart_pos n _)
    have hd_dvd_n : d ∣ n := hd_dvd_n1.trans (rangePart_dvd hn_ne0 _)
    have hd_pf : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z₀ ∧ p % 4 = 1 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_n1 := (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd_n1
      have hp_n1 : p ∈ n₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_n1, (rangePart_pos n _).ne'⟩
      have hm := (rangePart_primeFactors hn_ne0 (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)) ▸ hp_n1
      obtain ⟨hp_n, hp2, hpz⟩ := Finset.mem_filter.mp hm
      have hp4 : p % 4 = 1 := by
        rcases hprops.2.2.2 p hp_n with rfl | h1
        · exact absurd rfl hp2
        · exact h1
      exact ⟨hpz, hp4⟩
    have hd_odd : Odd d := by
      rw [Nat.odd_iff]; by_contra h
      have h2dvd : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have h2pf : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩
      have := (hd_pf 2 h2pf).2; norm_num at this
    have hd_mem : d ∈ 𝒟₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_hi⟩, hd_odd, hd_lo, hd_pf⟩
    have hsingle := Finset.single_le_sum (f := fun x => if x ∣ n then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hd_mem
    simpa [hd_dvd_n] using hsingle
  -- Rankin parameter η = ((1/2) log u) / log z₀ ∈ (0, 1/4]
  set α : ℝ := (1 / 2 : ℝ) * Real.log u
  set η : ℝ := α / Real.log z₀
  have hlogz0_pos : 0 < Real.log z₀ := Real.log_pos (by linarith)
  have hα_pos : 0 < α := by dsimp only [α]; have := Real.log_pos (by linarith : (1 : ℝ) < u); linarith
  have hη_pos : 0 < η := div_pos hα_pos hlogz0_pos
  -- Bound the Rankin Euler product S_rk := (D / z₀)^(-η) * ∑_{m ∈ M_z0} 2^ω(m) m^η / φ(m)
  set M_z0 := (Finset.Icc 1 D).filter (fun (m : ℕ) => Odd m ∧ ∀ (p : ℕ), p ∈ m.primeFactors → (p : ℝ) ≤ z₀ ∧ p % 4 = 1)
  set P_z0 := (Finset.Icc 1 (Nat.floor z₀)).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1)
  set E_rk : ℝ := Real.exp (-((u - 1) * ((1 / 2 : ℝ) * Real.log u)) +
    ((1 / 2 : ℝ) * u + 4 * C_m + 8 * C_ψ * Real.sqrt u * Real.log u))
  have hS_rk_le : ((D : ℝ) / z₀) ^ (-η) *
      (∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η) ≤ E_rk := by
    have hEuler := sum_smooth_mod4_rpow_le_exp hD1 (by linarith : (1 : ℝ) ≤ z₀) hη_pos.le hη4
    -- Exact identity: (D / z₀)^(-η) = exp(-(u - 1) * α)
    have hD_z0_eq : ((D : ℝ) / z₀) ^ (-η) = Real.exp (-((u - 1) * α)) := by
      have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
      have hz0pos : (0 : ℝ) < z₀ := by linarith
      rw [Real.rpow_def_of_pos (div_pos hDpos hz0pos), Real.log_div hDpos.ne' hz0pos.ne']
      congr 1
      have hlogz : Real.log z₀ = Real.log (D : ℝ) / u := by
        dsimp only [z₀, z0_param]; rw [Real.log_rpow hDpos]; ring
      have hlogD : Real.log (D : ℝ) = u * Real.log z₀ := by rw [hlogz]; field_simp [(show u ≠ 0 by linarith)]
      rw [hlogD]
      dsimp only [η]
      field_simp [hlogz0_pos.ne']
    -- Bound exponent ∑_{p ∈ P_z0} 3 p^η / (p - 1) ≤ (1/2) u + 4 C_m + 8 C_ψ √u log u
    have hsum_exp : (∑ p ∈ P_z0, 3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) ≤
        (1 / 2 : ℝ) * u + 4 * C_m + 8 * C_ψ * Real.sqrt u * Real.log u := by
      have hexp_a : Real.exp α = Real.sqrt u := by
        dsimp only [α]; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < u)]; ring_nf
      have hpt : ∀ p ∈ P_z0,
          3 * (p : ℝ) ^ η / ((p : ℝ) - 1) ≤
            (15 / 4 : ℝ) * (1 / (p : ℝ)) + (15 / 4 : ℝ) * η * Real.sqrt u * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
        intro p hp
        obtain ⟨hpI, hpr, hp4⟩ := Finset.mem_filter.mp hp
        have hp5 : 5 ≤ p := by have := hpr.two_le; omega
        have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hp_le_z0 : (p : ℝ) ≤ z₀ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hpI).2
        -- e^t ≤ 1 + t * e^t for t = η log p ≤ α
        set t : ℝ := η * Real.log (p : ℝ)
        have ht_nn : 0 ≤ t := mul_nonneg hη_pos.le (Real.log_nonneg (by linarith))
        have ht_le_a : t ≤ α := by
          dsimp only [t, η]
          have hlog_le : Real.log (p : ℝ) ≤ Real.log z₀ := Real.log_le_log (by linarith) hp_le_z0
          calc α / Real.log z₀ * Real.log (p : ℝ) ≤ α / Real.log z₀ * Real.log z₀ :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = α := div_mul_cancel₀ α hlogz0_pos.ne'
        have hpη_le : (p : ℝ) ^ η ≤ 1 + t * Real.sqrt u := by
          have heq : (p : ℝ) ^ η = Real.exp t := by
            rw [Real.rpow_def_of_pos (by linarith)]; dsimp only [t]; ring_nf
          rw [heq]
          have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
          have h2 : (1 - t) * Real.exp t ≤ 1 := by
            have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
            rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
          have h3 : Real.exp t ≤ 1 + t * Real.exp t := by linarith
          have h4 : Real.exp t ≤ Real.sqrt u := by rw [← hexp_a]; exact Real.exp_le_exp.mpr ht_le_a
          have h5 : t * Real.exp t ≤ t * Real.sqrt u := mul_le_mul_of_nonneg_left h4 ht_nn
          linarith
        have hinv_le : 3 / ((p : ℝ) - 1) ≤ (15 / 4 : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        have hvm : ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
          ArithmeticFunction.vonMangoldt_apply_prime hpr
        calc 3 * (p : ℝ) ^ η / ((p : ℝ) - 1)
            = (3 / ((p : ℝ) - 1)) * (p : ℝ) ^ η := by ring
          _ ≤ ((15 / 4 : ℝ) / (p : ℝ)) * (1 + t * Real.sqrt u) :=
              mul_le_mul hinv_le hpη_le (by positivity) (by positivity)
          _ = (15 / 4 : ℝ) * (1 / (p : ℝ)) + (15 / 4 : ℝ) * η * Real.sqrt u * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
              rw [hvm]; dsimp only [t]; ring
      have h1_sum : (∑ p ∈ P_z0, (1 : ℝ) / (p : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (Real.log z₀) + C_m := by
        have hm := hCm z₀ hz4
        linarith [(abs_le.mp hm).2]
      have hllz0 : Real.log (Real.log z₀) ≤ Real.log (Real.log (N : ℝ)) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hz0_le_N : z₀ ≤ (N : ℝ) := by
          have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
            have h1 : (D : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) := Nat.floor_le (by positivity)
            exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)).trans_eq (Real.rpow_one _))
          have hz_le_D : z₀ ≤ (D : ℝ) := by
            dsimp only [z₀, z0_param]
            calc (D : ℝ) ^ (1 / u) ≤ (D : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)
              _ = (D : ℝ) := Real.rpow_one _
          exact hz_le_D.trans hD_le_N
        exact Real.log_le_log hlogz0_pos (Real.log_le_log (by linarith) hz0_le_N)
      have h2_sum : (∑ p ∈ P_z0, ArithmeticFunction.vonMangoldt p / (p : ℝ)) ≤
          C_ψ * (1 + Real.log z₀) := by
        have hsub : P_z0 ⊆ Finset.Icc 1 (Nat.floor z₀) := Finset.filter_subset _ _
        have hfl1 : 1 ≤ Nat.floor z₀ := (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith)
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun n => ArithmeticFunction.vonMangoldt n / (n : ℝ)) hsub
          (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
        have h2 := hCψ (Nat.floor z₀) hfl1
        have hlog_fl : Real.log ((Nat.floor z₀ : ℕ) : ℝ) ≤ Real.log z₀ :=
          Real.log_le_log (by exact_mod_cast hfl1) (Nat.floor_le (by linarith))
        have h3 : C_ψ * (1 + Real.log ((Nat.floor z₀ : ℕ) : ℝ)) ≤ C_ψ * (1 + Real.log z₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hCψ_pos.le
        exact (h1.trans h2).trans h3
      have hη_term : (15 / 4 : ℝ) * η * Real.sqrt u * (C_ψ * (1 + Real.log z₀)) ≤
          8 * C_ψ * Real.sqrt u * Real.log u := by
        have hlogz0_ge1 : (1 : ℝ) ≤ Real.log z₀ := by
          have h3 : Real.exp 1 ≤ z₀ := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h3
          rwa [Real.log_exp] at this
        have h1log : (1 + Real.log z₀) / Real.log z₀ ≤ 2 := by
          rw [div_le_iff₀ hlogz0_pos]; linarith
        have heq : (15 / 4 : ℝ) * η * Real.sqrt u * (C_ψ * (1 + Real.log z₀)) =
            (15 / 8 : ℝ) * C_ψ * Real.sqrt u * Real.log u * ((1 + Real.log z₀) / Real.log z₀) := by
          dsimp only [η, α]; ring
        rw [heq]
        have hnn : 0 ≤ (15 / 8 : ℝ) * C_ψ * Real.sqrt u * Real.log u := by
          have : 0 ≤ Real.log u := Real.log_nonneg (by linarith); positivity
        have hmul := mul_le_mul_of_nonneg_left h1log hnn
        linarith
      calc (∑ p ∈ P_z0, 3 * (p : ℝ) ^ η / ((p : ℝ) - 1))
          ≤ ∑ p ∈ P_z0, ((15 / 4 : ℝ) * (1 / (p : ℝ)) +
              (15 / 4 : ℝ) * η * Real.sqrt u * (ArithmeticFunction.vonMangoldt p / (p : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = (15 / 4 : ℝ) * (∑ p ∈ P_z0, (1 : ℝ) / (p : ℝ)) +
              (15 / 4 : ℝ) * η * Real.sqrt u * (∑ p ∈ P_z0, ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (15 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) + C_m) +
              (15 / 4 : ℝ) * η * Real.sqrt u * (C_ψ * (1 + Real.log z₀)) := by
            have hA : (15 / 4 : ℝ) * (∑ p ∈ P_z0, (1 : ℝ) / (p : ℝ)) ≤
                (15 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) + C_m) := by linarith
            have hB := mul_le_mul_of_nonneg_left h2_sum (by positivity : 0 ≤ (15 / 4 : ℝ) * η * Real.sqrt u)
            linarith
        _ ≤ (1 / 2 : ℝ) * u + 4 * C_m + 8 * C_ψ * Real.sqrt u * Real.log u := by
            have hu_def : u = 4 * Real.log (Real.log (N : ℝ)) := rfl
            have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith
            linarith
    calc ((D : ℝ) / z₀) ^ (-η) *
          (∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η)
        ≤ Real.exp (-((u - 1) * α)) * Real.exp (∑ p ∈ P_z0, 3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) := by
          rw [hD_z0_eq]
          exact mul_le_mul_of_nonneg_left hEuler (Real.exp_pos _).le
      _ = Real.exp (-((u - 1) * α) + ∑ p ∈ P_z0, 3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) := (Real.exp_add _ _).symm
      _ ≤ E_rk := Real.exp_le_exp.mpr (by dsimp only [α]; linarith)
  -- Main sum ≤ E_rk (since d ∈ 𝒟₁ ⊆ M_z0 and 1 ≤ (d / (D/z₀))^η)
  have hmain_sum : (∑ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤ E_rk := by
    have hsub : 𝒟₁ ⊆ M_z0 := by
      intro d hd
      obtain ⟨hI, hodd, _, hpf⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hI, hodd, hpf⟩
    have hpt : ∀ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) ≤
        ((D : ℝ) / z₀) ^ (-η) * (((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * (d : ℝ) ^ η) := by
      intro d hd
      have hd_lo : (D : ℝ) / z₀ < (d : ℝ) := (Finset.mem_filter.mp hd).2.2.1
      have hge1 : (1 : ℝ) ≤ ((D : ℝ) / z₀) ^ (-η) * (d : ℝ) ^ η := by
        rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, one_le_div (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hd_lo.le hη_pos.le
      calc (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)
          = 1 * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := (one_mul _).symm
        _ ≤ (((D : ℝ) / z₀) ^ (-η) * (d : ℝ) ^ η) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) :=
            mul_le_mul_of_nonneg_right hge1 (by positivity)
        _ = ((D : ℝ) / z₀) ^ (-η) * (((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * (d : ℝ) ^ η) := by ring
    calc (∑ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ))
        ≤ ∑ d ∈ 𝒟₁, ((D : ℝ) / z₀) ^ (-η) * (((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * (d : ℝ) ^ η) :=
          Finset.sum_le_sum hpt
      _ = ((D : ℝ) / z₀) ^ (-η) * ∑ d ∈ 𝒟₁, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * (d : ℝ) ^ η :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((D : ℝ) / z₀) ^ (-η) * ∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ E_rk := hS_rk_le
  -- W bound: W := C_w * E_rk via d = d₁ * m (d₁ = gcd q' d)
  let W₁ : ℝ := C_w * E_rk
  have hW_bound : ∀ q' ∈ Finset.Icc 2 (Q₀ * D),
      (∑ d ∈ 𝒟₁, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
        ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      W₁ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro q' hq'
    have hq'1 : 1 ≤ q' := by have := (Finset.mem_Icc.mp hq').1; omega
    have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    let pair : ℕ → ℕ × ℕ := fun d => (Nat.gcd q' d, d / Nat.gcd q' d)
    have hmaps : ∀ d ∈ 𝒟₁, pair d ∈ q'.divisors ×ˢ M_z0 := by
      intro d hd
      obtain ⟨hI, hodd, _, hpf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hI
      set d₁ := Nat.gcd q' d
      set m := d / d₁
      have hd₁_dvd_q' : d₁ ∣ q' := Nat.gcd_dvd_left _ _
      have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_right _ _
      have hd_eq : d = d₁ * m := (Nat.mul_div_cancel' hd₁_dvd_d).symm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hd_eq; omega
        · exact hpos
      have hm_dvd_d : m ∣ d := ⟨d₁, by rw [hd_eq, mul_comm]⟩
      have hmD : m ≤ D := (Nat.le_of_dvd hd1 hm_dvd_d).trans hdD
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]; by_contra h
        have h2 : 2 ∣ d := (Nat.dvd_of_mod_eq_zero (by omega)).trans hm_dvd_d
        obtain ⟨t, ht⟩ := hodd; omega
      have hm_pf : ∀ p ∈ m.primeFactors, (p : ℝ) ≤ z₀ ∧ p % 4 = 1 := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact hpf p (Nat.mem_primeFactors.mpr ⟨hpr, (Nat.dvd_of_mem_primeFactors hp).trans hm_dvd_d, by omega⟩)
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_q', by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmD⟩, hm_odd, hm_pf⟩⟩
    have hinj : Set.InjOn pair (𝒟₁ : Set ℕ) := by
      intro a _ b _ hab
      have h1 : Nat.gcd q' a = Nat.gcd q' b := (Prod.mk.inj hab).1
      have h2 : a / Nat.gcd q' a = b / Nat.gcd q' b := (Prod.mk.inj hab).2
      calc a = Nat.gcd q' a * (a / Nat.gcd q' a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd q' b * (b / Nat.gcd q' b) := by rw [h2, h1]
        _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    let F_pair : ℕ × ℕ → ℝ := fun x =>
      (((2 : ℝ) ^ x.1.primeFactors.card / (Nat.totient x.1 : ℝ)) * (x.1 : ℝ) ^ ((3 : ℝ) / 4 + η)) *
      (((2 : ℝ) ^ x.2.primeFactors.card / (Nat.totient x.2 : ℝ)) * (x.2 : ℝ) ^ η)
    have hpt_pair : ∀ d ∈ 𝒟₁,
        ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
        (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((D : ℝ) / z₀) ^ (-η) * F_pair (pair d) := by
      intro d hd
      obtain ⟨hI, _, hd_lo, _⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hI).1
      set d₁ := Nat.gcd q' d
      set m := d / d₁
      have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left d hq'1
      have hd_eq : d = d₁ * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hd_eq; omega
        · exact hpos
      have hdiv_eq : ((q' / d₁ : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) =
          (q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4) := by
        have hqdiv : ((q' / d₁ : ℕ) : ℝ) = (q' : ℝ) / (d₁ : ℝ) := by
          have hd₁_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (show d₁ ≠ 0 by omega)
          rw [eq_div_iff hd₁_ne]; exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q' d)
        rw [hqdiv, Real.div_rpow hq'pos.le (Nat.cast_nonneg d₁), div_eq_mul_inv,
          ← Real.rpow_neg (Nat.cast_nonneg d₁), show -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 by ring]
      have hge1 : (1 : ℝ) ≤ ((D : ℝ) / z₀) ^ (-η) * (d : ℝ) ^ η := by
        rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, one_le_div (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hd_lo.le hη_pos.le
      have hmul_w : (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) ≤
          ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
            ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by
        rw [hd_eq]
        have hnum := two_pow_primeFactors_mul_le hd₁_pos hm1
        have hden := totient_mul_ge hd₁_pos hm1
        have hphi1 : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd₁_pos
        have hphi2 : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
        calc (2 : ℝ) ^ (d₁ * m).primeFactors.card / (Nat.totient (d₁ * m) : ℝ)
            ≤ ((2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ m.primeFactors.card) /
                ((Nat.totient d₁ : ℝ) * (Nat.totient m : ℝ)) :=
              div_le_div₀ (by positivity) hnum (mul_pos hphi1 hphi2) hden
          _ = ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by ring
      have hd_rpow : (d : ℝ) ^ η = (d₁ : ℝ) ^ η * (m : ℝ) ^ η := by
        rw [hd_eq, Nat.cast_mul]; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hd1_add : (d₁ : ℝ) ^ ((3 : ℝ) / 4) * (d₁ : ℝ) ^ η = (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η) :=
        (Real.rpow_add (by exact_mod_cast (show 0 < d₁ by omega)) _ _).symm
      rw [hdiv_eq]
      dsimp only [F_pair, pair]
      calc ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))
          ≤ (((D : ℝ) / z₀) ^ (-η) * (d : ℝ) ^ η) *
              (((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))) := by
            have h1 := mul_le_mul_of_nonneg_right hge1
              (by positivity : 0 ≤ ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4)))
            linarith
        _ ≤ (((D : ℝ) / z₀) ^ (-η) * (d : ℝ) ^ η) *
              ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ))) *
                ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul_w (by positivity)) (by positivity)
        _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((D : ℝ) / z₀) ^ (-η) *
              ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                ((d₁ : ℝ) ^ ((3 : ℝ) / 4) * (d₁ : ℝ) ^ η)) *
              (((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η)) := by
            rw [hd_rpow]; ring
        _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((D : ℝ) / z₀) ^ (-η) *
              ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)) *
              (((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η)) := by
            rw [hd1_add]
    have hsum_img : (∑ d ∈ 𝒟₁, F_pair (pair d)) ≤
        (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)) *
        (∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η) := by
      have hsub_img : 𝒟₁.image pair ⊆ q'.divisors ×ˢ M_z0 := by
        intro x hx; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; exact hmaps d hd
      calc (∑ d ∈ 𝒟₁, F_pair (pair d))
          = ∑ x ∈ 𝒟₁.image pair, F_pair x := (Finset.sum_image hinj).symm
        _ ≤ ∑ x ∈ q'.divisors ×ˢ M_z0, F_pair x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by dsimp only [F_pair]; positivity)
        _ = ∑ d₁ ∈ q'.divisors, ∑ m ∈ M_z0, F_pair (d₁, m) := by rw [Finset.sum_product]
        _ = (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)) *
              (∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d₁ _ => by dsimp only [F_pair]; exact (Finset.mul_sum _ _ _).symm)
    calc (∑ d ∈ 𝒟₁, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
        ≤ ∑ d ∈ 𝒟₁, (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((D : ℝ) / z₀) ^ (-η) * F_pair (pair d) :=
          Finset.sum_le_sum hpt_pair
      _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((D : ℝ) / z₀) ^ (-η) * ∑ d ∈ 𝒟₁, F_pair (pair d) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((D : ℝ) / z₀) ^ (-η) *
            ((∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)) *
              (∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η)) :=
          mul_le_mul_of_nonneg_left hsum_img (by positivity)
      _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) *
            (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)) *
            (((D : ℝ) / z₀) ^ (-η) * ∑ m ∈ M_z0, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η) := by ring
      _ ≤ (q' : ℝ) ^ (-(3 : ℝ) / 4) * (C_w * (q' : ℝ) ^ ((1 : ℝ) / 4)) * E_rk := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hCw q' hq'1 η hη_pos.le hη4) (by positivity)) hS_rk_le
            (by positivity) (by positivity)
      _ = W₁ * ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (q' : ℝ) ^ ((1 : ℝ) / 4)) := by dsimp only [W₁]; ring
      _ = W₁ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hq'pos]; congr 2; norm_num
  have hcov := sum_r0Star_bad_le_of_div_cover (show 16 ≤ N by omega) (Finset.filter_subset _ _)
    (by norm_num : (0 : ℝ) < 1) hcover
  have hms := hk₂ k hk2 𝒟₁ h𝒟₁_prop W₁ (by dsimp only [W₁, E_rk]; positivity) hW_bound
  have hcomb : 16 * C_div *
      ((∑ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        (g : ℝ) ^ ((1 : ℝ) / 50) * W₁ + (N : ℝ) ^ (-(1 : ℝ) / 10000)) ≤ 1 / 20 := by
    have h1 : 16 * C_div * (E_rk + (g : ℝ) ^ ((1 : ℝ) / 50) * W₁) ≤ 1 / 60 := by
      have heq : 16 * C_div * (E_rk + (g : ℝ) ^ ((1 : ℝ) / 50) * W₁) =
          (K_r / 60) * E_rk := by dsimp only [W₁, K_r]; ring
      rw [heq]
      have hK_le_max : K_r ≤ max 1 K_r := le_max_right 1 K_r
      have hmax_pos : 0 < max 1 K_r := lt_of_lt_of_le zero_lt_one (le_max_left 1 K_r)
      have hK_pos : 0 ≤ K_r / 60 := by dsimp only [K_r]; positivity
      calc (K_r / 60) * E_rk ≤ (K_r / 60) * (1 / max 1 K_r) := mul_le_mul_of_nonneg_left hexp_small hK_pos
        _ = (1 / 60 : ℝ) * (K_r / max 1 K_r) := by ring
        _ ≤ (1 / 60 : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hmax_pos).mpr hK_le_max) (by norm_num)
        _ = 1 / 60 := mul_one _
    have h2 : 16 * C_div * (∑ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤ 16 * C_div * E_rk :=
      mul_le_mul_of_nonneg_left hmain_sum (by positivity)
    linarith
  have hlogN_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  calc (∑ n ∈ B₁, (r0Star N n : ℝ))
      ≤ (16 / (1 * (Real.log (N : ℝ)) ^ 2)) * ∑ d ∈ 𝒟₁, repLambda P (topBoxDiv g b k d) := hcov
    _ ≤ (16 / (Real.log (N : ℝ)) ^ 2) * (C_div * ((topBox g b k).card : ℝ) *
          ((∑ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
            (g : ℝ) ^ ((1 : ℝ) / 50) * W₁ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hms (by positivity)
    _ = (16 * C_div * ((∑ d ∈ 𝒟₁, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₁ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) *
          ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hlogN_sq_pos.le

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
