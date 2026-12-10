import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.A
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.B
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.CompArithAndSieve
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.CompMajorArcA
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.CompMajorArcB

namespace KcProgComp

open Finset Real
open scoped BigOperators Classical

/-! ### Part 8: Assembly of `L-goldbach-kc-deviation-progression-comparison` -/

lemma coprime_of_mod_eq_coprime {a b D : ℕ} (h : a % D = b % D) (hb : Nat.Coprime b D) :
    Nat.Coprime a D := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb.gcd_eq_one

lemma not_prime_of_not_coprime_of_gt {m D : ℕ} (hD : 0 < D) (hm : D < m) (hnc : ¬ Nat.Coprime m D) :
    ¬ Nat.Prime m := by
  intro hp
  apply hnc
  rw [hp.coprime_iff_not_dvd]
  intro hmd
  have := Nat.le_of_dvd hD hmd
  omega

lemma w_eq_zero_of_not_coprime_of_gt {m D : ℕ} (hD : 0 < D) (hm : D < m) (hnc : ¬ Nat.Coprime m D) :
    KcSPC.w m = 0 := by
  unfold KcSPC.w
  rw [if_neg (not_prime_of_not_coprime_of_gt hD hm hnc)]

lemma gAP_sub_sq_le (D c x1 x2 H j : ℕ) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ H) :
    (gAP D c x2 j - gAP D c x1 j) ^ 2 ≤ (gAP D c H j) ^ 2 := by
  unfold gAP
  by_cases h1 : 1 ≤ c + j * D ∧ c + j * D ≤ x1
  · rw [if_pos h1, if_pos (show 1 ≤ c + j * D ∧ c + j * D ≤ x2 by omega), sub_self, zero_pow (by norm_num)]
    exact sq_nonneg _
  · rw [if_neg h1]
    by_cases h2 : 1 ≤ c + j * D ∧ c + j * D ≤ x2
    · rw [if_pos h2, if_pos (show 1 ≤ c + j * D ∧ c + j * D ≤ H by omega), sub_zero]
    · rw [if_neg h2, sub_self, zero_pow (by norm_num)]
      exact sq_nonneg _

lemma amgm_weighted (u s l : ℝ) (hl : 0 < l) : 2 * u * s ≤ l * u ^ 2 + s ^ 2 / l := by
  have h1 : 0 ≤ l * (u - s / l) ^ 2 := mul_nonneg hl.le (sq_nonneg _)
  have h2 : l * (u - s / l) ^ 2 = l * u ^ 2 - 2 * u * s + s ^ 2 / l := by
    field_simp [hl.ne']; ring
  linarith

lemma sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

lemma corr_le_of_nonneg_le (M : ℕ) (f g : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (k : ℕ) :
    |KcSPC.corr M f k| ≤ |KcSPC.corr M g k| := by
  have h1 : 0 ≤ KcSPC.corr M f k := Finset.sum_nonneg fun u _ => mul_nonneg (hf u) (hf (u + k))
  have h2 : KcSPC.corr M f k ≤ KcSPC.corr M g k := Finset.sum_le_sum fun u _ =>
    mul_le_mul (hfg u) (hfg (u + k)) (hf (u + k)) (le_trans (hf u) (hfg u))
  rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]
  exact h2

set_option maxHeartbeats 800000 in
/-- Core single-residue-class quadratic form bound along `j ∈ [0, ⌊h⌋₊ / D]`. -/
lemma single_class_core (A : ℝ) (hA : 1 ≤ A) :
    ∃ (C : ℝ) (H0 : ℝ), 0 < C ∧ 16 ≤ H0 ∧
      ∀ (N h z : ℝ) (D c r_m : ℕ), H0 ≤ h → h ≤ N / 2 → 2 ≤ z →
        2 ≤ D → 2 ∣ D → (D : ℝ) ≤ (Real.log h) ^ A → primorial ⌊z⌋₊ ∣ D →
        1 ≤ c → c < D → Nat.Coprime c D → r_m < D → Nat.Coprime r_m D →
        ∀ x1 x2 M_u : ℕ, x1 ≤ x2 → x2 ≤ ⌊h⌋₊ →
        ⌊h⌋₊ / D ≤ M_u → ((M_u * D + r_m : ℕ) : ℝ) ≤ 3 * N →
        let H_D := ⌊h⌋₊ / D
        let a_c : ℕ → ℝ := fun j => gAP D c x2 j - gAP D c x1 j
        let L_m : ℕ → ℝ := fun u => if 1 ≤ u ∧ u ≤ M_u then KcSPC.w (u * D + r_m) else 0
        KcSPC.corr H_D a_c 0 * KcSPC.corr M_u L_m 0 +
          2 * ∑ k ∈ Finset.Icc 1 H_D, |KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_m k| ≤
          C * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
               (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
               (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z) := by
  obtain ⟨CW, M0W, hCW, hM0W, hW_ap⟩ := ap_sq_w_sum_coprime A hA
  obtain ⟨CP, U0P, hCP, hU0P, hP_ap⟩ := ap_pair_sieve_mul
  obtain ⟨CS, hCS, hS2⟩ := KcSPC.S2_sq_sum
  obtain ⟨CE, H0E, hCE, hH0E, hE_ap⟩ := energy_interval_gAP A hA
  have hev : ∀ᶠ h : ℝ in Filter.atTop,
      max (max H0E (M0W : ℝ)) 16 ≤ h ∧
      2 * (U0P : ℝ) * (Real.log h) ^ A ≤ h ∧
      (Real.log h) ^ A ≤ Real.sqrt h := by
    have h1 := isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 := isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 by norm_num)
    have hc2 : 0 < 1 / max (2 * (U0P : ℝ)) 1 := by positivity
    filter_upwards [h1.bound (show (0 : ℝ) < 1 by norm_num),
      h2.bound hc2,
      Filter.eventually_ge_atTop (max (max H0E (M0W : ℝ)) 16)] with h hb1 hb2 hmax
    have hh16 : 16 ≤ h := le_trans (le_max_right _ _) hmax
    have hh0 : 0 < h := by linarith
    have hL0 : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _), Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _)] at hb1 hb2
    have hmax_pos : (0 : ℝ) < max (2 * (U0P : ℝ)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hb2' := mul_le_mul_of_nonneg_left hb2 hmax_pos.le
    rw [show max (2 * (U0P : ℝ)) 1 * (1 / max (2 * (U0P : ℝ)) 1 * h ^ (1 : ℝ)) = h by
      rw [Real.rpow_one]; field_simp [hmax_pos.ne']] at hb2'
    refine ⟨hmax, ?_, ?_⟩
    · have hle : 2 * (U0P : ℝ) ≤ max (2 * (U0P : ℝ)) 1 := le_max_left _ _
      exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hL0 A)).trans hb2'
    · rw [Real.sqrt_eq_rpow]; linarith
  obtain ⟨H0_r, hH0_r⟩ := Filter.eventually_atTop.mp hev
  set C_tot := max (max (48 * CW * CW) (24 * CW)) (3 * CP * (CE + CS))
  refine ⟨C_tot, max H0_r 16, by positivity, le_max_right _ _, ?_⟩
  intro N h z D c r_m hh hhN hz hD2 h2D hDL hpyD hc1 hcD hc_cop hr_lt hr_cop x1 x2 M_u hx12 hx2 hHD_Mu hMu3N
  dsimp only
  set H_D := ⌊h⌋₊ / D
  set a_c : ℕ → ℝ := fun j => gAP D c x2 j - gAP D c x1 j
  set L_m : ℕ → ℝ := fun u => if 1 ≤ u ∧ u ≤ M_u then KcSPC.w (u * D + r_m) else 0
  obtain ⟨hmax, hU0_h, hLA_sqrt⟩ := hH0_r h (le_trans (le_max_left _ _) hh)
  have hh_H0E : H0E ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have hh_M0W : (M0W : ℝ) ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have hh16 : 16 ≤ h := le_trans (le_max_right _ _) hmax
  have hh0 : 0 < h := by linarith
  have hN32 : 32 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hz0 : 0 < z := by linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < D)
  have hkap_pos : 0 < KcSPC.kap D := by unfold KcSPC.kap; positivity
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hH_le_h : ((⌊h⌋₊ : ℕ) : ℝ) ≤ h := Nat.floor_le hh0.le
  have hHD_le : (H_D : ℝ) ≤ h / (D : ℝ) :=
    (Nat.cast_div_le : ((⌊h⌋₊ / D : ℕ) : ℝ) ≤ (⌊h⌋₊ : ℝ) / (D : ℝ)).trans
      (div_le_div_of_nonneg_right hH_le_h hDpos.le)
  have hD_le_h : (D : ℝ) ≤ h := by
    have hsqrt_le : Real.sqrt h ≤ h := by
      have hss := Real.mul_self_sqrt hh0.le
      have hs1 : 1 ≤ Real.sqrt h := by rw [Real.le_sqrt (by norm_num) hh0.le]; linarith
      nlinarith
    exact hDL.trans (hLA_sqrt.trans hsqrt_le)
  -- Step 1: Diagonal `corr H_D a_c 0`
  have hcorr_a0_nn : 0 ≤ KcSPC.corr H_D a_c 0 := by
    unfold KcSPC.corr; exact Finset.sum_nonneg fun _ _ => by simp only [add_zero]; exact mul_self_nonneg _
  have hcorr_a0 : KcSPC.corr H_D a_c 0 ≤
      8 * CW * (h / (Nat.totient D : ℝ)) * Real.log h + 4 * (h / (Nat.totient D : ℝ)) * KcSPC.kap D := by
    have h1 : KcSPC.corr H_D a_c 0 ≤ ∑ j ∈ Finset.range (H_D + 1), (gAP D c ⌊h⌋₊ j) ^ 2 := by
      unfold KcSPC.corr
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [add_zero, a_c, ← sq]
      exact gAP_sub_sq_le D c x1 x2 ⌊h⌋₊ j hx12 hx2
    set M_h := ⌊h⌋₊ + 1
    have hMh_ge_h : h ≤ (M_h : ℝ) := by dsimp [M_h]; push_cast; exact le_of_lt (Nat.lt_floor_add_one h)
    have hMh_le_2h : (M_h : ℝ) ≤ 2 * h := by dsimp [M_h]; push_cast; linarith [hH_le_h]
    have hMh_M0W : M0W ≤ M_h := by have : (M0W : ℝ) ≤ M_h := hh_M0W.trans hMh_ge_h; exact_mod_cast this
    have hD_logMh : (D : ℝ) ≤ (Real.log (M_h : ℝ)) ^ A :=
      hDL.trans (Real.rpow_le_rpow hlogh (Real.log_le_log hh0 hMh_ge_h) (by linarith))
    have hlogMh_le : Real.log (M_h : ℝ) ≤ 2 * Real.log h := by
      have h1' : Real.log (M_h : ℝ) ≤ Real.log (2 * h) := Real.log_le_log (by linarith) hMh_le_2h
      rw [Real.log_mul (by norm_num) hh0.ne'] at h1'
      have h2' : Real.log 2 ≤ Real.log h := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h2 : ∑ j ∈ Finset.range (H_D + 1), (gAP D c ⌊h⌋₊ j) ^ 2 ≤
        2 * (∑ m ∈ (Finset.Icc 1 M_h).filter (fun m => m % D = c % D), (KcSPC.w m) ^ 2) +
        2 * ((H_D : ℝ) + 1) * (KcSPC.kap D) ^ 2 := by
      have hpt : ∀ j ∈ Finset.range (H_D + 1),
          (gAP D c ⌊h⌋₊ j) ^ 2 ≤
            2 * (if 1 ≤ c + j * D ∧ c + j * D ≤ ⌊h⌋₊ then (KcSPC.w (c + j * D)) ^ 2 else 0) +
            2 * (KcSPC.kap D) ^ 2 := by
        intro j _
        unfold gAP
        split_ifs
        · nlinarith only [sq_nonneg (KcSPC.w (c + j * D) + KcSPC.kap D)]
        · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
          exact mul_nonneg (by norm_num) (sq_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_w : ∑ j ∈ Finset.range (H_D + 1),
          (if 1 ≤ c + j * D ∧ c + j * D ≤ ⌊h⌋₊ then (KcSPC.w (c + j * D)) ^ 2 else 0) ≤
          ∑ m ∈ (Finset.Icc 1 M_h).filter (fun m => m % D = c % D), (KcSPC.w m) ^ 2 := by
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn (fun j => c + j * D)
            ↑((Finset.range (H_D + 1)).filter (fun j => 1 ≤ c + j * D ∧ c + j * D ≤ ⌊h⌋₊)) := by
          intro j1 _ j2 _ heq
          have : j1 * D = j2 * D := Nat.add_left_cancel heq
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) this
        have himg : ((Finset.range (H_D + 1)).filter (fun j => 1 ≤ c + j * D ∧ c + j * D ≤ ⌊h⌋₊)).image
            (fun j => c + j * D) ⊆ (Finset.Icc 1 M_h).filter (fun m => m % D = c % D) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          have hjc := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjc.1, by omega⟩, ?_⟩
          rw [add_comm, Nat.mul_add_mod_self_right]
        calc _ = ∑ m ∈ ((Finset.range (H_D + 1)).filter (fun j => 1 ≤ c + j * D ∧ c + j * D ≤ ⌊h⌋₊)).image
                (fun j => c + j * D), (KcSPC.w m) ^ 2 := by rw [Finset.sum_image hinj]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
      push_cast; linarith
    have hW1 := hW_ap M_h D c hMh_M0W (by omega) hD_logMh hc_cop
    have hW1' : CW * ((M_h : ℝ) / (Nat.totient D : ℝ)) * Real.log (M_h : ℝ) ≤
        4 * CW * (h / (Nat.totient D : ℝ)) * Real.log h := by
      have hm1 : (M_h : ℝ) / (Nat.totient D : ℝ) ≤ 2 * (h / (Nat.totient D : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMh_le_2h hphi_pos.le
      have hlogMh0 : 0 ≤ Real.log (M_h : ℝ) := Real.log_nonneg (by linarith)
      have hm2 := mul_le_mul hm1 hlogMh_le hlogMh0 (by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hm2 hCW.le
      linarith
    have hmod_le : 2 * ((H_D : ℝ) + 1) * (KcSPC.kap D) ^ 2 ≤ 4 * (h / (Nat.totient D : ℝ)) * KcSPC.kap D := by
      have hHD1 : (H_D : ℝ) + 1 ≤ 2 * (h / (D : ℝ)) := by
        have h1 : (1 : ℝ) ≤ h / (D : ℝ) := (one_le_div hDpos).mpr hD_le_h
        linarith [hHD_le]
      have heq : 2 * (2 * (h / (D : ℝ))) * (KcSPC.kap D) ^ 2 = 4 * (h / (Nat.totient D : ℝ)) * KcSPC.kap D := by
        unfold KcSPC.kap; field_simp [hDpos.ne', hphi_pos.ne']; ring
      have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHD1 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (KcSPC.kap D))
      linarith
    linarith [h1, h2, hW1, hW1', hmod_le]
  -- Step 2: Diagonal & Off-diagonal of `L_m` using `M_N := max (M_u * D + r_m) (⌊2 * N⌋₊ + 1)`
  set M_N := max (M_u * D + r_m) (⌊2 * N⌋₊ + 1)
  have hMN_ge_2N : 2 * N ≤ (M_N : ℝ) := by
    have h1 : 2 * N < ((⌊2 * N⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (2 * N)
    have h2 : ((⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ≤ M_N := by exact_mod_cast le_max_right _ _
    linarith
  have hMN_le_3N : (M_N : ℝ) ≤ 3 * N := by
    have h1 : ((⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * N := by
      push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith)]
    dsimp [M_N]; rw [Nat.cast_max]; exact max_le hMu3N h1
  have hMN_M0W : M0W ≤ M_N := by
    have : (M0W : ℝ) ≤ M_N := by linarith [hh_M0W, hhN, hMN_ge_2N]
    exact_mod_cast this
  have hD_logMN : (D : ℝ) ≤ (Real.log (M_N : ℝ)) ^ A :=
    hDL.trans (Real.rpow_le_rpow hlogh (Real.log_le_log hh0 (by linarith)) (by linarith))
  have hlogMN_le : Real.log (M_N : ℝ) ≤ 2 * Real.log N := by
    have h1 : Real.log (M_N : ℝ) ≤ Real.log (3 * N) := Real.log_le_log (by linarith) hMN_le_3N
    rw [Real.log_mul (by norm_num) hN0.ne'] at h1
    have h2 : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hcorr_L0_nn : 0 ≤ KcSPC.corr M_u L_m 0 := by
    unfold KcSPC.corr; exact Finset.sum_nonneg fun _ _ => by simp only [add_zero]; exact mul_self_nonneg _
  have hcorr_L0 : KcSPC.corr M_u L_m 0 ≤ 6 * CW * (N / (Nat.totient D : ℝ)) * Real.log N := by
    have h1 : KcSPC.corr M_u L_m 0 ≤ ∑ m ∈ (Finset.Icc 1 M_N).filter (fun m => m % D = r_m % D), (KcSPC.w m) ^ 2 := by
      unfold KcSPC.corr
      have hrew : ∑ u ∈ Finset.range (M_u + 1), L_m u * L_m (u + 0) =
          ∑ u ∈ (Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u), (KcSPC.w (u * D + r_m)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by simp only [add_zero, L_m]; split_ifs <;> ring
      rw [hrew]
      have hinj : Set.InjOn (fun u => u * D + r_m)
          ↑((Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u)) := by
        intro u1 _ u2 _ heq
        have : u1 * D = u2 * D := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) this
      have himg : ((Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u)).image
          (fun u => u * D + r_m) ⊆ (Finset.Icc 1 M_N).filter (fun m => m % D = r_m % D) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
        have huc := (Finset.mem_filter.mp hu).2
        have hle : u * D + r_m ≤ M_N :=
          le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right D huc.2) r_m) (le_max_left _ _)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have : 1 * D ≤ u * D := Nat.mul_le_mul_right D huc.1; omega, hle⟩, ?_⟩
        rw [Nat.mul_add_mod_self_right]
      calc _ = ∑ m ∈ ((Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u)).image
              (fun u => u * D + r_m), (KcSPC.w m) ^ 2 := by rw [Finset.sum_image hinj]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    have hW2 := hW_ap M_N D r_m hMN_M0W (by omega) hD_logMN hr_cop
    have hW2' : CW * ((M_N : ℝ) / (Nat.totient D : ℝ)) * Real.log (M_N : ℝ) ≤
        6 * CW * (N / (Nat.totient D : ℝ)) * Real.log N := by
      have hm1 : (M_N : ℝ) / (Nat.totient D : ℝ) ≤ 3 * (N / (Nat.totient D : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMN_le_3N hphi_pos.le
      have hlogMN0 : 0 ≤ Real.log (M_N : ℝ) := Real.log_nonneg (by linarith)
      have hm2 := mul_le_mul hm1 hlogMN_le hlogMN0 (by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hm2 hCW.le
      linarith
    linarith [h1, hW2, hW2']
  have hdiag_prod : KcSPC.corr H_D a_c 0 * KcSPC.corr M_u L_m 0 ≤
      48 * CW * CW * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h) +
      24 * CW * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N) := by
    have h1 := mul_le_mul hcorr_a0 hcorr_L0 hcorr_L0_nn (by positivity)
    linarith
  -- Step 3: Off-diagonal via `ap_pair_sieve_mul` + `energy_interval_gAP` + `S2_sq_sum` + weighted AM-GM
  have hMN_div_U0P : U0P ≤ M_N / D := by
    have h1 : (U0P : ℝ) * (D : ℝ) + (D : ℝ) ≤ (M_N : ℝ) := by
      have hU0D : 2 * (U0P : ℝ) * (D : ℝ) ≤ h :=
        (mul_le_mul_of_nonneg_left hDL (by positivity)).trans hU0_h
      have hU01 : (1 : ℝ) ≤ U0P := by exact_mod_cast (show 1 ≤ U0P by omega)
      nlinarith only [hU0D, hU01, hhN, hMN_ge_2N, hDpos, hN0]
    have h2 : (U0P : ℝ) * (D : ℝ) ≤ (M_N : ℝ) := by linarith
    have hnat : U0P * D ≤ M_N := by exact_mod_cast h2
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hnat
  have hD_sqrtMN : (D : ℝ) ≤ Real.sqrt (M_N : ℝ) :=
    hDL.trans (hLA_sqrt.trans (Real.sqrt_le_sqrt (by linarith)))
  have hL_off : ∀ k ∈ Finset.Icc 1 H_D,
      |KcSPC.corr M_u L_m k| ≤ 3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2 * KcSPC.S2 k := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkHD⟩
    have hnn : 0 ≤ KcSPC.corr M_u L_m k := by
      unfold KcSPC.corr
      refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ ?_
      · dsimp [L_m]; split_ifs <;> [exact KcSPC.sieve_w_nonneg _; exact le_rfl]
      · dsimp [L_m]; split_ifs <;> [exact KcSPC.sieve_w_nonneg _; exact le_rfl]
    rw [abs_of_nonneg hnn]
    have hle_ap : KcSPC.corr M_u L_m k ≤
        ∑ m ∈ (Finset.Icc 1 M_N).filter (fun m => m % D = r_m), KcSPC.w m * KcSPC.w (m + D * k) := by
      unfold KcSPC.corr
      have hpt : ∀ u ∈ Finset.range (M_u + 1),
          L_m u * L_m (u + k) ≤ if 1 ≤ u ∧ u ≤ M_u then KcSPC.w (u * D + r_m) * KcSPC.w ((u * D + r_m) + D * k) else 0 := by
        intro u _
        dsimp [L_m]
        split_ifs with h1 h2
        · have heq : (u + k) * D + r_m = (u * D + r_m) + D * k := by ring
          rw [heq]
        · rw [mul_zero]; exact mul_nonneg (KcSPC.sieve_w_nonneg _) (KcSPC.sieve_w_nonneg _)
        · simp
        · simp
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun u => u * D + r_m)
          ↑((Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u)) := by
        intro u1 _ u2 _ heq
        have : u1 * D = u2 * D := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) this
      have himg : ((Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u)).image
          (fun u => u * D + r_m) ⊆ (Finset.Icc 1 M_N).filter (fun m => m % D = r_m) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
        have huc := (Finset.mem_filter.mp hu).2
        have hle : u * D + r_m ≤ M_N :=
          le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right D huc.2) r_m) (le_max_left _ _)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have : 1 * D ≤ u * D := Nat.mul_le_mul_right D huc.1; omega, hle⟩, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      calc _ = ∑ m ∈ ((Finset.range (M_u + 1)).filter (fun u => 1 ≤ u ∧ u ≤ M_u)).image
              (fun u => u * D + r_m), KcSPC.w m * KcSPC.w (m + D * k) := by rw [Finset.sum_image hinj]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg
              (fun m _ _ => mul_nonneg (KcSPC.sieve_w_nonneg m) (KcSPC.sieve_w_nonneg (m + D * k)))
    have hDk_le : D * k ≤ M_N := by
      have h1 : D * k ≤ D * H_D := Nat.mul_le_mul_left D hkHD
      have h2 : D * H_D ≤ ⌊h⌋₊ := by rw [mul_comm]; exact Nat.div_mul_le_self ⌊h⌋₊ D
      have h3 : (⌊h⌋₊ : ℝ) ≤ (M_N : ℝ) := by linarith [hH_le_h, hhN, hMN_ge_2N]
      have h4 : ⌊h⌋₊ ≤ M_N := by exact_mod_cast h3
      omega
    have hsieve := hP_ap M_N D r_m k (by omega) h2D hr_lt hk1 hDk_le hMN_div_U0P hD_sqrtMN
    refine hle_ap.trans (hsieve.trans ?_)
    have hS2nn : 0 ≤ KcSPC.S2 k := by linarith [KcSPC.sieve_S2_one_le k]
    unfold KcSPC.kap
    have hdiv : (M_N : ℝ) / (D : ℝ) ≤ 3 * (N / (D : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMN_le_3N hDpos.le
    calc CP * ((M_N : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k
        ≤ CP * (3 * (N / (D : ℝ))) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by gcongr
      _ = 3 * CP * (N / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by ring
  set lam : ℝ := (z / (h / (D : ℝ))) / (KcSPC.kap D) ^ 2
  have hlam_pos : 0 < lam := by positivity
  have hpref_nn : 0 ≤ 3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2 := by positivity
  have hoff_sum : 2 * ∑ k ∈ Finset.Icc 1 H_D, |KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_m k| ≤
      3 * CP * (CE + CS) * ((N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z) := by
    have hpt : ∀ k ∈ Finset.Icc 1 H_D,
        2 * (|KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_m k|) ≤
          (3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2) *
            (lam * (KcSPC.corr H_D a_c k) ^ 2 + (KcSPC.S2 k) ^ 2 / lam) := by
      intro k hk
      have h1 := hL_off k hk
      have ham := amgm_weighted |KcSPC.corr H_D a_c k| (KcSPC.S2 k) lam hlam_pos
      rw [sq_abs] at ham
      calc 2 * (|KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_m k|)
          ≤ 2 * (|KcSPC.corr H_D a_c k| * (3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2 * KcSPC.S2 k)) := by
            have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (KcSPC.corr H_D a_c k)); linarith
        _ = (3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2) * (2 * |KcSPC.corr H_D a_c k| * KcSPC.S2 k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ham hpref_nn
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hE_bd := hE_ap h z D c x1 x2 hh_H0E hz hD2 hDL hpyD hc1 hcD hc_cop hx12 hx2
    have hS_bd := (hS2 H_D).trans (mul_le_mul_of_nonneg_left hHD_le hCS.le)
    have hT1 : lam * (CE * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2) =
        CE * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z := by
      dsimp [lam]; field_simp [hz0.ne', hh0.ne', hDpos.ne', hkap_pos.ne']
    have hT2 : (CS * (h / (D : ℝ))) / lam = CS * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z := by
      dsimp [lam]; field_simp [hz0.ne', hh0.ne', hDpos.ne', hkap_pos.ne']
    have hinner : lam * ∑ k ∈ Finset.Icc 1 H_D, (KcSPC.corr H_D a_c k) ^ 2 +
        (∑ k ∈ Finset.Icc 1 H_D, (KcSPC.S2 k) ^ 2) / lam ≤
        (CE + CS) * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z := by
      have i1 : lam * ∑ k ∈ Finset.Icc 1 H_D, (KcSPC.corr H_D a_c k) ^ 2 ≤
          lam * (CE * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2) :=
        mul_le_mul_of_nonneg_left hE_bd hlam_pos.le
      have i2 := div_le_div_of_nonneg_right hS_bd hlam_pos.le
      have hsum_T : CE * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z +
          CS * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z =
          (CE + CS) * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z := by ring
      linarith [i1, i2, hT1, hT2, hsum_T]
    calc (3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2) * _
        ≤ (3 * CP * (N / (D : ℝ)) * (KcSPC.kap D) ^ 2) *
            ((CE + CS) * (KcSPC.kap D) ^ 2 * (h / (D : ℝ)) ^ 2 / z) :=
          mul_le_mul_of_nonneg_left hinner hpref_nn
      _ = 3 * CP * (CE + CS) * ((N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z) := by ring
  have hT1_nn : 0 ≤ (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h := by positivity
  have hT2_nn : 0 ≤ (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N := by positivity
  have hT3_nn : 0 ≤ (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z := by positivity
  have hC1 : 48 * CW * CW ≤ C_tot := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 24 * CW ≤ C_tot := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : 3 * CP * (CE + CS) ≤ C_tot := le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_right hC1 hT1_nn
  have h2 := mul_le_mul_of_nonneg_right hC2 hT2_nn
  have h3 := mul_le_mul_of_nonneg_right hC3 hT3_nn
  linarith [hdiag_prod, hoff_sum, h1, h2, h3]

lemma coprime_r_minus_of_mem_GV {D c : ℕ} {b : ℤ} (hD : 0 < D) (hc : c ∈ GV D b (-1)) :
    Nat.Coprime ((Int.toNat (b % (D : ℤ)) + D - c) % D) D := by
  have : NeZero D := ⟨hD.ne'⟩
  rcases Finset.mem_filter.mp hc with ⟨hc_lt, _, hbc⟩
  rw [Finset.mem_range] at hc_lt
  rw [← ZMod.isUnit_iff_coprime]
  have hu := (coprime_natAbs_iff_isUnit (b + (-1 : ℤ) * (c : ℤ)) D).mp hbc
  have hrb_nn : 0 ≤ b % (D : ℤ) := Int.emod_nonneg b (by exact_mod_cast hD.ne')
  have hrb_eq : ((Int.toNat (b % (D : ℤ)) : ℕ) : ℤ) = b % (D : ℤ) := Int.toNat_of_nonneg hrb_nn
  have hcast : (((Int.toNat (b % (D : ℤ)) + D - c) % D : ℕ) : ZMod D) =
      ((b + (-1 : ℤ) * (c : ℤ) : ℤ) : ZMod D) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega : c ≤ Int.toNat (b % (D : ℤ)) + D)]
    push_cast
    rw [ZMod.natCast_self, add_zero]
    have hbm : ((b % (D : ℤ) : ℤ) : ZMod D) = (b : ZMod D) := ZMod.intCast_mod b D
    have hrbZ : ((Int.toNat (b % (D : ℤ)) : ℕ) : ZMod D) = (b : ZMod D) := by
      rw [← Int.cast_natCast, hrb_eq, hbm]
    rw [hrbZ]; ring
  rwa [hcast]

lemma coprime_r_plus_of_mem_GV {D c : ℕ} {b : ℤ} (hD : 0 < D) (hc : c ∈ GV D b 1) :
    Nat.Coprime ((Int.toNat (b % (D : ℤ)) + c) % D) D := by
  have : NeZero D := ⟨hD.ne'⟩
  rcases Finset.mem_filter.mp hc with ⟨hc_lt, _, hbc⟩
  rw [Finset.mem_range] at hc_lt
  rw [← ZMod.isUnit_iff_coprime]
  have hu := (coprime_natAbs_iff_isUnit (b + (1 : ℤ) * (c : ℤ)) D).mp hbc
  have hrb_nn : 0 ≤ b % (D : ℤ) := Int.emod_nonneg b (by exact_mod_cast hD.ne')
  have hrb_eq : ((Int.toNat (b % (D : ℤ)) : ℕ) : ℤ) = b % (D : ℤ) := Int.toNat_of_nonneg hrb_nn
  have hcast : (((Int.toNat (b % (D : ℤ)) + c) % D : ℕ) : ZMod D) =
      ((b + (1 : ℤ) * (c : ℤ) : ℤ) : ZMod D) := by
    rw [ZMod.natCast_mod]
    push_cast
    have hbm : ((b % (D : ℤ) : ℤ) : ZMod D) = (b : ZMod D) := ZMod.intCast_mod b D
    have hrbZ : ((Int.toNat (b % (D : ℤ)) : ℕ) : ZMod D) = (b : ZMod D) := by
      rw [← Int.cast_natCast, hrb_eq, hbm]
    rw [hrbZ]; ring
  rwa [hcast]

lemma mod_eq_toNat_emod_of_dvd_sub {n D : ℕ} {b : ℤ} (hD : 0 < D) (hdvd : (D : ℤ) ∣ (n : ℤ) - b) :
    n % D = Int.toNat (b % (D : ℤ)) := by
  have hrb_nn : 0 ≤ b % (D : ℤ) := Int.emod_nonneg b (by exact_mod_cast hD.ne')
  have h1 : ((n : ℤ) % (D : ℤ)) = b % (D : ℤ) := by
    rcases hdvd with ⟨k, hk⟩
    have hne : (n : ℤ) = b + (D : ℤ) * k := by linarith
    rw [hne, Int.add_mul_emod_self_left]
  have h2 : ((n % D : ℕ) : ℤ) = (n : ℤ) % (D : ℤ) := rfl
  have h3 : ((Int.toNat (b % (D : ℤ)) : ℕ) : ℤ) = b % (D : ℤ) := Int.toNat_of_nonneg hrb_nn
  omega

/-- Algebraic scaling of the single-class bound by `|GV D b sgn|^2 = (φ(D)^4 / D^2) * SD^2`. -/
lemma scale_GD_sq_bound (N h z : ℝ) (D : ℕ) (b sgn : ℤ) (C_core : ℝ)
    (hD : 0 < D) (hsgn : sgn = 1 ∨ sgn = -1) (hCcore : 0 < C_core)
    (hN0 : 0 < N) (hh0 : 0 < h) (hz0 : 0 < z) (hlogh : 1 ≤ Real.log h) (hlogN : 0 ≤ Real.log N) :
    ((GV D b sgn).card : ℝ) ^ 2 *
      (C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
        (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
        (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) ≤
    2 * C_core * (N / (D : ℝ)) * h ^ 2 * (SD_fn D b) ^ 2 *
      ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
  rw [GD_card_eq_formula hD b sgn hsgn]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr hD
  have hphi_le : (Nat.totient D : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
  set SD := SD_fn D b
  have hT1 : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
      ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h) ≤
      (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
    have heq : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h) =
        ((Nat.totient D : ℝ) / (D : ℝ)) *
          ((N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h)) := by
      field_simp [hDpos.ne', hphi_pos.ne', hh0.ne']
    rw [heq]
    have hrat : (Nat.totient D : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDpos).mpr hphi_le
    exact mul_le_of_le_one_left (by positivity) hrat
  have hT2 : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
      ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N) ≤
      (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
    have heq : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N) =
        (N / (D : ℝ)) * h * SD ^ 2 * (Nat.totient D : ℝ) * Real.log N := by
      unfold KcSPC.kap; field_simp [hDpos.ne', hphi_pos.ne']
    have hrhs : (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) =
        ((N / (D : ℝ)) * h * SD ^ 2 * (Nat.totient D : ℝ) * Real.log N) * Real.log h := by
      field_simp [hh0.ne']
    rw [heq, hrhs]
    exact le_mul_of_one_le_right (by positivity) hlogh
  have hT3 : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
      ((N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z) =
      (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * (1 / z) := by
    unfold KcSPC.kap; field_simp [hDpos.ne', hphi_pos.ne', hz0.ne']
  have hmul_dist : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
      (C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
        (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
        (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) =
      C_core * ((((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h) +
      (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N) +
      (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) := by ring
  rw [hmul_dist, hT3]
  have hnn : 0 ≤ (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * (1 / z) := by positivity
  have hsum : (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h) +
      (((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD) ^ 2 *
        ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N) +
      (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * (1 / z) ≤
      2 * ((N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z)) := by
    linarith [hT1, hT2, hnn]
  have hmul := mul_le_mul_of_nonneg_left hsum hCcore.le
  linarith

set_option maxHeartbeats 1200000 in
/-- Main theorem of `KcDeviationProgressionComparison`. -/
theorem main_theorem :
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
      ∀ D : ℕ, 0 < D → (D : ℝ) ≤ (Real.log h) ^ A →
      (∀ l : ℕ, Nat.Prime l → (l : ℝ) ≤ z → l ∣ D) →
      ∀ b : ℤ, Even b →
      ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
      let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => (D : ℤ) ∣ (n : ℤ) - b)
      let TS := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
      let TS' := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
         (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t D)
      let SD := (∏ l ∈ D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b), ((l : ℝ) / ((l : ℝ) - 1))) *
        (∏ l ∈ D.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b)), (1 - 1 / ((l : ℝ) - 1) ^ 2))
      (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2) ≤
        C * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧
      (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2) ≤
        C * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
  intro w A hA
  obtain ⟨C_core, H0_core, hCcore, hH0core, hcore⟩ := single_class_core A hA
  obtain ⟨CW_ap, M0W_ap, hCWap, hM0Wap, hW_ap⟩ := ap_sq_w_sum_coprime A hA
  obtain ⟨CW_full, hCWfull, hW_full⟩ := KcSPC.sq_w_sum
  set A_nat := Nat.ceil A
  have hev_H : ∀ᶠ h : ℝ in Filter.atTop,
      max (max H0_core (M0W_ap : ℝ)) 16 ≤ h ∧
      (Real.log h) ^ (3 * A_nat + 4) ≤ h ∧
      8 * (Real.log h) ^ A ≤ h := by
    have h1 := isLittleO_log_rpow_rpow_atTop (3 * A_nat + 4 : ℝ) (show (0 : ℝ) < 1 by norm_num)
    have h2 := isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h1.bound (show (0 : ℝ) < 1 by norm_num),
      h2.bound (show (0 : ℝ) < 1 / 8 by norm_num),
      Filter.eventually_ge_atTop (max (max H0_core (M0W_ap : ℝ)) 16)] with h hb1 hb2 hmax
    have hh16 : 16 ≤ h := le_trans (le_max_right _ _) hmax
    have hh0 : 0 < h := by linarith
    have hL0 : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _), Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _), Real.rpow_one] at hb1 hb2
    refine ⟨hmax, ?_, ?_⟩
    · rw [← Real.rpow_natCast]; push_cast; linarith
    · linarith
  obtain ⟨H0_r, hH0_r⟩ := Filter.eventually_atTop.mp hev_H
  set H0 := max H0_r 16
  have hH0_16 : 16 ≤ H0 := le_max_right _ _
  have hH0_pos : 0 < H0 := by linarith
  set D0 : ℝ := (Real.log H0) ^ A + 1
  have hD0_pos : 0 < D0 := by
    have : 0 ≤ Real.log H0 := Real.log_nonneg (by linarith)
    positivity
  set C_small : ℝ := 12 * CW_full * (Real.log H0 + D0) ^ 2 * H0 ^ 2 * D0
  set C_big : ℝ := 12 * CW_ap + 4 * C_core
  refine ⟨max C_small C_big, by positivity, ?_⟩
  intro N h z hh hhN hz D hD hDL hprimes b hb lo hi lc rc hlo hlohi hhi NS TS TS' SD
  have hSD_eq : SD = SD_fn D b := rfl
  have h2D : 2 ∣ D := hprimes 2 Nat.prime_two hz
  have hD2 : 2 ≤ D := Nat.le_of_dvd hD h2D
  have hSD_ge1 : 1 ≤ SD := hSD_eq ▸ SD_ge_one D b h2D hD hb
  have hh0 : 0 < h := by linarith
  have hN32 : 32 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hz0 : 0 < z := by linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr hD
  have hphi_ge1 : (1 : ℝ) ≤ Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr hD
  have hphi_le_D : (Nat.totient D : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
  have hlogh_ge1 : 1 ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le hh0]; linarith [Real.exp_one_lt_d9]
  have hlogN_ge1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]; linarith [Real.exp_one_lt_d9]
  have hw_eq : w = KcSPC.w := rfl
  have hRHS_pos : 0 ≤ (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
    have : 0 ≤ (Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z := by positivity
    positivity
  by_cases hsmall : h < H0
  · -- Small-h trivial bound
    have hD_le_D0 : (D : ℝ) ≤ D0 := by
      have h1 : (Real.log h) ^ A ≤ (Real.log H0) ^ A :=
        Real.rpow_le_rpow (by linarith) (Real.log_le_log hh0 hsmall.le) (by linarith)
      dsimp [D0]; linarith [hDL, h1]
    have hTS_card : (TS.card : ℝ) ≤ H0 := by
      have h1 : TS.card ≤ ⌊h⌋₊ := (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le hh0.le
      linarith [show (TS.card : ℝ) ≤ ⌊h⌋₊ by exact_mod_cast h1]
    have hM3N_bd : ∑ m ∈ Finset.Icc 1 (⌊2 * N⌋₊ + ⌊h⌋₊), (KcSPC.w m) ^ 2 ≤ 6 * CW_full * N * Real.log N := by
      set M3 := ⌊2 * N⌋₊ + ⌊h⌋₊
      have hM3_ge2 : 2 ≤ M3 := by have : 2 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith); omega
      have hM3_le : (M3 : ℝ) ≤ 3 * N := by
        dsimp [M3]; push_cast
        linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith), Nat.floor_le hh0.le]
      have hW := hW_full M3 hM3_ge2
      have hlogM3 : Real.log (M3 : ℝ) ≤ 2 * Real.log N := by
        have h1 : Real.log (M3 : ℝ) ≤ Real.log (3 * N) := Real.log_le_log (by exact_mod_cast (show 0 < M3 by omega)) hM3_le
        rw [Real.log_mul (by norm_num) hN0.ne'] at h1
        have h2 : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hlogM3_0 : 0 ≤ Real.log (M3 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M3 by omega))
      have h1 := mul_le_mul hM3_le hlogM3 hlogM3_0 (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hCWfull.le
      linarith
    have hsmall_gen : ∀ (f : ℕ → ℕ → ℕ),
        (∀ n ∈ NS, ∀ t ∈ TS, 1 ≤ f n t ∧ f n t ≤ ⌊2 * N⌋₊ + ⌊h⌋₊) →
        (∀ t ∈ TS, Set.InjOn (fun n => f n t) ↑NS) →
        ∑ n ∈ NS, ((∑ t ∈ TS, w t * w (f n t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (f n t)))) ^ 2 ≤
          C_small * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
      intro f hf_range hf_inj
      have hpt : ∀ n ∈ NS,
          ((∑ t ∈ TS, w t * w (f n t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (f n t)))) ^ 2 ≤
            (Real.log H0 + D0) ^ 2 * (TS.card : ℝ) * ∑ t ∈ TS, (KcSPC.w (f n t)) ^ 2 := by
        intro n _
        have hdiff_eq : (∑ t ∈ TS, w t * w (f n t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (f n t))) =
            ∑ t ∈ TS, (w t - if Nat.Coprime t D then (D : ℝ) / (Nat.totient D : ℝ) else 0) * KcSPC.w (f n t) := by
          have hfil : TS.filter (fun t => Nat.Coprime t D) = TS' := by
            ext t; simp only [TS, TS', Finset.mem_filter]; tauto
          have hts' : ((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (f n t)) =
              ∑ t ∈ TS, (if Nat.Coprime t D then (D : ℝ) / (Nat.totient D : ℝ) else 0) * w (f n t) := by
            rw [← hfil, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          rw [hts', ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by rw [hw_eq]; ring
        rw [hdiff_eq]
        have habs : |∑ t ∈ TS, (w t - if Nat.Coprime t D then (D : ℝ) / (Nat.totient D : ℝ) else 0) * KcSPC.w (f n t)| ≤
            (Real.log H0 + D0) * ∑ t ∈ TS, KcSPC.w (f n t) := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          rw [abs_mul, abs_of_nonneg (KcSPC.sieve_w_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (KcSPC.sieve_w_nonneg _)
          have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
          have hwt0 : 0 ≤ w t := KcSPC.sieve_w_nonneg t
          have hwt1 : w t ≤ Real.log H0 :=
            (KcSPC.sieve_w_le_log t).trans (Real.log_le_log (by exact_mod_cast htI.1)
              ((Nat.cast_le.mpr htI.2).trans ((Nat.floor_le hh0.le).trans hsmall.le)))
          have hkap0 : 0 ≤ (D : ℝ) / (Nat.totient D : ℝ) := div_nonneg hDpos.le hphi_pos.le
          have hkap1 : (D : ℝ) / (Nat.totient D : ℝ) ≤ D0 := (div_le_self hDpos.le hphi_ge1).trans hD_le_D0
          split_ifs
          · rw [abs_sub_le_iff]; constructor <;> linarith
          · rw [sub_zero, abs_of_nonneg hwt0]; linarith
        have hsq1 : (∑ t ∈ TS, (w t - if Nat.Coprime t D then (D : ℝ) / (Nat.totient D : ℝ) else 0) * KcSPC.w (f n t)) ^ 2 ≤
            (Real.log H0 + D0) ^ 2 * (∑ t ∈ TS, KcSPC.w (f n t)) ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hcs : (∑ t ∈ TS, KcSPC.w (f n t)) ^ 2 ≤ (TS.card : ℝ) * ∑ t ∈ TS, (KcSPC.w (f n t)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        calc _ ≤ (Real.log H0 + D0) ^ 2 * ((TS.card : ℝ) * ∑ t ∈ TS, (KcSPC.w (f n t)) ^ 2) :=
              hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
          _ = (Real.log H0 + D0) ^ 2 * (TS.card : ℝ) * ∑ t ∈ TS, (KcSPC.w (f n t)) ^ 2 := by ring
      calc _ ≤ ∑ n ∈ NS, ((Real.log H0 + D0) ^ 2 * (TS.card : ℝ) * ∑ t ∈ TS, (KcSPC.w (f n t)) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (Real.log H0 + D0) ^ 2 * (TS.card : ℝ) * ∑ t ∈ TS, ∑ n ∈ NS, (KcSPC.w (f n t)) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (Real.log H0 + D0) ^ 2 * (TS.card : ℝ) * ∑ _t ∈ TS, (6 * CW_full * N * Real.log N) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            have himg : NS.image (fun n => f n t) ⊆ Finset.Icc 1 (⌊2 * N⌋₊ + ⌊h⌋₊) := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
              exact Finset.mem_Icc.mpr (hf_range n hn t ht)
            calc ∑ n ∈ NS, (KcSPC.w (f n t)) ^ 2
                = ∑ m ∈ NS.image (fun n => f n t), (KcSPC.w m) ^ 2 :=
                    (Finset.sum_image (f := fun m => (KcSPC.w m) ^ 2) (hf_inj t ht)).symm
              _ ≤ ∑ m ∈ Finset.Icc 1 (⌊2 * N⌋₊ + ⌊h⌋₊), (KcSPC.w m) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
              _ ≤ 6 * CW_full * N * Real.log N := hM3N_bd
        _ = (Real.log H0 + D0) ^ 2 * (TS.card : ℝ) ^ 2 * (6 * CW_full * N * Real.log N) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (Real.log H0 + D0) ^ 2 * H0 ^ 2 * (6 * CW_full * N * Real.log N) := by
            have hcs2 : (TS.card : ℝ) ^ 2 ≤ H0 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTS_card 2
            gcongr
        _ ≤ C_small * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
            have hlb1 : N * Real.log N / D0 ≤ (N / (D : ℝ)) * h ^ 2 * SD ^ 2 *
                ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
              have h1 : (N / D0) * Real.log N ≤ (N / (D : ℝ)) * h * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h) := by
                have hND : N / D0 ≤ N / (D : ℝ) := div_le_div_of_nonneg_left hN0.le hDpos hD_le_D0
                have hfac1 : (1 : ℝ) ≤ h * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log h) := by
                  have hSD2 : (1 : ℝ) ≤ SD ^ 2 := one_le_pow₀ hSD_ge1
                  have h1' : (1 : ℝ) ≤ (Nat.totient D : ℝ) * Real.log h :=
                    one_le_mul_of_one_le_of_one_le hphi_ge1 hlogh_ge1
                  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hSD2) h1'
                calc (N / D0) * Real.log N
                    ≤ (N / (D : ℝ)) * Real.log N := mul_le_mul_of_nonneg_right hND (by linarith)
                  _ = (N / (D : ℝ)) * Real.log N * 1 := by ring
                  _ ≤ (N / (D : ℝ)) * Real.log N * (h * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log h)) :=
                      mul_le_mul_of_nonneg_left hfac1 (by positivity)
                  _ = (N / (D : ℝ)) * h * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h) := by ring
              have heq_main : (N / (D : ℝ)) * h * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h) =
                  (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
                field_simp [hh0.ne']
              have hadd_z : (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) ≤
                  (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
                have hnn : 0 ≤ (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * (1 / z) := by positivity
                linarith
              calc N * Real.log N / D0 = (N / D0) * Real.log N := by ring
                _ ≤ _ := h1.trans (heq_main.le.trans hadd_z)
            have hmul := mul_le_mul_of_nonneg_left hlb1 (show (0 : ℝ) ≤ C_small by positivity)
            have hsimp : C_small * (N * Real.log N / D0) = 2 * ((Real.log H0 + D0) ^ 2 * H0 ^ 2 * (6 * CW_full * N * Real.log N)) := by
              dsimp [C_small]; field_simp [hD0_pos.ne']; ring
            have hnn_term : 0 ≤ (Real.log H0 + D0) ^ 2 * H0 ^ 2 * (6 * CW_full * N * Real.log N) := by positivity
            linarith [hmul, hsimp, hnn_term]
    have hC_ge : C_small ≤ max C_small C_big := le_max_left _ _
    constructor
    · refine (hsmall_gen (fun n t => n - t) ?_ ?_).trans (by gcongr)
      · intro n hn t ht
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        have hHN : ⌊h⌋₊ ≤ ⌊N⌋₊ := Nat.floor_mono (by linarith)
        omega
      · intro t ht n1 hn1 n2 hn2 heq
        have hn1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1
        have hn2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1
        have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        have hHN : ⌊h⌋₊ ≤ ⌊N⌋₊ := Nat.floor_mono (by linarith)
        dsimp only at heq; omega
    · refine (hsmall_gen (fun n t => n + t) ?_ ?_).trans (by gcongr)
      · intro n hn t ht
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        omega
      · intro t _ n1 _ n2 _ heq; dsimp only at heq; omega
  · -- Large-h main proof (`H0 ≤ h`)
    push_neg at hsmall
    obtain ⟨hmax, hlog3A_h, h8LA_h⟩ := hH0_r h (le_trans (le_max_left _ _) hsmall)
    have hh_core : H0_core ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
    have hh_M0W : (M0W_ap : ℝ) ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
    have h8D_le_h : 8 * (D : ℝ) ≤ h := by linarith [hDL, h8LA_h]
    have h8D_le_H : 8 * D ≤ ⌊h⌋₊ + 1 := by
      have h1 : (8 * D : ℝ) < (⌊h⌋₊ : ℝ) + 1 := by push_cast; linarith [Nat.lt_floor_add_one h]
      exact_mod_cast h1.le
    have hD_le_H : 4 * D ≤ ⌊h⌋₊ := by omega
    have hHN : 2 * ⌊h⌋₊ ≤ ⌊N⌋₊ + 1 := by
      have h1 : (2 * ⌊h⌋₊ : ℝ) < (⌊N⌋₊ : ℝ) + 1 := by
        push_cast; linarith [Nat.floor_le hh0.le, Nat.lt_floor_add_one N]
      exact_mod_cast h1.le
    have hpyD : primorial ⌊z⌋₊ ∣ D := by
      unfold primorial
      refine Finset.prod_primes_dvd D
        (fun p hp => Nat.prime_iff.mp (Finset.mem_filter.mp hp).2) ?_
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_lt, hpp⟩
      have hple : p ≤ ⌊z⌋₊ := by rw [Finset.mem_range] at hp_lt; omega
      exact hprimes p hpp ((Nat.cast_le.mpr hple).trans (Nat.floor_le hz0.le))
    obtain ⟨x1, x2, hx12, hx2, hiff⟩ := KcSPC.interval_Ioc ⌊h⌋₊ lo hi lc rc hlo
    have hTS_iff : ∀ t, t ∈ TS ↔ (x1 < t ∧ t ≤ x2) := fun t => by simp only [TS, Finset.mem_filter]; exact hiff t
    have hTS'_iff : ∀ t, t ∈ TS' ↔ ((x1 < t ∧ t ≤ x2) ∧ Nat.Coprime t D) := fun t => by
      simp only [TS', Finset.mem_filter]; rw [← and_assoc, hiff t]
    set r_b := Int.toNat (b % (D : ℤ))
    have hrb_lt : r_b < D := by
      have h1 : b % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos b (by exact_mod_cast hD)
      have h2 : 0 ≤ b % (D : ℤ) := Int.emod_nonneg b (by exact_mod_cast hD.ne')
      dsimp [r_b]; omega
    have hNS_mod : ∀ n ∈ NS, n % D = r_b := fun n hn =>
      mod_eq_toNat_emod_of_dvd_sub hD (Finset.mem_filter.mp hn).2
    have hH_D_pos : 1 ≤ ⌊h⌋₊ / D := Nat.div_pos (by omega) hD
    set H_D := ⌊h⌋₊ / D
    -- Step A: Bound `S_div(n)` (terms with `¬ Coprime t D`) uniformly for both signs
    have hdiv_bound : ∀ (f : ℕ → ℕ → ℕ),
        (∀ n ∈ NS, ∀ p ∈ D.primeFactors, D < f n p ∧ f n p ≤ ⌊2 * N⌋₊ + ⌊h⌋₊) →
        (∀ p ∈ D.primeFactors, ∃ r_p < D, ∀ n ∈ NS, f n p % D = r_p) →
        (∀ p ∈ D.primeFactors, Set.InjOn (fun n => f n p) ↑NS) →
        ∑ n ∈ NS, (∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (f n t)) ^ 2 ≤
          6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
      intro f hf_gt hf_mod hf_inj
      have hsum_eq : ∀ n ∈ NS,
          ∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (f n t) =
            ∑ p ∈ D.primeFactors, if p ∈ TS then KcSPC.w p * KcSPC.w (f n p) else 0 := by
        intro n _
        have h1 : ∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (f n t) =
            ∑ t ∈ (TS.filter (fun t => ¬ Nat.Coprime t D)).filter Nat.Prime, KcSPC.w t * KcSPC.w (f n t) := by
          symm; apply Finset.sum_filter_of_ne
          intro t _ hne; by_contra hnp; simp [w, KcSPC.w, hnp] at hne
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hpTS, hnc⟩, hpp⟩
          refine ⟨⟨hpp, ?_, hD.ne'⟩, hpTS⟩
          by_contra hnd; exact hnc (hpp.coprime_iff_not_dvd.mpr hnd)
        · rintro ⟨⟨hpp, hpd, _⟩, hpTS⟩
          exact ⟨⟨hpTS, fun hc => absurd (Nat.le_of_dvd one_pos (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd))
            (not_le.mpr hpp.one_lt)⟩, hpp⟩
      set M3 := ⌊2 * N⌋₊ + ⌊h⌋₊
      have hM3_ge_2N : 2 * N ≤ (M3 : ℝ) := by
        have h1 : 2 * N < (⌊2 * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * N)
        have h2 : 1 ≤ ⌊h⌋₊ := by omega
        dsimp [M3]; push_cast; linarith [show (1 : ℝ) ≤ ⌊h⌋₊ by exact_mod_cast h2]
      have hM3_le_3N : (M3 : ℝ) ≤ 3 * N := by
        dsimp [M3]; push_cast
        linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith), Nat.floor_le hh0.le]
      have hM3_M0W : M0W_ap ≤ M3 := by
        have : (M0W_ap : ℝ) ≤ M3 := by linarith [hh_M0W, hhN, hM3_ge_2N]
        exact_mod_cast this
      have hD_logM3 : (D : ℝ) ≤ (Real.log (M3 : ℝ)) ^ A :=
        hDL.trans (Real.rpow_le_rpow (by linarith) (Real.log_le_log hh0 (by linarith)) (by linarith))
      have hlogM3_le : Real.log (M3 : ℝ) ≤ 2 * Real.log N := by
        have h1 : Real.log (M3 : ℝ) ≤ Real.log (3 * N) := Real.log_le_log (by linarith) hM3_le_3N
        rw [Real.log_mul (by norm_num) hN0.ne'] at h1
        have h2 : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hper_p : ∀ p ∈ D.primeFactors,
          ∑ n ∈ NS, (if p ∈ TS then KcSPC.w p * KcSPC.w (f n p) else 0) ^ 2 ≤
            (Real.log (D : ℝ)) ^ 2 * (6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N) := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpD : p ≤ D := Nat.le_of_mem_primeFactors hp
        have hwp_le : (KcSPC.w p) ^ 2 ≤ (Real.log (D : ℝ)) ^ 2 := by
          have h1 : KcSPC.w p ≤ Real.log (D : ℝ) :=
            (KcSPC.sieve_w_le_log p).trans (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpD))
          exact pow_le_pow_left₀ (KcSPC.sieve_w_nonneg p) h1 2
        obtain ⟨r_p, hrp_lt, hrp_eq⟩ := hf_mod p hp
        have hsum_f : ∑ n ∈ NS, (KcSPC.w (f n p)) ^ 2 ≤ 6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N := by
          by_cases hcop : Nat.Coprime r_p D
          · have himg : NS.image (fun n => f n p) ⊆ (Finset.Icc 1 M3).filter (fun m => m % D = r_p % D) := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
              have hgt := hf_gt n hn p hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hgt.2⟩, ?_⟩
              rw [hrp_eq n hn, Nat.mod_eq_of_lt hrp_lt]
            have hW := hW_ap M3 D r_p hM3_M0W hD hD_logM3 hcop
            have hW' : CW_ap * ((M3 : ℝ) / (Nat.totient D : ℝ)) * Real.log (M3 : ℝ) ≤
                6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N := by
              have hm1 : (M3 : ℝ) / (Nat.totient D : ℝ) ≤ 3 * (N / (Nat.totient D : ℝ)) := by
                rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hM3_le_3N hphi_pos.le
              have hlogM3_0 : 0 ≤ Real.log (M3 : ℝ) := Real.log_nonneg (by linarith)
              have hm2 := mul_le_mul hm1 hlogM3_le hlogM3_0 (by positivity)
              have hm3 := mul_le_mul_of_nonneg_left hm2 hCWap.le
              linarith
            calc ∑ n ∈ NS, (KcSPC.w (f n p)) ^ 2
                = ∑ m ∈ NS.image (fun n => f n p), (KcSPC.w m) ^ 2 :=
                    (Finset.sum_image (f := fun m => (KcSPC.w m) ^ 2) (hf_inj p hp)).symm
              _ ≤ ∑ m ∈ (Finset.Icc 1 M3).filter (fun m => m % D = r_p % D), (KcSPC.w m) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
              _ ≤ _ := hW.trans hW'
          · have h0 : ∀ n ∈ NS, (KcSPC.w (f n p)) ^ 2 = 0 := by
              intro n hn
              have hnc : ¬ Nat.Coprime (f n p) D := fun hc =>
                hcop (coprime_of_mod_eq_coprime (by rw [Nat.mod_eq_of_lt hrp_lt, hrp_eq n hn]) hc)
              rw [w_eq_zero_of_not_coprime_of_gt hD (hf_gt n hn p hp).1 hnc, zero_pow (by norm_num)]
            rw [Finset.sum_eq_zero h0]; positivity
        by_cases hpTS : p ∈ TS
        · simp only [hpTS, ↓reduceIte, mul_pow, ← Finset.mul_sum]
          exact mul_le_mul hwp_le hsum_f (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        · simp only [hpTS, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
          exact mul_nonneg (sq_nonneg _) (by positivity)
      have hcard_le : (D.primeFactors.card : ℝ) ≤ (D : ℝ) := by
        have h1 : D.primeFactors ⊆ Finset.Icc 1 D := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_mem_primeFactors hp⟩
        exact_mod_cast (Finset.card_le_card h1).trans (by simp)
      calc ∑ n ∈ NS, (∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (f n t)) ^ 2
          = ∑ n ∈ NS, (∑ p ∈ D.primeFactors, if p ∈ TS then KcSPC.w p * KcSPC.w (f n p) else 0) ^ 2 :=
            Finset.sum_congr rfl fun n hn => by rw [hsum_eq n hn]
        _ ≤ ∑ n ∈ NS, ((D.primeFactors.card : ℝ) * ∑ p ∈ D.primeFactors,
              (if p ∈ TS then KcSPC.w p * KcSPC.w (f n p) else 0) ^ 2) :=
            Finset.sum_le_sum fun _ _ => sq_sum_le_card_mul_sum_sq
        _ = (D.primeFactors.card : ℝ) * ∑ p ∈ D.primeFactors, ∑ n ∈ NS,
              (if p ∈ TS then KcSPC.w p * KcSPC.w (f n p) else 0) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (D.primeFactors.card : ℝ) * ∑ _p ∈ D.primeFactors,
              ((Real.log (D : ℝ)) ^ 2 * (6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_p) (Nat.cast_nonneg _)
        _ = (D.primeFactors.card : ℝ) ^ 2 * (Real.log (D : ℝ)) ^ 2 *
              (6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (D : ℝ) ^ 2 * (Real.log h) ^ 2 * (6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N) := by
            have hlogD : Real.log (D : ℝ) ≤ Real.log h := Real.log_le_log hDpos (by linarith [h8D_le_h])
            have hlogD0 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
            have hc2 : (D.primeFactors.card : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
            have hl2 : (Real.log (D : ℝ)) ^ 2 ≤ (Real.log h) ^ 2 := pow_le_pow_left₀ hlogD0 hlogD 2
            gcongr
        _ ≤ 6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
            have hD3 : (D : ℝ) ^ 3 * (Real.log h) ^ 2 ≤ h := by
              have hLA : (Real.log h) ^ A ≤ (Real.log h) ^ A_nat := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlogh_ge1 (Nat.le_ceil A)
              have hD_le : (D : ℝ) ≤ (Real.log h) ^ A_nat := hDL.trans hLA
              have h1 := pow_le_pow_left₀ hDpos.le hD_le 3
              rw [← pow_mul, mul_comm A_nat 3] at h1
              have h2 : (D : ℝ) ^ 3 * (Real.log h) ^ 2 ≤ (Real.log h) ^ (3 * A_nat + 2) := by
                rw [pow_add]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              exact h2.trans ((pow_le_pow_right₀ hlogh_ge1 (by omega)).trans hlog3A_h)
            have hinv : N / (Nat.totient D : ℝ) ≤ (N / (D : ℝ)) * (D : ℝ) := by
              rw [div_mul_cancel₀ _ hDpos.ne']; exact div_le_self hN0.le hphi_ge1
            have hstep1 : (D : ℝ) ^ 2 * (Real.log h) ^ 2 * (6 * CW_ap * (N / (Nat.totient D : ℝ)) * Real.log N) ≤
                6 * CW_ap * (N / (D : ℝ)) * h * Real.log N := by
              calc _ ≤ (D : ℝ) ^ 2 * (Real.log h) ^ 2 * (6 * CW_ap * ((N / (D : ℝ)) * (D : ℝ)) * Real.log N) := by gcongr
                _ = 6 * CW_ap * (N / (D : ℝ)) * ((D : ℝ) ^ 3 * (Real.log h) ^ 2) * Real.log N := by ring
                _ ≤ 6 * CW_ap * (N / (D : ℝ)) * h * Real.log N := by gcongr
            refine hstep1.trans ?_
            have hrhs : 6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) =
                (6 * CW_ap * (N / (D : ℝ)) * h * Real.log N) * (SD ^ 2 * (Nat.totient D : ℝ) * Real.log h) := by
              field_simp [hh0.ne']
            rw [hrhs]
            have hfac1 : (1 : ℝ) ≤ SD ^ 2 * (Nat.totient D : ℝ) * Real.log h := by
              have hSD2 : (1 : ℝ) ≤ SD ^ 2 := one_le_pow₀ hSD_ge1
              have h1' : (1 : ℝ) ≤ (Nat.totient D : ℝ) * Real.log h :=
                one_le_mul_of_one_le_of_one_le hphi_ge1 hlogh_ge1
              rw [mul_assoc]
              exact one_le_mul_of_one_le_of_one_le hSD2 h1'
            exact le_mul_of_one_le_right (by positivity) hfac1
    -- Step B: Common rewrite of `S_cop(n)` by `c ∈ GV D b sgn`
    have hcop_decomp : ∀ (sgn : ℤ) (f : ℕ → ℕ → ℕ),
        (∀ n ∈ NS, ∀ t ∈ TS', D < f n t) →
        (∀ n ∈ NS, ∀ t ∈ TS', Nat.Coprime (f n t) D ↔ Nat.Coprime (b + sgn * ((t % D : ℕ) : ℤ)).natAbs D) →
        ∀ n ∈ NS,
          (∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (f n t)) -
            (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (f n t))) =
          ∑ c ∈ GV D b sgn, ∑ j ∈ Finset.range (H_D + 1),
            (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (f n (c + j * D)) := by
      intro sgn f hf_gt hf_cop n hn
      have hfil_eq : TS.filter (fun t => Nat.Coprime t D) = TS' := by
        ext t; simp only [TS, TS', Finset.mem_filter]; tauto
      rw [hfil_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hcomb : ∑ t ∈ TS', (w t * w (f n t) - ((D : ℝ) / (Nat.totient D : ℝ)) * w (f n t)) =
          ∑ t ∈ TS'.filter (fun t => t % D ∈ GV D b sgn), (KcSPC.w t - KcSPC.kap D) * KcSPC.w (f n t) := by
        have hrew : ∀ t ∈ TS', w t * w (f n t) - ((D : ℝ) / (Nat.totient D : ℝ)) * w (f n t) =
            (KcSPC.w t - KcSPC.kap D) * KcSPC.w (f n t) := by
          intro t _; unfold KcSPC.kap; rw [hw_eq]; ring
        rw [Finset.sum_congr rfl hrew]
        symm
        apply Finset.sum_filter_of_ne
        intro t ht hne
        have hwf : KcSPC.w (f n t) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
        have hcop_f : Nat.Coprime (f n t) D := by
          by_contra hnc; exact hwf (w_eq_zero_of_not_coprime_of_gt hD (hf_gt n hn t ht) hnc)
        have hcop_t : Nat.Coprime t D := ((hTS'_iff t).mp ht).2
        simp only [GV, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt t hD, ?_, (hf_cop n hn t ht).mp hcop_f⟩
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
        exact hcop_t.symm.gcd_eq_one
      rw [hcomb]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => t % D) (t := GV D b sgn)
        (fun t ht => (Finset.mem_filter.mp ht).2)]
      refine Finset.sum_congr rfl fun c hc => ?_
      rcases Finset.mem_filter.mp hc with ⟨hc_lt, hc_cop, _⟩
      rw [Finset.mem_range] at hc_lt
      have hc1 : 1 ≤ c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        subst hc0
        rw [Nat.coprime_zero_left] at hc_cop
        omega
      have hpt_j : ∀ j ∈ Finset.range (H_D + 1),
          (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (f n (c + j * D)) =
          if x1 < c + j * D ∧ c + j * D ≤ x2 then
            (KcSPC.w (c + j * D) - KcSPC.kap D) * KcSPC.w (f n (c + j * D))
          else 0 := by
        intro j _
        unfold gAP
        by_cases h1 : 1 ≤ c + j * D ∧ c + j * D ≤ x1
        · rw [if_pos h1, if_pos (show 1 ≤ c + j * D ∧ c + j * D ≤ x2 by omega),
            if_neg (by omega), sub_self, zero_mul]
        · rw [if_neg h1]
          by_cases h2 : 1 ≤ c + j * D ∧ c + j * D ≤ x2
          · rw [if_pos h2, if_pos (by omega), sub_zero]
          · rw [if_neg h2, if_neg (by omega), sub_self, zero_mul]
      rw [Finset.sum_congr rfl hpt_j, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun j _ => c + j * D) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hx12_j⟩
        simp only [Finset.mem_filter, hTS'_iff]
        have hmod : (c + j * D) % D = c := by rw [add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
        refine ⟨⟨⟨hx12_j, coprime_of_mod_eq_coprime (by rw [hmod, Nat.mod_eq_of_lt hc_lt]) hc_cop⟩, ?_⟩, hmod⟩
        rwa [hmod]
      · intro j1 _ j2 _ heq
        have : j1 * D = j2 * D := by omega
        exact Nat.eq_of_mul_eq_mul_right hD this
      · intro t ht
        simp only [Finset.mem_filter, hTS'_iff] at ht
        rcases ht with ⟨⟨⟨htx, _⟩, _⟩, htmod⟩
        have hdm : D * (t / D) + t % D = t := Nat.div_add_mod t D
        rw [htmod] at hdm
        have hteq : c + (t / D) * D = t := by rw [add_comm, mul_comm]; exact hdm
        refine ⟨t / D, ?_, hteq⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, by rwa [hteq]⟩
        have : t / D ≤ ⌊h⌋₊ / D := Nat.div_le_div_right (le_trans htx.2 hx2)
        omega
      · intro _ _; rfl
    -- Step C: Minus sign and Plus sign!
    have hCbig_le : C_big ≤ max C_small C_big := le_max_right _ _
    constructor
    · -- MINUS SIGN (`n - t`)
      have hsplit_n : ∀ n ∈ NS,
          ((∑ t ∈ TS, w t * w (n - t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2 ≤
          2 * (∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (n - t)) ^ 2 +
          2 * ((∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (n - t)) -
                (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2 := by
        intro n _
        have hpart := (Finset.sum_filter_add_sum_filter_not TS (fun t => Nat.Coprime t D)
          (f := fun t => w t * w (n - t))).symm
        rw [hpart, add_sub_right_comm, add_comm]
        exact sq_add_le_two_sq _ _
      have hSdiv : ∑ n ∈ NS, (∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (n - t)) ^ 2 ≤
          6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
        refine hdiv_bound (fun n t => n - t) ?_ ?_ ?_
        · intro n hn p hp
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hpD : p ≤ D := Nat.le_of_mem_primeFactors hp
          omega
        · intro p hp
          refine ⟨(r_b + D - p % D) % D, Nat.mod_lt _ hD, fun n hn => ?_⟩
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hpD : p ≤ D := Nat.le_of_mem_primeFactors hp
          have hnm : n % D = r_b := hNS_mod n hn
          have : NeZero D := ⟨hD.ne'⟩
          have hzeq : ((n - p : ℕ) : ZMod D) = (((r_b + D - p % D) % D : ℕ) : ZMod D) := by
            rw [Nat.cast_sub (by omega : p ≤ n), ZMod.natCast_mod,
              Nat.cast_sub (by have := Nat.mod_lt p hD; omega : p % D ≤ r_b + D)]
            push_cast
            rw [ZMod.natCast_self, add_zero, ← ZMod.natCast_mod n D, hnm, ZMod.natCast_mod p D]
          have hv := congrArg ZMod.val hzeq
          rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hD)] at hv
        · intro p hp n1 hn1 n2 hn2 heq
          have hn1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1
          have hn2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1
          have hpD : p ≤ D := Nat.le_of_mem_primeFactors hp
          dsimp only at heq; omega
      have hScop : ∑ n ∈ NS, ((∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (n - t)) -
            (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2 ≤
          2 * C_core * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 *
            ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
        have hrew := hcop_decomp (-1) (fun n t => n - t)
          (fun n hn t ht => by
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
            omega)
          (fun n hn t ht => by
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
            have : NeZero D := ⟨hD.ne'⟩
            rw [← ZMod.isUnit_iff_coprime, coprime_natAbs_iff_isUnit]
            have hzeq : ((n - t : ℕ) : ZMod D) = ((b + (-1 : ℤ) * ((t % D : ℕ) : ℤ) : ℤ) : ZMod D) := by
              rw [Nat.cast_sub (by omega : t ≤ n)]
              push_cast
              have hdvd := (Finset.mem_filter.mp hn).2
              have hnb : (((n : ℤ) - b : ℤ) : ZMod D) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr hdvd
              simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hnb
              rw [hnb]; ring
            rw [hzeq])
        have hper_c : ∀ c ∈ GV D b (-1),
            ∑ n ∈ NS, (∑ j ∈ Finset.range (H_D + 1),
              (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n - (c + j * D))) ^ 2 ≤
            C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
              (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
              (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hc_lt, hc_cop, _⟩
          rw [Finset.mem_range] at hc_lt
          have hc1 : 1 ≤ c := by
            by_contra h0
            have hc0 : c = 0 := by omega
            subst hc0
            rw [Nat.coprime_zero_left] at hc_cop
            omega
          set r_m := (r_b + D - c) % D
          have hrm_lt : r_m < D := Nat.mod_lt _ hD
          have hrm_cop : Nat.Coprime r_m D := coprime_r_minus_of_mem_GV hD hc
          set carry : ℕ := if c ≤ r_b then 0 else 1
          set M_u : ℕ := ⌊2 * N⌋₊ / D + 1
          have hMu_ge : H_D ≤ M_u := by
            have : ⌊h⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
            exact le_trans (Nat.div_le_div_right this) (Nat.le_succ _)
          have hMu_3N : ((M_u * D + r_m : ℕ) : ℝ) ≤ 3 * N := by
            have h1 : (⌊2 * N⌋₊ / D) * D ≤ ⌊2 * N⌋₊ := Nat.div_mul_le_self _ _
            have h2 : M_u * D + r_m ≤ ⌊2 * N⌋₊ + 2 * D := by dsimp [M_u]; rw [add_mul, one_mul]; omega
            have h3 : ((M_u * D + r_m : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) + 2 * (D : ℝ) := by exact_mod_cast h2
            linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith), h8D_le_h, hhN]
          set a_c : ℕ → ℝ := fun j => gAP D c x2 j - gAP D c x1 j
          set L_m : ℕ → ℝ := fun u => if 1 ≤ u ∧ u ≤ M_u then KcSPC.w (u * D + r_m) else 0
          set Q_set := NS.image (fun n => n / D - carry)
          have hq_inj : Set.InjOn (fun n => n / D - carry) ↑NS := by
            intro n1 hn1 n2 hn2 heq
            have hn1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1
            have hn2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1
            have hq1_ge : 2 ≤ n1 / D := by
              have : 2 * D ≤ n1 := by omega
              exact (Nat.le_div_iff_mul_le hD).mpr this
            have hq2_ge : 2 ≤ n2 / D := by
              have : 2 * D ≤ n2 := by omega
              exact (Nat.le_div_iff_mul_le hD).mpr this
            have hdiv_eq : n1 / D = n2 / D := by dsimp only [carry] at heq; split_ifs at heq <;> omega
            have e1 := Nat.div_add_mod n1 D
            have e2 := Nat.div_add_mod n2 D
            rw [hNS_mod n1 hn1, hdiv_eq] at e1; rw [hNS_mod n2 hn2] at e2; omega
          have hsum_reindex : ∑ n ∈ NS, (∑ j ∈ Finset.range (H_D + 1), a_c j * KcSPC.w (n - (c + j * D))) ^ 2 =
              ∑ u ∈ Q_set, (∑ j ∈ Finset.range (H_D + 1), a_c j * L_m (u - j)) ^ 2 := by
            rw [Finset.sum_image hq_inj]
            refine Finset.sum_congr rfl fun n hn => ?_
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_le : j ≤ H_D := by have := Finset.mem_range.mp hj; omega
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have hqn_ge : H_D + 2 ≤ n / D := by
              have h1 : (H_D + 2) * D ≤ ⌊h⌋₊ + 2 * D := by
                have := Nat.div_mul_le_self ⌊h⌋₊ D; dsimp [H_D]; rw [add_mul]; omega
              have h2 : (H_D + 2) * D ≤ n := by omega
              exact (Nat.le_div_iff_mul_le hD).mpr h2
            have hqn_le : n / D ≤ ⌊2 * N⌋₊ / D := Nat.div_le_div_right hnI.2
            have hu_cond : 1 ≤ n / D - carry - j ∧ n / D - carry - j ≤ M_u := by dsimp [carry, M_u]; split_ifs <;> omega
            dsimp [L_m]
            rw [if_pos hu_cond]
            congr 2
            have e1 : D * (n / D) + r_b = n := by have := Nat.div_add_mod n D; rw [hNS_mod n hn] at this; exact this
            by_cases hcr : c ≤ r_b
            · have hcarry0 : carry = 0 := by dsimp [carry]; rw [if_pos hcr]
              have hrm_eq : r_m = r_b - c := by
                dsimp [r_m]
                have h1 : r_b + D - c = (r_b - c) + D := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hcarry0, Nat.sub_zero, hrm_eq]
              have h1 : (n / D - j) * D + j * D = D * (n / D) := by
                rw [← add_mul, Nat.sub_add_cancel (by omega : j ≤ n / D), mul_comm]
              omega
            · have hcarry1 : carry = 1 := by dsimp [carry]; rw [if_neg hcr]
              have hrm_eq : r_m = r_b + D - c := by dsimp [r_m]; exact Nat.mod_eq_of_lt (by omega)
              rw [hcarry1, hrm_eq]
              have h1 : (n / D - 1 - j) * D + D + j * D = D * (n / D) := by
                have h1a : (n / D - 1 - j) * D + (1 + j) * D = (n / D) * D := by
                  rw [← add_mul, Nat.sub_sub, Nat.sub_add_cancel (by omega : 1 + j ≤ n / D)]
                rw [add_mul, one_mul] at h1a
                rw [mul_comm (n / D) D] at h1a
                omega
              omega
          rw [hsum_reindex]
          have hq := KcSPC.quad_le_minus H_D M_u a_c L_m Q_set
            (fun j hj => by dsimp [a_c]; rw [gAP_eq_zero_of_gt D c x2 j hD (lt_of_le_of_lt (Nat.div_le_div_right hx2) hj),
              gAP_eq_zero_of_gt D c x1 j hD (lt_of_le_of_lt (Nat.div_le_div_right (le_trans hx12 hx2)) hj), sub_self])
            (by simp [L_m])
            (fun u hu => by dsimp [L_m]; rw [if_neg (by omega)])
            (fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
              have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
              have hqn_ge : H_D + 2 ≤ n / D := by
                have h1 : (H_D + 2) * D ≤ ⌊h⌋₊ + 2 * D := by
                  have := Nat.div_mul_le_self ⌊h⌋₊ D; dsimp [H_D]; rw [add_mul]; omega
                exact (Nat.le_div_iff_mul_le hD).mpr (by omega)
              have hqn_le : n / D ≤ ⌊2 * N⌋₊ / D := Nat.div_le_div_right hnI.2
              dsimp [carry, M_u]; split_ifs <;> omega)
          exact hq.trans (hcore N h z D c r_m hh_core hhN hz hD2 h2D hDL hpyD hc1 hc_lt hc_cop hrm_lt hrm_cop x1 x2 M_u hx12 hx2 hMu_ge hMu_3N)
        calc ∑ n ∈ NS, ((∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (n - t)) -
                (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2
            = ∑ n ∈ NS, (∑ c ∈ GV D b (-1), ∑ j ∈ Finset.range (H_D + 1),
                (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n - (c + j * D))) ^ 2 :=
              Finset.sum_congr rfl fun n hn => by rw [hrew n hn]
          _ ≤ ∑ n ∈ NS, (((GV D b (-1)).card : ℝ) * ∑ c ∈ GV D b (-1),
                (∑ j ∈ Finset.range (H_D + 1), (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n - (c + j * D))) ^ 2) :=
              Finset.sum_le_sum fun _ _ => sq_sum_le_card_mul_sum_sq
          _ = ((GV D b (-1)).card : ℝ) * ∑ c ∈ GV D b (-1), ∑ n ∈ NS,
                (∑ j ∈ Finset.range (H_D + 1), (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n - (c + j * D))) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ ((GV D b (-1)).card : ℝ) * ∑ _c ∈ GV D b (-1),
                (C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
                  (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
                  (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_c) (Nat.cast_nonneg _)
          _ = ((GV D b (-1)).card : ℝ) ^ 2 *
                (C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
                  (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
                  (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * C_core * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 *
                ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) :=
              scale_GD_sq_bound N h z D b (-1) C_core hD (Or.inr rfl) hCcore hN0 hh0 hz0 hlogh_ge1 (by linarith)
      have hcomb_m : ∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2 ≤
          C_big * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
        refine (Finset.sum_le_sum hsplit_n).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hadd_z : (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) ≤
            (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
          have : 0 ≤ (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * (1 / z) := by positivity
          linarith
        have hSdiv' : 2 * (6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h)) ≤
            12 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
          have := mul_le_mul_of_nonneg_left hadd_z (show (0 : ℝ) ≤ 12 * CW_ap by positivity)
          linarith
        dsimp [C_big]
        linarith [hSdiv, hSdiv', hScop]
      exact hcomb_m.trans (by gcongr)
    · -- PLUS SIGN (`n + t`)
      have hsplit_n : ∀ n ∈ NS,
          ((∑ t ∈ TS, w t * w (n + t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2 ≤
          2 * (∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (n + t)) ^ 2 +
          2 * ((∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (n + t)) -
                (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2 := by
        intro n _
        have hpart := (Finset.sum_filter_add_sum_filter_not TS (fun t => Nat.Coprime t D)
          (f := fun t => w t * w (n + t))).symm
        rw [hpart, add_sub_right_comm, add_comm]
        exact sq_add_le_two_sq _ _
      have hSdiv : ∑ n ∈ NS, (∑ t ∈ TS.filter (fun t => ¬ Nat.Coprime t D), w t * w (n + t)) ^ 2 ≤
          6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) := by
        refine hdiv_bound (fun n t => n + t) ?_ ?_ ?_
        · intro n hn p hp
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hpD : p ≤ D := Nat.le_of_mem_primeFactors hp
          omega
        · intro p hp
          refine ⟨(r_b + p) % D, Nat.mod_lt _ hD, fun n hn => ?_⟩
          calc (n + p) % D = (n % D + p % D) % D := Nat.add_mod n p D
            _ = (r_b % D + p % D) % D := by rw [hNS_mod n hn, Nat.mod_eq_of_lt hrb_lt]
            _ = (r_b + p) % D := (Nat.add_mod r_b p D).symm
        · intro _ _ n1 _ n2 _ heq; dsimp only at heq; omega
      have hScop : ∑ n ∈ NS, ((∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (n + t)) -
            (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2 ≤
          2 * C_core * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 *
            ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
        have hrew := hcop_decomp 1 (fun n t => n + t)
          (fun n hn t _ => by
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            omega)
          (fun n hn t _ => by
            have : NeZero D := ⟨hD.ne'⟩
            rw [← ZMod.isUnit_iff_coprime, coprime_natAbs_iff_isUnit]
            have hzeq : ((n + t : ℕ) : ZMod D) = ((b + (1 : ℤ) * ((t % D : ℕ) : ℤ) : ℤ) : ZMod D) := by
              push_cast
              have hdvd := (Finset.mem_filter.mp hn).2
              have hnb : (((n : ℤ) - b : ℤ) : ZMod D) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr hdvd
              simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hnb
              rw [hnb]; ring
            rw [hzeq])
        have hper_c : ∀ c ∈ GV D b 1,
            ∑ n ∈ NS, (∑ j ∈ Finset.range (H_D + 1),
              (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n + (c + j * D))) ^ 2 ≤
            C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
              (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
              (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hc_lt, hc_cop, _⟩
          rw [Finset.mem_range] at hc_lt
          have hc1 : 1 ≤ c := by
            by_contra h0
            have hc0 : c = 0 := by omega
            subst hc0
            rw [Nat.coprime_zero_left] at hc_cop
            omega
          set r_p := (r_b + c) % D
          have hrp_lt : r_p < D := Nat.mod_lt _ hD
          have hrp_cop : Nat.Coprime r_p D := coprime_r_plus_of_mem_GV hD hc
          set carry_p : ℕ := (r_b + c) / D
          have hcarry_le : carry_p ≤ 1 := by
            dsimp [carry_p]
            have : r_b + c < 2 * D := by omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr (by omega))
          set M_u : ℕ := (⌊2 * N⌋₊ + ⌊h⌋₊) / D + 2
          have hMu_ge : H_D ≤ M_u := by
            have : ⌊h⌋₊ ≤ ⌊2 * N⌋₊ + ⌊h⌋₊ := Nat.le_add_left _ _
            exact le_trans (Nat.div_le_div_right this) (by omega)
          have hMu_3N : ((M_u * D + r_p : ℕ) : ℝ) ≤ 3 * N := by
            have h1 : ((⌊2 * N⌋₊ + ⌊h⌋₊) / D) * D ≤ ⌊2 * N⌋₊ + ⌊h⌋₊ := Nat.div_mul_le_self _ _
            have h2 : M_u * D + r_p ≤ ⌊2 * N⌋₊ + ⌊h⌋₊ + 3 * D := by dsimp [M_u]; rw [add_mul]; omega
            have h3 : ((M_u * D + r_p : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) + (⌊h⌋₊ : ℝ) + 3 * (D : ℝ) := by exact_mod_cast h2
            linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith), Nat.floor_le hh0.le, h8D_le_h, hhN]
          set a_c : ℕ → ℝ := fun j => gAP D c x2 j - gAP D c x1 j
          set L_p : ℕ → ℝ := fun u => if H_D < u ∧ u ≤ M_u then KcSPC.w (u * D + r_p) else 0
          set L_p_full : ℕ → ℝ := fun u => if 1 ≤ u ∧ u ≤ M_u then KcSPC.w (u * D + r_p) else 0
          set Q_set := NS.image (fun n => n / D + carry_p)
          have hq_inj : Set.InjOn (fun n => n / D + carry_p) ↑NS := by
            intro n1 hn1 n2 hn2 heq
            have hdiv_eq : n1 / D = n2 / D := Nat.add_right_cancel heq
            have e1 := Nat.div_add_mod n1 D
            have e2 := Nat.div_add_mod n2 D
            rw [hNS_mod n1 hn1, hdiv_eq] at e1; rw [hNS_mod n2 hn2] at e2; omega
          have hsum_reindex : ∑ n ∈ NS, (∑ j ∈ Finset.range (H_D + 1), a_c j * KcSPC.w (n + (c + j * D))) ^ 2 =
              ∑ u ∈ Q_set, (∑ j ∈ Finset.range (H_D + 1), a_c j * L_p (u + j)) ^ 2 := by
            rw [Finset.sum_image hq_inj]
            refine Finset.sum_congr rfl fun n hn => ?_
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_le : j ≤ H_D := by have := Finset.mem_range.mp hj; omega
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have hqn_gt : H_D + 1 ≤ n / D := by
              have h1 : (H_D + 1) * D ≤ ⌊h⌋₊ + D := by
                have := Nat.div_mul_le_self ⌊h⌋₊ D; dsimp [H_D]; rw [add_mul, one_mul]; omega
              exact (Nat.le_div_iff_mul_le hD).mpr (by omega)
            have hsum_le : n / D + carry_p + j ≤ M_u := by
              have h1 : (n / D) * D ≤ ⌊2 * N⌋₊ := le_trans (Nat.div_mul_le_self n D) hnI.2
              have h2 : j * D ≤ ⌊h⌋₊ := le_trans (Nat.mul_le_mul_right D hj_le) (Nat.div_mul_le_self ⌊h⌋₊ D)
              have h3 : (n / D + j) * D ≤ ⌊2 * N⌋₊ + ⌊h⌋₊ := by rw [add_mul]; omega
              have h4 : n / D + j ≤ (⌊2 * N⌋₊ + ⌊h⌋₊) / D := (Nat.le_div_iff_mul_le hD).mpr h3
              dsimp [M_u]; omega
            have hgt_hd : H_D < n / D + carry_p + j :=
              lt_of_lt_of_le (Nat.lt_of_succ_le hqn_gt) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            dsimp [L_p]
            rw [if_pos ⟨hgt_hd, hsum_le⟩]
            congr 2
            have e1 : D * (n / D) + r_b = n := by have := Nat.div_add_mod n D; rw [hNS_mod n hn] at this; exact this
            have e2 : D * carry_p + r_p = r_b + c := Nat.div_add_mod (r_b + c) D
            calc n + (c + j * D)
                = D * (n / D) + (r_b + c) + j * D := by omega
              _ = D * (n / D) + (D * carry_p + r_p) + j * D := by rw [e2]
              _ = (n / D + carry_p + j) * D + r_p := by ring
          rw [hsum_reindex]
          have hq := KcSPC.quad_le_plus H_D M_u a_c L_p Q_set
            (fun j hj => by dsimp [a_c]; rw [gAP_eq_zero_of_gt D c x2 j hD (lt_of_le_of_lt (Nat.div_le_div_right hx2) hj),
              gAP_eq_zero_of_gt D c x1 j hD (lt_of_le_of_lt (Nat.div_le_div_right (le_trans hx12 hx2)) hj), sub_self])
            (fun u hu => by dsimp [L_p]; rw [if_neg (by omega)])
            (fun u hu => by dsimp [L_p]; rw [if_neg (by omega)])
            (fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
              have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
              have h1 : (n / D) * D ≤ ⌊2 * N⌋₊ := le_trans (Nat.div_mul_le_self n D) hnI.2
              have h2 : H_D * D ≤ ⌊h⌋₊ := Nat.div_mul_le_self ⌊h⌋₊ D
              have h3 : (n / D + H_D) * D ≤ ⌊2 * N⌋₊ + ⌊h⌋₊ := by rw [add_mul]; omega
              have h4 : n / D + H_D ≤ (⌊2 * N⌋₊ + ⌊h⌋₊) / D := (Nat.le_div_iff_mul_le hD).mpr h3
              dsimp [M_u]; omega)
          have hLp_nn : ∀ u, 0 ≤ L_p u := fun u => by dsimp [L_p]; split_ifs <;> [exact KcSPC.sieve_w_nonneg _; exact le_rfl]
          have hLp_le : ∀ u, L_p u ≤ L_p_full u := fun u => by
            dsimp [L_p, L_p_full]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 ⟨by omega, h1.2⟩
            · exact KcSPC.sieve_w_nonneg _
            · exact le_rfl
          have hq_full : KcSPC.corr H_D a_c 0 * KcSPC.corr M_u L_p 0 +
                2 * ∑ k ∈ Finset.Icc 1 H_D, |KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_p k| ≤
              KcSPC.corr H_D a_c 0 * KcSPC.corr M_u L_p_full 0 +
                2 * ∑ k ∈ Finset.Icc 1 H_D, |KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_p_full k| := by
            have ha0_nn : 0 ≤ KcSPC.corr H_D a_c 0 :=
              Finset.sum_nonneg fun _ _ => by simp only [add_zero]; exact mul_self_nonneg _
            have hL0_le : KcSPC.corr M_u L_p 0 ≤ KcSPC.corr M_u L_p_full 0 :=
              Finset.sum_le_sum fun u _ => mul_le_mul (hLp_le u) (hLp_le (u + 0)) (hLp_nn (u + 0)) (le_trans (hLp_nn u) (hLp_le u))
            have hoff_le : ∑ k ∈ Finset.Icc 1 H_D, |KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_p k| ≤
                ∑ k ∈ Finset.Icc 1 H_D, |KcSPC.corr H_D a_c k| * |KcSPC.corr M_u L_p_full k| :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (corr_le_of_nonneg_le M_u L_p L_p_full hLp_nn hLp_le k) (abs_nonneg _)
            have hd_le := mul_le_mul_of_nonneg_left hL0_le ha0_nn
            linarith
          exact (hq.trans hq_full).trans
            (hcore N h z D c r_p hh_core hhN hz hD2 h2D hDL hpyD hc1 hc_lt hc_cop hrp_lt hrp_cop x1 x2 M_u hx12 hx2 hMu_ge hMu_3N)
        calc ∑ n ∈ NS, ((∑ t ∈ TS.filter (fun t => Nat.Coprime t D), w t * w (n + t)) -
                (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2
            = ∑ n ∈ NS, (∑ c ∈ GV D b 1, ∑ j ∈ Finset.range (H_D + 1),
                (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n + (c + j * D))) ^ 2 :=
              Finset.sum_congr rfl fun n hn => by rw [hrew n hn]
          _ ≤ ∑ n ∈ NS, (((GV D b 1).card : ℝ) * ∑ c ∈ GV D b 1,
                (∑ j ∈ Finset.range (H_D + 1), (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n + (c + j * D))) ^ 2) :=
              Finset.sum_le_sum fun _ _ => sq_sum_le_card_mul_sum_sq
          _ = ((GV D b 1).card : ℝ) * ∑ c ∈ GV D b 1, ∑ n ∈ NS,
                (∑ j ∈ Finset.range (H_D + 1), (gAP D c x2 j - gAP D c x1 j) * KcSPC.w (n + (c + j * D))) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ ((GV D b 1).card : ℝ) * ∑ _c ∈ GV D b 1,
                (C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
                  (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
                  (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_c) (Nat.cast_nonneg _)
          _ = ((GV D b 1).card : ℝ) ^ 2 *
                (C_core * ((N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * Real.log N * Real.log h +
                  (N / (Nat.totient D : ℝ)) * (h / (Nat.totient D : ℝ)) * KcSPC.kap D * Real.log N +
                  (N / (D : ℝ)) * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 2 / z)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * C_core * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 *
                ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) :=
              scale_GD_sq_bound N h z D b 1 C_core hD (Or.inl rfl) hCcore hN0 hh0 hz0 hlogh_ge1 (by linarith)
      have hcomb_p : ∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (((D : ℝ) / (Nat.totient D : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2 ≤
          C_big * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
        refine (Finset.sum_le_sum hsplit_n).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hadd_z : (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h) ≤
            (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
          have : 0 ≤ (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * (1 / z) := by positivity
          linarith
        have hSdiv' : 2 * (6 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h)) ≤
            12 * CW_ap * (N / (D : ℝ)) * h ^ 2 * SD ^ 2 * ((Nat.totient D : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
          have := mul_le_mul_of_nonneg_left hadd_z (show (0 : ℝ) ≤ 12 * CW_ap by positivity)
          linarith
        dsimp [C_big]
        linarith [hSdiv, hSdiv', hScop]
      exact hcomb_p.trans (by gcongr)

end KcProgComp
