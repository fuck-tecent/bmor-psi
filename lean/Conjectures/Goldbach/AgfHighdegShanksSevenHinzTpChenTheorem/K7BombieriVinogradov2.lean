import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BombieriVinogradov1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 2: Type I and Type II Cutoff Reductions

This module establishes:
1. `typeI_embBox_bv_error`: unified Bombieri-Vinogradov congruence estimate for any primary-divisor
   Type-I sum `kTypeISum M f z = ∑_{m ∈ kDivisors z, nrm m ≤ M} f m` on any 3D embedding box
   `embBox L U`, via positive embedding rescaling (`card_embBox_cong_approx`) and Mobius coprimality
   inversion (`kMu_coprime_indicator_real`, `sum_kDivisors_kMu_div_nrm`).
2. `sum_abs_pwt_sub_wt_embBox_le`: prime-power weight discrepancy bound
   `∑_{k ∈ embBox L U} |pwt k - wt k| ≤ 2 * kBallConst * √Y * (log Y)^2` on any thin 3D box
   (`0 < L v`, `U v < 2 * L v`) via `spanI_injOn_embBox` and `CMGold.proper_power_of_pwt_ne_wt`.
3. `sum_kPrimeAnnulus_log_div_nrm_le`: arbitrary log-power-saving Chebyshev bound on thin primary
   prime annuli `V < nrm q ≤ V_hi` via `kTheta_error`.
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: Unified Type-I Bombieri-Vinogradov congruence error on `embBox L U` -/

/-- General Type-I divisor sum `∑_{m ∈ kDivisors z, nrm m ≤ M} f m`. -/
def kTypeISum (M : ℕ) (f : 𝓞 K7 → ℝ) (z : 𝓞 K7) : ℝ :=
  ∑ m ∈ (kDivisors z).filter (fun m => CMGold.nrm m ≤ M), f m

private lemma sum_filter_embBox_kTypeISum {L U : InfinitePlace K7 → ℝ}
    (hL : ∀ v, 0 < L v) (P : 𝓞 K7 → Prop) [DecidablePred P] (M : ℕ) (f : 𝓞 K7 → ℝ) :
    ∑ z ∈ (embBox L U).filter P, kTypeISum M f z =
      ∑ m ∈ kPrimaryBall M,
        f m * (((embBox L U).filter (fun z => P z ∧ m ∣ z)).card : ℝ) := by
  have hrw : ∀ z ∈ (embBox L U).filter P,
      kTypeISum M f z = ∑ m ∈ kPrimaryBall M, if m ∣ z then f m else 0 := by
    intro z hz
    have hz0 : z ≠ 0 := embBox_ne_zero hL (Finset.mem_filter.1 hz).1
    unfold kTypeISum
    rw [← Finset.sum_filter]
    have hset : (kDivisors z).filter (fun m => CMGold.nrm m ≤ M) =
        (kPrimaryBall M).filter (fun m => m ∣ z) := by
      ext m
      simp only [Finset.mem_filter, mem_kDivisors, mem_kPrimaryBall]
      exact ⟨fun ⟨⟨_, hpm, hmz⟩, hmM⟩ => ⟨⟨hpm, hmM⟩, hmz⟩,
        fun ⟨⟨hpm, hmM⟩, hmz⟩ => ⟨⟨hz0, hpm, hmz⟩, hmM⟩⟩
    rw [hset]
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_filter_embBox_dvd_eq_rescaled {L U : InfinitePlace K7 → ℝ}
    (P : 𝓞 K7 → Prop) [DecidablePred P] {m : 𝓞 K7} (hm : IsPrimary m) :
    ((embBox L U).filter (fun z => P z ∧ m ∣ z)).card =
      ((embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v)).filter
        (fun k => P (m * k))).card := by
  have hm_pos : ∀ v, 0 < realVal m v := realVal_pos_of_isPrimary hm
  have hm0 : m ≠ 0 := isPrimary_ne_zero hm
  symm
  refine Finset.card_bij (fun k _ => m * k) ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.1 hk with ⟨hkB, hPmk⟩
    rw [mem_embBox] at hkB
    refine Finset.mem_filter.2 ⟨mem_embBox.2 fun v => ?_, hPmk, dvd_mul_right m k⟩
    have hv := hkB v
    have h1 := (div_le_iff₀ (hm_pos v)).mp hv.1
    have h2 := (le_div_iff₀ (hm_pos v)).mp hv.2
    rw [realVal_mul]
    exact ⟨by linarith, by linarith⟩
  · intro k1 _ k2 _ heq
    exact mul_left_cancel₀ hm0 heq
  · intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hzB, hPz, hmz⟩
    rw [mem_embBox] at hzB
    refine ⟨kDiv z m, Finset.mem_filter.2 ⟨mem_embBox.2 fun v => ?_, ?_⟩, mul_kDiv hmz⟩
    · have hv := hzB v
      have hmul : realVal m v * realVal (kDiv z m) v = realVal z v := by
        rw [← realVal_mul, mul_kDiv hmz]
      exact ⟨(div_le_iff₀ (hm_pos v)).mpr (by linarith),
        (le_div_iff₀ (hm_pos v)).mpr (by linarith)⟩
    · rwa [mul_kDiv hmz]

private lemma card_coprime_embBox_approx {L U : InfinitePlace K7 → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hLU : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v - L v ≤ S)
    {d : 𝓞 K7} (hd : IsPrimary d) :
    |(((embBox L U).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ) -
        (∏ v : InfinitePlace K7, (U v - L v)) / (7 * (CMGold.nrm d : ℝ))| ≤
      ((kTau d : ℝ) / (kPhi d : ℝ)) * (500 * (1 + 1 / cmin7 ^ 2)) * (1 + S ^ 2) := by
  have hd0 : d ≠ 0 := isPrimary_ne_zero hd
  have hphi_pos : (0 : ℝ) < (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd0
  let C0 : ℝ := 500 * (1 + 1 / cmin7 ^ 2)
  have hC0_pos : 0 < C0 := by dsimp [C0]; have := cmin7_pos; positivity
  let V_box : ℝ := ∏ v : InfinitePlace K7, (U v - L v)
  have hmob : (((embBox L U).filter (fun k => IsCoprime k d)).card : ℝ) =
      ∑ e ∈ kDivisors d,
        (kMu e : ℝ) * (((embBox L U).filter (fun k => e ∣ k)).card : ℝ) := by
    have h1 : (((embBox L U).filter (fun k => IsCoprime k d)).card : ℝ) =
        ∑ k ∈ embBox L U, (if IsCoprime k d then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have h2 : ∀ k ∈ embBox L U,
        (if IsCoprime k d then (1 : ℝ) else 0) =
          ∑ e ∈ kDivisors d, if e ∣ k then (kMu e : ℝ) else 0 := fun k hk =>
      kMu_coprime_indicator_real (embBox_ne_zero (fun v => (hLU v).1) hk) hd0
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_id :
      (1 / (kPhi d : ℝ)) *
          ∑ e ∈ kDivisors d, (kMu e : ℝ) * (V_box / (7 * (CMGold.nrm e : ℝ))) =
        V_box / (7 * (CMGold.nrm d : ℝ)) := by
    have hpull : ∑ e ∈ kDivisors d, (kMu e : ℝ) * (V_box / (7 * (CMGold.nrm e : ℝ))) =
        (V_box / 7) * ∑ e ∈ kDivisors d, (kMu e : ℝ) / (CMGold.nrm e : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hpull, sum_kDivisors_kMu_div_nrm hd0]
    field_simp [hphi_pos.ne']
  have hdiff :
      (((embBox L U).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ) -
          V_box / (7 * (CMGold.nrm d : ℝ)) =
        (1 / (kPhi d : ℝ)) *
          ∑ e ∈ kDivisors d, (kMu e : ℝ) *
            ((((embBox L U).filter (fun k => e ∣ k)).card : ℝ) -
              V_box / (7 * (CMGold.nrm e : ℝ))) := by
    rw [hmob, div_eq_inv_mul, ← one_div, ← hmain_id, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.2 hphi_pos)]
  have hLU_w : ∀ v, L v ≤ U v ∧ U v - L v ≤ S := fun v => ⟨(hLU v).2.1, (hLU v).2.2⟩
  have hsum_le :
      |∑ e ∈ kDivisors d, (kMu e : ℝ) *
          ((((embBox L U).filter (fun k => e ∣ k)).card : ℝ) -
            V_box / (7 * (CMGold.nrm e : ℝ)))| ≤
        (kTau d : ℝ) * (C0 * (1 + S ^ 2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e ∈ kDivisors d,
          |(kMu e : ℝ) * ((((embBox L U).filter (fun k => e ∣ k)).card : ℝ) -
            V_box / (7 * (CMGold.nrm e : ℝ)))|
        ≤ ∑ _e ∈ kDivisors d, C0 * (1 + S ^ 2) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hpe : IsPrimary e := (mem_kDivisors.1 he).2.1
          have he0 : e ≠ 0 := isPrimary_ne_zero hpe
          have hne_ge1 : (1 : ℝ) ≤ (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) :=
            Real.one_le_rpow (by exact_mod_cast (nrm_pos_iff e).2 he0) (by norm_num)
          have hsub0 : ((embBox L U).filter (fun k => e ∣ k)) =
              ((embBox L U).filter (fun k => e ∣ k - 0)) := by
            ext k; simp
          have hcong := card_embBox_cong_approx hS hLU_w hpe 0
          rw [← hsub0] at hcong
          have hdiv_le : S ^ 2 / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) ≤ S ^ 2 :=
            div_le_self (sq_nonneg S) hne_ge1
          have herr_e : |(((embBox L U).filter (fun k => e ∣ k)).card : ℝ) -
              V_box / (7 * (CMGold.nrm e : ℝ))| ≤ C0 * (1 + S ^ 2) :=
            hcong.trans (mul_le_mul_of_nonneg_left (by linarith only [hdiv_le]) hC0_pos.le)
          rw [abs_mul]
          calc |(kMu e : ℝ)| * |(((embBox L U).filter (fun k => e ∣ k)).card : ℝ) -
                V_box / (7 * (CMGold.nrm e : ℝ))|
              ≤ 1 * (C0 * (1 + S ^ 2)) :=
                mul_le_mul (kMu_abs_le_one e) herr_e (abs_nonneg _) zero_le_one
            _ = C0 * (1 + S ^ 2) := one_mul _
      _ = (kTau d : ℝ) * (C0 * (1 + S ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, kTau]
  calc (1 / (kPhi d : ℝ)) *
        |∑ e ∈ kDivisors d, (kMu e : ℝ) *
          ((((embBox L U).filter (fun k => e ∣ k)).card : ℝ) -
            V_box / (7 * (CMGold.nrm e : ℝ)))|
      ≤ (1 / (kPhi d : ℝ)) * ((kTau d : ℝ) * (C0 * (1 + S ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((kTau d : ℝ) / (kPhi d : ℝ)) * C0 * (1 + S ^ 2) := by ring

set_option maxHeartbeats 800000 in
/-- Unified Bombieri-Vinogradov congruence estimate for any primary-divisor Type-I sum
`kTypeISum M f` on any 3D embedding box `embBox L U` (`0 < L v`, `U v - L v ≤ S`). -/
theorem typeI_embBox_bv_error :
    ∃ C : ℝ, 0 < C ∧
    ∀ {L U : InfinitePlace K7 → ℝ} {S : ℝ}, 0 ≤ S →
      (∀ v, 0 < L v ∧ L v ≤ U v ∧ U v - L v ≤ S) →
      ∀ (M Q : ℕ), 1 ≤ Q →
      ∀ (f : 𝓞 K7 → ℝ) (Bf : ℝ), 0 ≤ Bf → (∀ m ∈ kPrimaryBall M, |f m| ≤ Bf) →
      ∀ (w : 𝓞 K7),
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(∑ z ∈ (embBox L U).filter (fun z => d ∣ w - z), kTypeISum M f z) -
            ((1 : ℝ) / (kPhi d : ℝ)) *
              ∑ z ∈ (embBox L U).filter (fun z => IsCoprime z d), kTypeISum M f z| ≤
          C * Bf * ((Q : ℝ) * (M : ℝ) +
            S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) +
            ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
  have hcmin := cmin7_pos
  have hkb := kBallConst_pos
  let C0 : ℝ := 500 * (1 + 1 / cmin7 ^ 2)
  let C1 : ℝ := C0 * (1 + 1 / cmin7 ^ 2)
  let C_tot : ℝ := C1 * (9 * kBallConst ^ 2 + 3 * kBallConst * (2 * kBallConst) ^ 4 + 1)
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro L U S hS hLU M Q hQ f Bf hBf hf w
  have hL_pos : ∀ v, 0 < L v := fun v => (hLU v).1
  let V_box : ℝ := ∏ v : InfinitePlace K7, (U v - L v)
  have hper_dm : ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
      ∀ m ∈ kPrimaryBall M,
        |f m * (((embBox L U).filter (fun z => d ∣ w - z ∧ m ∣ z)).card : ℝ) -
          ((1 : ℝ) / (kPhi d : ℝ)) *
            (f m * (((embBox L U).filter (fun z => IsCoprime z d ∧ m ∣ z)).card : ℝ))| ≤
        Bf * C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
            (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
          ((kTau d : ℝ) / (kPhi d : ℝ)) *
            (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by
    intro d hd m hm
    rcases Finset.mem_filter.1 hd with ⟨hdB, hcop_wd⟩
    have hpd : IsPrimary d := (mem_kPrimaryBall.1 hdB).1
    have hpm : IsPrimary m := (mem_kPrimaryBall.1 hm).1
    have hm_pos : ∀ v, 0 < realVal m v := realVal_pos_of_isPrimary hpm
    have hm0 : m ≠ 0 := isPrimary_ne_zero hpm
    have hnm_pos : (0 : ℝ) < (CMGold.nrm m : ℝ) := by exact_mod_cast (nrm_pos_iff m).2 hm0
    let Lm : InfinitePlace K7 → ℝ := fun v => L v / realVal m v
    let Um : InfinitePlace K7 → ℝ := fun v => U v / realVal m v
    let Sm : ℝ := (S / cmin7) / (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ))
    have hSm_nn : 0 ≤ Sm := by dsimp [Sm]; positivity
    have hLUm : ∀ v, 0 < Lm v ∧ Lm v ≤ Um v ∧ Um v - Lm v ≤ Sm := by
      intro v
      have hsub : Um v - Lm v = (U v - L v) / realVal m v := by
        dsimp [Lm, Um]; ring
      refine ⟨div_pos (hL_pos v) (hm_pos v), ?_, ?_⟩
      · have : 0 ≤ Um v - Lm v := by
          rw [hsub]; exact div_nonneg (sub_nonneg.2 (hLU v).2.1) (hm_pos v).le
        linarith
      · rw [hsub]
        have hmv_lo := (realVal_bounds_of_isPrimary hpm v).1
        calc (U v - L v) / realVal m v
            ≤ S / (cmin7 * (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ))) :=
              div_le_div₀ hS (hLU v).2.2 (by positivity) hmv_lo
          _ = Sm := by dsimp [Sm]; rw [div_div]
    have hSm_sq : Sm ^ 2 = (1 / cmin7 ^ 2) * (S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) := by
      dsimp [Sm]
      rw [div_pow, div_pow, ← Real.rpow_natCast ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ))) 2,
        ← Real.rpow_mul hnm_pos.le]
      norm_num; ring
    have hvol_m : ∏ v : InfinitePlace K7, (Um v - Lm v) = V_box / (CMGold.nrm m : ℝ) := by
      have hsub : ∀ v, Um v - Lm v = (U v - L v) / realVal m v := fun v => by
        dsimp [Lm, Um]; ring
      simp_rw [hsub, Finset.prod_div_distrib, prod_realVal_of_pos hm_pos]
      rfl
    rw [card_filter_embBox_dvd_eq_rescaled (fun z => d ∣ w - z) hpm,
      card_filter_embBox_dvd_eq_rescaled (fun z => IsCoprime z d) hpm]
    have hrw_lhs :
        f m * (((embBox Lm Um).filter (fun k => d ∣ w - m * k)).card : ℝ) -
          ((1 : ℝ) / (kPhi d : ℝ)) *
            (f m * (((embBox Lm Um).filter (fun k => IsCoprime (m * k) d)).card : ℝ)) =
        f m * ((((embBox Lm Um).filter (fun k => d ∣ w - m * k)).card : ℝ) -
          (((embBox Lm Um).filter (fun k => IsCoprime (m * k) d)).card : ℝ) / (kPhi d : ℝ)) := by
      ring
    rw [hrw_lhs, abs_mul]
    by_cases hcop_md : IsCoprime m d
    · obtain ⟨r0, hr0⟩ := exists_cong_inv_of_isCoprime hcop_md w
      have hfilt1 : (embBox Lm Um).filter (fun k => d ∣ w - m * k) =
          (embBox Lm Um).filter (fun k => d ∣ k - r0) := by
        ext k
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hk, h1⟩ => ⟨hk, (hr0 k).1 ?_⟩, fun ⟨hk, h2⟩ => ⟨hk, ?_⟩⟩
        · have hneg := dvd_neg.2 h1
          simpa only [neg_sub] using hneg
        · have hneg := dvd_neg.2 ((hr0 k).2 h2)
          simpa only [neg_sub] using hneg
      have hfilt2 : (embBox Lm Um).filter (fun k => IsCoprime (m * k) d) =
          (embBox Lm Um).filter (fun k => IsCoprime k d) := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hk, h1⟩ => ⟨hk, h1.of_mul_left_right⟩,
          fun ⟨hk, h2⟩ => ⟨hk, hcop_md.mul_left h2⟩⟩
      rw [hfilt1, hfilt2]
      have hcong1 := card_embBox_cong_approx hSm_nn
        (fun v => ⟨(hLUm v).2.1, (hLUm v).2.2⟩) hpd r0
      have hcop2 := card_coprime_embBox_approx hSm_nn hLUm hpd
      have hden_eq : (CMGold.nrm m : ℝ) * (7 * (CMGold.nrm d : ℝ)) =
          7 * ((CMGold.nrm m : ℝ) * (CMGold.nrm d : ℝ)) := by ring
      rw [hvol_m, div_div, hden_eq] at hcong1 hcop2
      have htri :
          |(((embBox Lm Um).filter (fun k => d ∣ k - r0)).card : ℝ) -
              (((embBox Lm Um).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ)| ≤
            C0 * (1 + Sm ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
              ((kTau d : ℝ) / (kPhi d : ℝ)) * C0 * (1 + Sm ^ 2) := by
        calc |(((embBox Lm Um).filter (fun k => d ∣ k - r0)).card : ℝ) -
                (((embBox Lm Um).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ)|
            ≤ |(((embBox Lm Um).filter (fun k => d ∣ k - r0)).card : ℝ) -
                V_box / (7 * ((CMGold.nrm m : ℝ) * (CMGold.nrm d : ℝ)))| +
              |(((embBox Lm Um).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ) -
                V_box / (7 * ((CMGold.nrm m : ℝ) * (CMGold.nrm d : ℝ)))| := by
              have := abs_sub_le
                (((embBox Lm Um).filter (fun k => d ∣ k - r0)).card : ℝ)
                (V_box / (7 * ((CMGold.nrm m : ℝ) * (CMGold.nrm d : ℝ))))
                ((((embBox Lm Um).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ))
              rwa [abs_sub_comm (V_box / _)] at this
          _ ≤ C0 * (1 + Sm ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
                ((kTau d : ℝ) / (kPhi d : ℝ)) * C0 * (1 + Sm ^ 2) :=
              (add_le_add hcong1 hcop2)
      have hSm_bd1 : C0 * (1 + Sm ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) ≤
          C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
            (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)))) := by
        rw [hSm_sq, mul_div_assoc, div_div]
        have h1 : 0 ≤ 1 / cmin7 ^ 2 := by positivity
        have h2 : 0 ≤ S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
            (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) := by positivity
        dsimp [C1]; nlinarith [hC0_pos]
      have hSm_bd2 : ((kTau d : ℝ) / (kPhi d : ℝ)) * C0 * (1 + Sm ^ 2) ≤
          C1 * (((kTau d : ℝ) / (kPhi d : ℝ)) *
            (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by
        rw [hSm_sq]
        have h1 : 0 ≤ 1 / cmin7 ^ 2 := by positivity
        have h2 : 0 ≤ S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) := by positivity
        have h3 : 0 ≤ (kTau d : ℝ) / (kPhi d : ℝ) := by positivity
        have hstep : C0 * (1 + (1 / cmin7 ^ 2) * (S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) ≤
            C1 * (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) := by
          dsimp [C1]; nlinarith [hC0_pos]
        calc ((kTau d : ℝ) / (kPhi d : ℝ)) * C0 *
              (1 + (1 / cmin7 ^ 2) * (S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))))
            = ((kTau d : ℝ) / (kPhi d : ℝ)) *
                (C0 * (1 + (1 / cmin7 ^ 2) * (S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))))) := by
              ring
          _ ≤ ((kTau d : ℝ) / (kPhi d : ℝ)) *
                (C1 * (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hstep h3
          _ = C1 * (((kTau d : ℝ) / (kPhi d : ℝ)) *
                (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by ring
      have herr_tot :
          |(((embBox Lm Um).filter (fun k => d ∣ k - r0)).card : ℝ) -
              (((embBox Lm Um).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ)| ≤
            C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
              ((kTau d : ℝ) / (kPhi d : ℝ)) *
                (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by
        linarith only [htri, hSm_bd1, hSm_bd2]
      calc |f m| * |(((embBox Lm Um).filter (fun k => d ∣ k - r0)).card : ℝ) -
              (((embBox Lm Um).filter (fun k => IsCoprime k d)).card : ℝ) / (kPhi d : ℝ)|
          ≤ Bf * (C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
              ((kTau d : ℝ) / (kPhi d : ℝ)) *
                (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))))) :=
            mul_le_mul (hf m hm) herr_tot (abs_nonneg _) hBf
        _ = Bf * C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
              ((kTau d : ℝ) / (kPhi d : ℝ)) *
                (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by ring
    · have hemp1 : (embBox Lm Um).filter (fun k => d ∣ w - m * k) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hk_dvd
        have hneg := dvd_neg.2 hk_dvd
        rw [neg_sub] at hneg
        exact not_dvd_sub_of_not_isCoprime hcop_wd hcop_md hneg
      have hemp2 : (embBox Lm Um).filter (fun k => IsCoprime (m * k) d) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hmk
        exact hcop_md hmk.of_mul_left_left
      rw [hemp1, hemp2]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero, mul_zero]
      positivity
  have hstep1 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(∑ z ∈ (embBox L U).filter (fun z => d ∣ w - z), kTypeISum M f z) -
            ((1 : ℝ) / (kPhi d : ℝ)) *
              ∑ z ∈ (embBox L U).filter (fun z => IsCoprime z d), kTypeISum M f z| ≤
        ∑ d ∈ kPrimaryBall Q, ∑ m ∈ kPrimaryBall M,
          Bf * C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
            ((kTau d : ℝ) / (kPhi d : ℝ)) *
              (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            |(∑ z ∈ (embBox L U).filter (fun z => d ∣ w - z), kTypeISum M f z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L U).filter (fun z => IsCoprime z d), kTypeISum M f z|
        ≤ ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ∑ m ∈ kPrimaryBall M,
              Bf * C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
                  (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
                ((kTau d : ℝ) / (kPhi d : ℝ)) *
                  (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [sum_filter_embBox_kTypeISum hL_pos (fun z => d ∣ w - z),
            sum_filter_embBox_kTypeISum hL_pos (fun z => IsCoprime z d),
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => hper_dm d hd m hm)
      _ ≤ ∑ d ∈ kPrimaryBall Q, ∑ m ∈ kPrimaryBall M,
            Bf * C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
              ((kTau d : ℝ) / (kPhi d : ℝ)) *
                (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hsum_d_tau :
      ∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ) ≤
        (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 := by
    have hle : ∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ) ≤
        ∑ d ∈ kPrimaryBall Q, ((kTau d : ℝ) ^ 2) / (CMGold.nrm d : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
      have hn0 : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd0
      have h1 := nrm_div_kPhi_le_kTau hd0
      have h2 : (1 : ℝ) / (kPhi d : ℝ) ≤ (kTau d : ℝ) / (CMGold.nrm d : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 hn0.le
        have hlhs : ((CMGold.nrm d : ℝ) / (kPhi d : ℝ)) / (CMGold.nrm d : ℝ) =
            (1 : ℝ) / (kPhi d : ℝ) := by field_simp [hn0.ne']
        rwa [hlhs] at hdiv
      calc (kTau d : ℝ) / (kPhi d : ℝ)
          = (kTau d : ℝ) * ((1 : ℝ) / (kPhi d : ℝ)) := by ring
        _ ≤ (kTau d : ℝ) * ((kTau d : ℝ) / (CMGold.nrm d : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = ((kTau d : ℝ) ^ 2) / (CMGold.nrm d : ℝ) := by ring
    exact hle.trans (sum_kTau_pow_div_nrm_le 2 hQ)
  have hsum_Q1 : ((kPrimaryBall Q).card : ℝ) ≤ kBallConst * (Q : ℝ) := card_kPrimaryBall_le Q
  have hsum_M1 : ((kPrimaryBall M).card : ℝ) ≤ kBallConst * (M : ℝ) := card_kPrimaryBall_le M
  have hsum_Q2 : ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)) ≤
      3 * kBallConst * (Q : ℝ) ^ (1 / (3 : ℝ)) := sum_inv_rpow_two_thirds_le Q
  have hsum_M2 : ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) ≤
      3 * kBallConst * (M : ℝ) ^ (1 / (3 : ℝ)) := sum_inv_rpow_two_thirds_le M
  have hdouble_eq :
      (∑ d ∈ kPrimaryBall Q, ∑ m ∈ kPrimaryBall M,
        Bf * C1 * (1 + S ^ 2 / ((CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) *
            (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) +
          ((kTau d : ℝ) / (kPhi d : ℝ)) *
            (1 + S ^ 2 / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))))) =
      Bf * C1 * (((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall M).card : ℝ) +
        S ^ 2 * (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
          (∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) +
        (∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ)) *
          (((kPrimaryBall M).card : ℝ) +
            S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← div_div, div_eq_mul_one_div (S ^ 2 / _), div_eq_mul_one_div (S ^ 2)]
        ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
  rw [hdouble_eq] at hstep1
  refine hstep1.trans ?_
  have ht1 : ((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall M).card : ℝ) ≤
      kBallConst ^ 2 * ((Q : ℝ) * (M : ℝ)) := by
    calc ((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall M).card : ℝ)
        ≤ (kBallConst * (Q : ℝ)) * (kBallConst * (M : ℝ)) :=
          mul_le_mul hsum_Q1 hsum_M1 (Nat.cast_nonneg _) (by positivity)
      _ = kBallConst ^ 2 * ((Q : ℝ) * (M : ℝ)) := by ring
  have ht2 : S ^ 2 * (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
        (∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) ≤
      9 * kBallConst ^ 2 * (S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ))) := by
    have hmul := mul_le_mul hsum_Q2 hsum_M2
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    calc S ^ 2 * (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
          (∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))
        = S ^ 2 * ((∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
            (∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))) := by ring
      _ ≤ S ^ 2 * ((3 * kBallConst * (Q : ℝ) ^ (1 / (3 : ℝ))) *
            (3 * kBallConst * (M : ℝ) ^ (1 / (3 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg S)
      _ = 9 * kBallConst ^ 2 *
            (S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ))) := by ring
  have ht3 : (∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ)) *
        (((kPrimaryBall M).card : ℝ) +
          S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) ≤
      (3 * kBallConst * (2 * kBallConst) ^ 4) *
        (((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
    have hm_part : ((kPrimaryBall M).card : ℝ) +
          S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) ≤
        3 * kBallConst * ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) := by
      have hsm : S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) ≤
          3 * kBallConst * S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ)) := by
        calc S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))
            ≤ S ^ 2 * (3 * kBallConst * (M : ℝ) ^ (1 / (3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_M2 (sq_nonneg S)
          _ = 3 * kBallConst * S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ)) := by ring
      have hm1 : kBallConst * (M : ℝ) ≤ 3 * kBallConst * (M : ℝ) := by
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith [hkb.le, hM_nn]
      linarith only [hsum_M1, hm1, hsm]
    have hmul := mul_le_mul hsum_d_tau hm_part
      (by positivity) (by have := Real.log_natCast_nonneg Q; positivity)
    calc (∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ)) *
          (((kPrimaryBall M).card : ℝ) +
            S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)))
        ≤ ((2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4) *
            (3 * kBallConst * ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ)))) := hmul
      _ = (3 * kBallConst * (2 * kBallConst) ^ 4) *
            (((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
          ring
  have hX1_nn : 0 ≤ (Q : ℝ) * (M : ℝ) := by positivity
  have hX2_nn : 0 ≤ S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) := by positivity
  have hX3_nn : 0 ≤ ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) *
      (Real.log (Q : ℝ) + 1) ^ 4 := by
    have := Real.log_natCast_nonneg Q; positivity
  have hinner_le :
      ((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall M).card : ℝ) +
        S ^ 2 * (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
          (∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) +
        (∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ)) *
          (((kPrimaryBall M).card : ℝ) +
            S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) ≤
      (9 * kBallConst ^ 2 + 3 * kBallConst * (2 * kBallConst) ^ 4 + 1) *
        ((Q : ℝ) * (M : ℝ) +
          S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) +
          ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
    have hcoeff1 : kBallConst ^ 2 ≤
        9 * kBallConst ^ 2 + 3 * kBallConst * (2 * kBallConst) ^ 4 + 1 := by
      have : 0 ≤ 3 * kBallConst * (2 * kBallConst) ^ 4 := by positivity
      nlinarith [sq_nonneg kBallConst, this]
    have hcoeff2 : 9 * kBallConst ^ 2 ≤
        9 * kBallConst ^ 2 + 3 * kBallConst * (2 * kBallConst) ^ 4 + 1 := by
      have : 0 ≤ 3 * kBallConst * (2 * kBallConst) ^ 4 := by positivity
      linarith
    have hcoeff3 : 3 * kBallConst * (2 * kBallConst) ^ 4 ≤
        9 * kBallConst ^ 2 + 3 * kBallConst * (2 * kBallConst) ^ 4 + 1 := by
      nlinarith [sq_nonneg kBallConst]
    have hb1 := ht1.trans (mul_le_mul_of_nonneg_right hcoeff1 hX1_nn)
    have hb2 := ht2.trans (mul_le_mul_of_nonneg_right hcoeff2 hX2_nn)
    have hb3 := ht3.trans (mul_le_mul_of_nonneg_right hcoeff3 hX3_nn)
    rw [mul_add, mul_add]
    linarith only [hb1, hb2, hb3]
  calc Bf * C1 * (((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall M).card : ℝ) +
        S ^ 2 * (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
          (∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))) +
        (∑ d ∈ kPrimaryBall Q, (kTau d : ℝ) / (kPhi d : ℝ)) *
          (((kPrimaryBall M).card : ℝ) +
            S ^ 2 * ∑ m ∈ kPrimaryBall M, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ))))
      ≤ Bf * C1 * ((9 * kBallConst ^ 2 + 3 * kBallConst * (2 * kBallConst) ^ 4 + 1) *
          ((Q : ℝ) * (M : ℝ) +
            S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) +
            ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4)) :=
        mul_le_mul_of_nonneg_left hinner_le (mul_nonneg hBf hC1_pos.le)
    _ = C_tot * Bf * ((Q : ℝ) * (M : ℝ) +
          S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) +
          ((M : ℝ) + S ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
        dsimp [C_tot]; ring

/-! ### Part 2: Prime-power weight discrepancy on thin 3D embedding boxes -/

/-- On any thin 3D embedding box `embBox L U` (`0 < L v`, `U v < 2 * L v`) where every element
has norm `≤ Y` (`2 ≤ Y`), replacing `wt` by prime-supported `pwt` incurs error at most
`2 * kBallConst * √Y * (log Y)^2`. -/
lemma sum_abs_pwt_sub_wt_embBox_le {L U : InfinitePlace K7 → ℝ}
    (hL : ∀ v, 0 < L v) (hU2 : ∀ v, U v < 2 * L v)
    {Y : ℕ} (hY : 2 ≤ Y) (hn : ∀ k ∈ embBox L U, CMGold.nrm k ≤ Y) :
    ∑ k ∈ embBox L U, |CMGold.pwt k - CMGold.wt k| ≤
      2 * kBallConst * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by
  let S_ne := (embBox L U).filter (fun k => CMGold.pwt k ≠ CMGold.wt k)
  have hsum_eq : ∑ k ∈ embBox L U, |CMGold.pwt k - CMGold.wt k| =
      ∑ k ∈ S_ne, |CMGold.pwt k - CMGold.wt k| := by
    dsimp [S_ne]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : CMGold.pwt k = CMGold.wt k
    · simp [h]
    · simp [h]
  rw [hsum_eq]
  let P_pairs := (CMGold.idealBall K7 (Nat.sqrt Y)) ×ˢ Finset.Icc 2 (Nat.log 2 Y)
  have hinj := spanI_injOn_embBox hL hU2
  have hcard_le : S_ne.card ≤ P_pairs.card := by
    have hsub_img : S_ne.image CMGold.spanI ⊆
        P_pairs.image (fun pk : Ideal (𝓞 K7) × ℕ => pk.1 ^ pk.2) := by
      intro I hI
      rcases Finset.mem_image.1 hI with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.1 hk with ⟨hkB, hne⟩
      obtain ⟨P, j, _hP, hj2, hPball, hjlog, heq⟩ :=
        CMGold.proper_power_of_pwt_ne_wt hne (hn k hkB)
      exact Finset.mem_image.2 ⟨(P, j), Finset.mem_product.2
        ⟨hPball, Finset.mem_Icc.2 ⟨hj2, hjlog⟩⟩, heq⟩
    have hcard_img : (S_ne.image CMGold.spanI).card = S_ne.card :=
      Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))
    rw [← hcard_img]
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  have hP_card : (P_pairs.card : ℝ) ≤ 2 * kBallConst * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
    dsimp [P_pairs]
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : ((CMGold.idealBall K7 (Nat.sqrt Y)).card : ℝ) ≤ kBallConst * Real.sqrt (Y : ℝ) := by
      rw [← card_kPrimaryBall]
      have hsqR : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hY_pos.le, sq]
        exact_mod_cast Nat.sqrt_le Y
      exact (card_kPrimaryBall_le (Nat.sqrt Y)).trans
        (mul_le_mul_of_nonneg_left hsqR kBallConst_pos.le)
    have h2 : ((Finset.Icc 2 (Nat.log 2 Y)).card : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have hc : (Finset.Icc 2 (Nat.log 2 Y)).card ≤ Nat.log 2 Y := by simp
      have hnat := Real.natLog_le_logb Y 2
      simp only [Nat.cast_ofNat, Real.logb] at hnat
      have hlog2 := Real.log_two_gt_d9
      have hnat2 : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log (Y : ℝ) :=
        hnat.trans ((div_le_iff₀ (by linarith only [hlog2])).mpr
          (by nlinarith only [hlogY_nn, hlog2]))
      exact (by exact_mod_cast hc : ((Finset.Icc 2 (Nat.log 2 Y)).card : ℝ) ≤ _).trans hnat2
    calc ((CMGold.idealBall K7 (Nat.sqrt Y)).card : ℝ) *
          ((Finset.Icc 2 (Nat.log 2 Y)).card : ℝ)
        ≤ (kBallConst * Real.sqrt (Y : ℝ)) * (2 * Real.log (Y : ℝ)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _)
            (mul_nonneg kBallConst_pos.le (Real.sqrt_nonneg _))
      _ = 2 * kBallConst * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by ring
  calc ∑ k ∈ S_ne, |CMGold.pwt k - CMGold.wt k|
      ≤ ∑ _k ∈ S_ne, Real.log (Y : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkB := (Finset.mem_filter.1 hk).1
        have hk0 : k ≠ 0 := embBox_ne_zero hL hkB
        have hnk_pos : (0 : ℝ) < (CMGold.nrm k : ℝ) := by exact_mod_cast (nrm_pos_iff k).2 hk0
        exact (CMGold.abs_pwt_sub_wt k).trans
          (Real.log_le_log hnk_pos (by exact_mod_cast hn k hkB))
    _ = (S_ne.card : ℝ) * Real.log (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P_pairs.card : ℝ) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogY_nn
    _ ≤ (2 * kBallConst * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ)) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right hP_card hlogY_nn
    _ = 2 * kBallConst * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by ring

/-! ### Part 3: Arbitrary-log-saving prime-annulus Chebyshev bound -/

/-- Sum of `log (nrm q) / nrm q` over primary primes in `(V, V_hi]` (`2 ≤ V ≤ V_hi`), bounded via
`kTheta_error A` with arbitrary log-power saving `(log V)^(-A)`. -/
lemma sum_kPrimeAnnulus_log_div_nrm_le (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V V_hi : ℕ}, 2 ≤ V → V ≤ V_hi →
      ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
          Real.log (CMGold.nrm q : ℝ) / (CMGold.nrm q : ℝ) ≤
        ((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) +
          C * ((V_hi : ℝ) / (V : ℝ)) / (Real.log (V : ℝ)) ^ A := by
  obtain ⟨C_th, hC_th, hth⟩ := kTheta_error A hA
  refine ⟨2 * C_th, by positivity, ?_⟩
  intro V V_hi hV2 hVV
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hV_hi2 : 2 ≤ V_hi := hV2.trans hVV
  have hlogV_pos : 0 < Real.log (V : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < V))
  have hlog_mono : (Real.log (V : ℝ)) ^ A ≤ (Real.log (V_hi : ℝ)) ^ A :=
    Real.rpow_le_rpow hlogV_pos.le
      (Real.log_le_log hV_pos (by exact_mod_cast hVV)) hA.le
  have hsub_primes : kPrimaryPrimes V ⊆ kPrimaryPrimes V_hi := fun q hq =>
    mem_kPrimaryPrimes.2 ⟨(mem_kPrimaryPrimes.1 hq).1, (mem_kPrimaryPrimes.1 hq).2.trans hVV⟩
  have hann_eq : kPrimeAnnulus (V + 1) (V_hi + 1) = kPrimaryPrimes V_hi \ kPrimaryPrimes V := by
    ext q
    simp only [mem_kPrimeAnnulus, Finset.mem_sdiff, mem_kPrimaryPrimes]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      exact ⟨⟨hp, by omega⟩, fun ⟨_, hle⟩ => by omega⟩
    · rintro ⟨⟨hp, hhi⟩, hnot⟩
      refine ⟨hp, ?_, by omega⟩
      by_contra hlt
      exact hnot ⟨hp, by omega⟩
  have hsum_theta :
      ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1), Real.log (CMGold.nrm q : ℝ) =
        kTheta V_hi - kTheta V := by
    rw [hann_eq]
    unfold kTheta
    rw [← Finset.sum_sdiff hsub_primes]
    ring
  have hth_hi : kTheta V_hi ≤ (V_hi : ℝ) + C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A := by
    have h1 := (abs_le.1 (hth V_hi hV_hi2)).2
    have hdiv : C_th * (V_hi : ℝ) / (Real.log (V_hi : ℝ)) ^ A ≤
        C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogV_pos A) hlog_mono
    linarith only [h1, hdiv]
  have hth_lo : (V : ℝ) - C_th * (V : ℝ) / (Real.log (V : ℝ)) ^ A ≤ kTheta V := by
    have h1 := (abs_le.1 (hth V hV2)).1
    linarith only [h1]
  have hV_le_Vhi : (V : ℝ) ≤ (V_hi : ℝ) := by exact_mod_cast hVV
  have herr_mono : C_th * (V : ℝ) / (Real.log (V : ℝ)) ^ A ≤
      C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le_Vhi hC_th.le)
      (Real.rpow_pos_of_pos hlogV_pos A).le
  have hdiff_le : kTheta V_hi - kTheta V ≤
      ((V_hi : ℝ) - (V : ℝ)) + 2 * C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A := by
    have h2err : C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A +
        C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A =
        2 * C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A := by ring
    linarith only [hth_hi, hth_lo, herr_mono, h2err]
  calc ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
          Real.log (CMGold.nrm q : ℝ) / (CMGold.nrm q : ℝ)
      ≤ ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
          Real.log (CMGold.nrm q : ℝ) / (V : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rcases mem_kPrimeAnnulus.1 hq with ⟨hp, hlo, _⟩
        have hnq_ge : (V : ℝ) ≤ (CMGold.nrm q : ℝ) := by exact_mod_cast (show V ≤ CMGold.nrm q by omega)
        have hlog_nn : 0 ≤ Real.log (CMGold.nrm q : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (nrm_pos_iff q).2 hp.2.ne_zero)
        exact div_le_div_of_nonneg_left hlog_nn hV_pos hnq_ge
    _ = (∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1), Real.log (CMGold.nrm q : ℝ)) / (V : ℝ) :=
        (Finset.sum_div _ _ _).symm
    _ = (kTheta V_hi - kTheta V) / (V : ℝ) := by rw [hsum_theta]
    _ ≤ (((V_hi : ℝ) - (V : ℝ)) + 2 * C_th * (V_hi : ℝ) / (Real.log (V : ℝ)) ^ A) / (V : ℝ) :=
        div_le_div_of_nonneg_right hdiff_le hV_pos.le
    _ = ((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) +
          (2 * C_th) * ((V_hi : ℝ) / (V : ℝ)) / (Real.log (V : ℝ)) ^ A := by
        ring

end Shanks7
end
