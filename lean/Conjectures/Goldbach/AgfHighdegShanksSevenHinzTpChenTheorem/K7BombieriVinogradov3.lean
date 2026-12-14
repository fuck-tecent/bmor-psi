import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BV3a

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 3b: Straddling Annulus and Non-Coprime Primes

This module continues `K7BV3a` with `kStraddleTerm`, `boxW_straddle_bv_bound`, and
`boxW_noncoprime_primes_bv_bound`, keeping all public declarations exported by
`K7BombieriVinogradov3` unchanged.
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-- Pointwise Vaughan Type-II straddling prime-annulus upper bound at `z`. -/
def kStraddleTerm (U V V_hi : ℕ) (z : 𝓞 K7) : ℝ :=
  ∑ m ∈ (kDivisors z).filter
      (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m) ∧ CMGold.nrm (kDiv z m) ≤ V_hi),
    |(kVaughanA U m : ℝ)| * CMGold.pwt (kDiv z m)

set_option maxHeartbeats 2000000 in
/-- Total Vaughan Type-II straddling prime-annulus BV bound over `boxW w`:
for `2 ≤ V ≤ V_hi ≤ 2 * V`, both congruence and main-term sums of `kStraddleTerm U V V_hi z`
over `z ∈ boxW w` and `d ∈ kPrimaryBall Q` save `((V_hi - V) / V + 1 / (log V)^A_th)` on the
`N(w)` main volume, plus power-saving lattice errors `O(Q * U * V + N(w)^(2/3) * (Q * U * V)^(1/3))`. -/
lemma boxW_straddle_bv_bound (A_th : ℝ) (hA_th : 0 < A_th) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ {Q U V V_hi : ℕ}, 1 ≤ Q → 1 ≤ U → 2 ≤ V → V ≤ V_hi → V_hi ≤ 2 * V →
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), kStraddleTerm U V V_hi z) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, kStraddleTerm U V V_hi z) ≤
          C * ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
              (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) +
            Real.log (2 * (V : ℝ)) *
              ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
                (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                  ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))) +
                ((U : ℝ) * (V : ℝ) +
                  (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                    ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
                  (Real.log (Q : ℝ) + 1) ^ 2)) := by
  have hcmin := cmin7_pos
  have hcmax : 0 < cmax7 := zero_lt_one.trans_le one_le_cmax7
  have hkb := kBallConst_pos
  let c_k_lo : ℝ := (4999 / 5001 : ℝ) * (cmin7 / cmax7)
  let c_k_hi : ℝ := (5001 / 4999 : ℝ) * (cmax7 / cmin7)
  have hc_k_lo_pos : 0 < c_k_lo := by dsimp [c_k_lo]; positivity
  have hc_k_hi_pos : 0 < c_k_hi := by dsimp [c_k_hi]; positivity
  obtain ⟨C_fib, hC_fib⟩ := CMGold.card_spanI_fiber_le K7 (A := c_k_lo) (B := 2 * c_k_hi) hc_k_lo_pos
  obtain ⟨C_ann, hC_ann, hann⟩ := sum_kPrimeAnnulus_log_div_nrm_le A_th hA_th
  let C_f : ℝ := ((C_fib + 1 : ℕ) : ℝ)
  have hC_f_pos : 0 < C_f := by dsimp [C_f]; positivity
  let C_lat0 : ℝ := 500 * (1 + 1 / cmin7 ^ 2)
  let C_w : ℝ := ((4 / 10000 : ℝ) * cmax7) / (cmin7 * c_k_lo)
  let C_lat : ℝ := C_lat0 * (1 + C_w ^ 2)
  have hC_lat_pos : 0 < C_lat := by dsimp [C_lat, C_lat0, C_w]; positivity
  let C_main : ℝ := 2 * (2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)
  let C_err : ℝ := C_lat * C_f * (90 * kBallConst ^ 3 + 30 * kBallConst ^ 2 * (2 * kBallConst) ^ 2 + 1)
  let C_tot : ℝ := C_main + C_err
  refine ⟨C_tot, by dsimp [C_tot, C_main, C_err]; positivity, ?_⟩
  intro w hw hnw2 Q U V V_hi hQ hU1 hV2 hVV hVhi2
  let S : ℝ := (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))
  have hS_pos : 0 < S :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < CMGold.nrm w)) _
  have hS3 : S ^ 3 = (CMGold.nrm w : ℝ) := cube_rpow_one_third (Nat.cast_nonneg _)
  have hS2 : S ^ 2 = (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) := by
    dsimp [S]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  let X_V : ℝ := (V : ℝ) ^ (1 / (3 : ℝ))
  have hXV_pos : 0 < X_V := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < V)) _
  let K_box : Finset (𝓞 K7) :=
    embBox (fun _ => c_k_lo * X_V) (fun _ => (2 * c_k_hi) * X_V)
  let K_str : Finset (𝓞 K7) :=
    K_box.filter (fun k => Prime k ∧ V < CMGold.nrm k ∧ CMGold.nrm k ≤ V_hi)
  -- Step 1: Every `k = kDiv z m` in `kStraddleTerm U V V_hi z` (`z ∈ boxW w`) lies in `K_str`
  have hpt_le : ∀ z ∈ boxW w,
      kStraddleTerm U V V_hi z ≤
        ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
          if e * k ∣ z then Real.log (CMGold.nrm k : ℝ) else 0 := by
    intro z hz
    have hz_pos : ∀ v, 0 < realVal z v := boxW_pos hw.1 hz
    have hz0 : z ≠ 0 := by
      intro h0
      obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
      have := hz_pos v0; rw [h0] at this; simp at this
    obtain ⟨hnz_lo, hnz_hi⟩ := boxW_nrm_real_bounds hw.1 hz
    have hnz_13_lo : (4999 / 10000 : ℝ) * S ≤ (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
      have h1 : ((4999 / 10000 : ℝ) * S) ^ 3 = (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
        rw [mul_pow, hS3]
      have h2 := Real.rpow_le_rpow (by positivity) (h1 ▸ hnz_lo) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h3 : (((4999 / 10000 : ℝ) * S) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) = (4999 / 10000 : ℝ) * S := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    have hnz_13_hi : (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) ≤ (5001 / 10000 : ℝ) * S := by
      have h1 : ((5001 / 10000 : ℝ) * S) ^ 3 = (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
        rw [mul_pow, hS3]
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) (hnz_hi.trans_eq h1.symm)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h3 : (((5001 / 10000 : ℝ) * S) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) = (5001 / 10000 : ℝ) * S := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    let M_set := (kDivisors z).filter
      (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m) ∧ CMGold.nrm (kDiv z m) ≤ V_hi ∧
        Prime (kDiv z m))
    have hk_in_Kstr : ∀ m ∈ M_set, kDiv z m ∈ K_str := by
      intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hmD, _, hVk, hkVhi, hpk⟩
      rcases mem_kDivisors.1 hmD with ⟨_, hpm, hmz⟩
      set k := kDiv z m
      have hgn : (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) =
          (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
          ← CMGold.nrm_mul, mul_kDiv hmz]
      refine Finset.mem_filter.2 ⟨mem_embBox.2 fun v => ?_, hpk, hVk, hkVhi⟩
      have hmv_pos : 0 < realVal m v := realVal_pos_of_isPrimary hpm v
      obtain ⟨hmv_lo, hmv_hi⟩ := realVal_bounds_of_isPrimary hpm v
      have hzv_eq : realVal z v = realVal m v * realVal k v := by
        rw [← realVal_mul, mul_kDiv hmz]
      have hzv_lo : (4999 / 10000 : ℝ) * cmin7 * S ≤ realVal z v := by
        have h1 := ((mem_embBox.1 hz) v).1
        have h2 := (hw.2 v).1
        unfold boxWLo at h1
        nlinarith
      have hzv_hi : realVal z v ≤ (5001 / 10000 : ℝ) * cmax7 * S := by
        have h1 := ((mem_embBox.1 hz) v).2
        have h2 := (hw.2 v).2
        unfold boxWHi at h1
        nlinarith
      have hkv_lo : c_k_lo * X_V ≤ realVal k v := by
        have h1 : c_k_lo * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) * realVal m v ≤ realVal z v := by
          calc c_k_lo * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) * realVal m v
              ≤ c_k_lo * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) *
                  (cmax7 * (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ))) :=
                mul_le_mul_of_nonneg_left hmv_hi (by positivity)
            _ = (4999 / 5001 : ℝ) * cmin7 *
                  ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by
                have hc : c_k_lo * cmax7 = (4999 / 5001 : ℝ) * cmin7 := by
                  dsimp [c_k_lo]; rw [mul_assoc, div_mul_cancel₀ _ hcmax.ne']
                calc c_k_lo * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) *
                      (cmax7 * (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)))
                    = (c_k_lo * cmax7) *
                        ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by ring
                  _ = (4999 / 5001 : ℝ) * cmin7 *
                        ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by
                      rw [hc]
            _ = (4999 / 5001 : ℝ) * cmin7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by rw [hgn]
            _ ≤ (4999 / 5001 : ℝ) * cmin7 * ((5001 / 10000 : ℝ) * S) :=
                mul_le_mul_of_nonneg_left hnz_13_hi (by positivity)
            _ = (4999 / 10000 : ℝ) * cmin7 * S := by ring
            _ ≤ realVal z v := hzv_lo
        rw [hzv_eq, mul_comm (realVal m v)] at h1
        have h2 : c_k_lo * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal k v :=
          le_of_mul_le_mul_right h1 hmv_pos
        have hXV_le : X_V ≤ (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hVk.le) (by norm_num)
        exact (mul_le_mul_of_nonneg_left hXV_le hc_k_lo_pos.le).trans h2
      have hkv_hi : realVal k v ≤ (2 * c_k_hi) * X_V := by
        have h1 : realVal z v ≤ c_k_hi * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) * realVal m v := by
          calc realVal z v
              ≤ (5001 / 10000 : ℝ) * cmax7 * S := hzv_hi
            _ = (5001 / 4999 : ℝ) * cmax7 * ((4999 / 10000 : ℝ) * S) := by ring
            _ ≤ (5001 / 4999 : ℝ) * cmax7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hnz_13_lo (by positivity)
            _ = (5001 / 4999 : ℝ) * cmax7 *
                  ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by
                rw [hgn]
            _ = c_k_hi * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) *
                  (cmin7 * (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ))) := by
                have hc : c_k_hi * cmin7 = (5001 / 4999 : ℝ) * cmax7 := by
                  dsimp [c_k_hi]; rw [mul_assoc, div_mul_cancel₀ _ hcmin.ne']
                calc (5001 / 4999 : ℝ) * cmax7 *
                      ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)))
                    = (c_k_hi * cmin7) *
                        ((CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by
                      rw [hc]
                  _ = c_k_hi * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) *
                        (cmin7 * (CMGold.nrm m : ℝ) ^ (1 / (3 : ℝ))) := by ring
            _ ≤ c_k_hi * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) * realVal m v :=
                mul_le_mul_of_nonneg_left hmv_lo (by positivity)
        rw [hzv_eq, mul_comm (realVal m v)] at h1
        have h2 : realVal k v ≤ c_k_hi * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) :=
          le_of_mul_le_mul_right h1 hmv_pos
        have hnk_le2V : (CMGold.nrm k : ℝ) ≤ (2 : ℝ) ^ 3 * (V : ℝ) := by
          have : CMGold.nrm k ≤ 2 * V := hkVhi.trans hVhi2
          have hr : (CMGold.nrm k : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast this
          have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
          linarith
        have h13_le : (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) ≤ 2 * X_V := by
          have h3 := Real.rpow_le_rpow (Nat.cast_nonneg _) hnk_le2V (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h3
          have h23 : ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rwa [h23] at h3
        exact h2.trans ((mul_le_mul_of_nonneg_left h13_le hc_k_hi_pos.le).trans_eq (by ring))
      exact ⟨hkv_lo, hkv_hi⟩
    -- Expand `|kVaughanA U m|` and inject `(m, e) ↦ (e, kDiv z m)`
    have hreduce_M : kStraddleTerm U V V_hi z =
        ∑ m ∈ M_set, |(kVaughanA U m : ℝ)| * Real.log (CMGold.nrm (kDiv z m) : ℝ) := by
      unfold kStraddleTerm
      dsimp [M_set]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h1 : U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m) ∧ CMGold.nrm (kDiv z m) ≤ V_hi
      · rcases h1 with ⟨ha, hb, hc⟩
        by_cases hp : Prime (kDiv z m)
        · simp [ha, hb, hc, hp, CMGold.pwt]
        · simp [ha, hb, hc, hp, CMGold.pwt]
      · have h2 : ¬ (U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m) ∧
            CMGold.nrm (kDiv z m) ≤ V_hi ∧ Prime (kDiv z m)) :=
          fun ⟨ha, hb, hc, _⟩ => h1 ⟨ha, hb, hc⟩
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hreduce_M]
    have hexpand :
        ∑ m ∈ M_set, |(kVaughanA U m : ℝ)| * Real.log (CMGold.nrm (kDiv z m) : ℝ) ≤
          ∑ p ∈ M_set.sigma (fun m => (kDivisors m).filter (fun e => CMGold.nrm e ≤ U)),
            Real.log (CMGold.nrm (kDiv z p.1) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun m hm => ?_
      have hlog_nn : 0 ≤ Real.log (CMGold.nrm (kDiv z m) : ℝ) :=
        Real.log_natCast_nonneg _
      have hA_le : |(kVaughanA U m : ℝ)| ≤
          ∑ _e ∈ (kDivisors m).filter (fun e => CMGold.nrm e ≤ U), (1 : ℝ) := by
        rw [kVaughanA, Int.cast_sum]
        exact (abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => kMu_abs_le_one e)
      calc |(kVaughanA U m : ℝ)| * Real.log (CMGold.nrm (kDiv z m) : ℝ)
          ≤ (∑ _e ∈ (kDivisors m).filter (fun e => CMGold.nrm e ≤ U), (1 : ℝ)) *
              Real.log (CMGold.nrm (kDiv z m) : ℝ) :=
            mul_le_mul_of_nonneg_right hA_le hlog_nn
        _ = ∑ _e ∈ (kDivisors m).filter (fun e => CMGold.nrm e ≤ U),
              Real.log (CMGold.nrm (kDiv z m) : ℝ) := by
            rw [Finset.sum_mul]
            simp only [one_mul]
    refine hexpand.trans ?_
    let T_set := ((kPrimaryBall U) ×ˢ K_str).filter (fun ek => ek.1 * ek.2 ∣ z)
    have hrhs_eq :
        (∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
          if e * k ∣ z then Real.log (CMGold.nrm k : ℝ) else 0) =
        ∑ ek ∈ T_set, Real.log (CMGold.nrm ek.2 : ℝ) := by
      dsimp [T_set]
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hrhs_eq]
    let φ : (_ : 𝓞 K7) × 𝓞 K7 → 𝓞 K7 × 𝓞 K7 := fun p => (p.2, kDiv z p.1)
    have hmaps : ∀ p ∈ M_set.sigma (fun m => (kDivisors m).filter (fun e => CMGold.nrm e ≤ U)),
        φ p ∈ T_set := by
      intro p hp
      rcases Finset.mem_sigma.1 hp with ⟨hm, he⟩
      rcases Finset.mem_filter.1 he with ⟨heD, heU⟩
      have hmz : p.1 ∣ z := (mem_kDivisors.1 (Finset.mem_filter.1 hm).1).2.2
      have hem : p.2 ∣ p.1 := (mem_kDivisors.1 heD).2.2
      have hpe : IsPrimary p.2 := (mem_kDivisors.1 heD).2.1
      have hek_z : p.2 * kDiv z p.1 ∣ z :=
        (mul_dvd_mul_right hem (kDiv z p.1)).trans (dvd_of_eq (mul_kDiv hmz))
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨mem_kPrimaryBall.2 ⟨hpe, heU⟩, hk_in_Kstr p.1 hm⟩, hek_z⟩
    have hinj_φ : ∀ p1 ∈ M_set.sigma (fun m => (kDivisors m).filter (fun e => CMGold.nrm e ≤ U)),
        ∀ p2 ∈ M_set.sigma (fun m => (kDivisors m).filter (fun e => CMGold.nrm e ≤ U)),
          φ p1 = φ p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      have hm1 := (Finset.mem_sigma.1 hp1).1
      have hm2 := (Finset.mem_sigma.1 hp2).1
      have hmz1 : p1.1 ∣ z := (mem_kDivisors.1 (Finset.mem_filter.1 hm1).1).2.2
      have hmz2 : p2.1 ∣ z := (mem_kDivisors.1 (Finset.mem_filter.1 hm2).1).2.2
      have he_eq : p1.2 = p2.2 := congrArg Prod.fst heq
      have hk_eq : kDiv z p1.1 = kDiv z p2.1 := congrArg Prod.snd heq
      have hk0 : kDiv z p1.1 ≠ 0 := kDiv_ne_zero hz0 hmz1
      have hm_eq : p1.1 = p2.1 := by
        have hmul : p1.1 * kDiv z p1.1 = p2.1 * kDiv z p1.1 := by
          rw [mul_kDiv hmz1, hk_eq, mul_kDiv hmz2]
        exact mul_right_cancel₀ hk0 hmul
      cases p1; cases p2; simp only at hm_eq he_eq; subst hm_eq; subst he_eq; rfl
    calc ∑ p ∈ M_set.sigma (fun m => (kDivisors m).filter (fun e => CMGold.nrm e ≤ U)),
            Real.log (CMGold.nrm (φ p).2 : ℝ)
        = ∑ ek ∈ (M_set.sigma (fun m => (kDivisors m).filter (fun e => CMGold.nrm e ≤ U))).image φ,
            Real.log (CMGold.nrm ek.2 : ℝ) :=
          (Finset.sum_image (f := fun ek : 𝓞 K7 × 𝓞 K7 => Real.log (CMGold.nrm ek.2 : ℝ)) hinj_φ).symm
      _ ≤ ∑ ek ∈ T_set, Real.log (CMGold.nrm ek.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps)
            (fun _ _ _ => Real.log_natCast_nonneg _)
  -- Step 2: Unit-fiber bounds on `K_str` via `C_fib`
  have hfiber_K : ∀ q : 𝓞 K7,
      ((K_str.filter (fun k => primary k = q)).card : ℝ) ≤ C_f := by
    intro q
    have hc := hC_fib X_V hXV_pos (CMGold.spanI q) (K_str.filter (fun k => primary k = q)) (by
      intro k hk
      rcases Finset.mem_filter.1 hk with ⟨hkS, hpq⟩
      have hkB := (Finset.mem_filter.1 hkS).1
      rw [mem_embBox] at hkB
      refine ⟨?_, fun v => ?_⟩
      · rw [← spanI_primary k, hpq]
      · have hpos : 0 < realVal k v := (mul_pos hc_k_lo_pos hXV_pos).trans_le (hkB v).1
        rw [norm_emb_eq_abs_realVal, abs_of_pos hpos]
        exact hkB v)
    dsimp [C_f]
    exact_mod_cast hc.trans (Nat.le_succ C_fib)
  have hKstr_maps : ∀ k ∈ K_str, primary k ∈ kPrimeAnnulus (V + 1) (V_hi + 1) := by
    intro k hk
    rcases Finset.mem_filter.1 hk with ⟨_, hpk, hVk, hkVhi⟩
    rw [mem_kPrimeAnnulus, nrm_primary]
    exact ⟨isPrimaryPrime_primary hpk, by omega, by omega⟩
  have hK_log_div :
      ∑ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ) ≤
        C_f * (1 + 2 * C_ann) *
          (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) := by
    have hfib_sum :
        ∑ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ) =
          ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
            ∑ k ∈ K_str.filter (fun k => primary k = q),
              Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hKstr_maps _).symm
    rw [hfib_sum]
    have h1 :
        ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
            ∑ k ∈ K_str.filter (fun k => primary k = q),
              Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ) ≤
          C_f * ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
            Real.log (CMGold.nrm q : ℝ) / (CMGold.nrm q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have hcongr :
          ∑ k ∈ K_str.filter (fun k => primary k = q),
              Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ) =
            ∑ _k ∈ K_str.filter (fun k => primary k = q),
              Real.log (CMGold.nrm q : ℝ) / (CMGold.nrm q : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hpq := (Finset.mem_filter.1 hk).2
        rw [← nrm_primary k, hpq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hfiber_K q)
        (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    have hann_bd := hann hV2 hVV
    have hrat_le2 : (V_hi : ℝ) / (V : ℝ) ≤ 2 := by
      have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
      rw [div_le_iff₀ hV_pos]
      exact_mod_cast hVhi2
    have hlogV_pos : 0 < (Real.log (V : ℝ)) ^ A_th :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < V))) A_th
    have hann_bd2 :
        ∑ q ∈ kPrimeAnnulus (V + 1) (V_hi + 1),
            Real.log (CMGold.nrm q : ℝ) / (CMGold.nrm q : ℝ) ≤
          (1 + 2 * C_ann) *
            (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) := by
      have h2 : C_ann * ((V_hi : ℝ) / (V : ℝ)) / (Real.log (V : ℝ)) ^ A_th ≤
          2 * C_ann * ((1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) := by
        calc C_ann * ((V_hi : ℝ) / (V : ℝ)) / (Real.log (V : ℝ)) ^ A_th
            ≤ C_ann * 2 / (Real.log (V : ℝ)) ^ A_th :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrat_le2 hC_ann.le) hlogV_pos.le
          _ = 2 * C_ann * ((1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) := by ring
      have hdiff_nn : 0 ≤ ((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) :=
        div_nonneg (sub_nonneg.2 (by exact_mod_cast hVV)) (Nat.cast_nonneg V)
      have hinv_nn : 0 ≤ (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th := by positivity
      nlinarith [hann_bd, h2, hC_ann.le, hdiff_nn, hinv_nn]
    exact h1.trans ((mul_le_mul_of_nonneg_left hann_bd2 hC_f_pos.le).trans_eq (by ring))
  have hK_card : (K_str.card : ℝ) ≤ 2 * C_f * kBallConst * (V : ℝ) := by
    have hmaps2 : ∀ k ∈ K_str, primary k ∈ kPrimaryBall (2 * V) := fun k hk => by
      rcases Finset.mem_filter.1 hk with ⟨_, hpk, _, hkVhi⟩
      refine mem_kPrimaryBall.2 ⟨isPrimary_primary hpk.ne_zero, ?_⟩
      rw [nrm_primary]
      exact hkVhi.trans hVhi2
    have hfib : (K_str.card : ℝ) =
        ∑ q ∈ kPrimaryBall (2 * V), ((K_str.filter (fun k => primary k = q)).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps2)
    rw [hfib]
    calc ∑ q ∈ kPrimaryBall (2 * V), ((K_str.filter (fun k => primary k = q)).card : ℝ)
        ≤ ∑ _q ∈ kPrimaryBall (2 * V), C_f := Finset.sum_le_sum fun q _ => hfiber_K q
      _ = ((kPrimaryBall (2 * V)).card : ℝ) * C_f := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (kBallConst * ((2 * V : ℕ) : ℝ)) * C_f :=
          mul_le_mul_of_nonneg_right (card_kPrimaryBall_le (2 * V)) hC_f_pos.le
      _ = 2 * C_f * kBallConst * (V : ℝ) := by push_cast; ring
  have hK_rpow23 :
      ∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) ≤
        6 * C_f * kBallConst * (V : ℝ) ^ (1 / (3 : ℝ)) := by
    have hmaps2 : ∀ k ∈ K_str, primary k ∈ kPrimaryBall (2 * V) := fun k hk => by
      rcases Finset.mem_filter.1 hk with ⟨_, hpk, _, hkVhi⟩
      refine mem_kPrimaryBall.2 ⟨isPrimary_primary hpk.ne_zero, ?_⟩
      rw [nrm_primary]
      exact hkVhi.trans hVhi2
    have hfib := (Finset.sum_fiberwise_of_maps_to hmaps2
      (fun k => (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))).symm
    rw [hfib]
    have h1 :
        ∑ q ∈ kPrimaryBall (2 * V),
            ∑ k ∈ K_str.filter (fun k => primary k = q),
              (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) ≤
          C_f * ∑ q ∈ kPrimaryBall (2 * V), (1 : ℝ) / (CMGold.nrm q : ℝ) ^ (2 / (3 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have hcongr :
          ∑ k ∈ K_str.filter (fun k => primary k = q),
              (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) =
            ∑ _k ∈ K_str.filter (fun k => primary k = q),
              (1 : ℝ) / (CMGold.nrm q : ℝ) ^ (2 / (3 : ℝ)) :=
        Finset.sum_congr rfl fun k hk => by rw [← nrm_primary k, (Finset.mem_filter.1 hk).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hfiber_K q) (by positivity)
    have h2V_13 : ((2 * V : ℕ) : ℝ) ^ (1 / (3 : ℝ)) ≤ 2 * (V : ℝ) ^ (1 / (3 : ℝ)) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg V)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (2 : ℝ) ^ (1 / (3 : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    calc ∑ q ∈ kPrimaryBall (2 * V),
            ∑ k ∈ K_str.filter (fun k => primary k = q),
              (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))
        ≤ C_f * (3 * kBallConst * ((2 * V : ℕ) : ℝ) ^ (1 / (3 : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left (sum_inv_rpow_two_thirds_le (2 * V)) hC_f_pos.le)
      _ ≤ C_f * (3 * kBallConst * (2 * (V : ℝ) ^ (1 / (3 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2V_13 (by positivity)) hC_f_pos.le
      _ = 6 * C_f * kBallConst * (V : ℝ) ^ (1 / (3 : ℝ)) := by ring
  -- Step 3: Lattice bounds on `{z ∈ boxW w : e * k ∣ z}` and `{z ∈ boxW w : d ∣ w - z ∧ e * k ∣ z}`
  have hrescaled_bounds : ∀ e ∈ kPrimaryBall U, ∀ k ∈ K_str,
      (((boxW w).filter (fun z => e * k ∣ z)).card : ℝ) ≤
          (CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ)) +
            C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) ∧
        ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          (((boxW w).filter (fun z => d ∣ w - z ∧ e * k ∣ z)).card : ℝ) ≤
            (CMGold.nrm w : ℝ) /
                ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ)) +
              C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)))) := by
    intro e he k hk
    have hpe : IsPrimary e := (mem_kPrimaryBall.1 he).1
    have he_pos : ∀ v, 0 < realVal e v := realVal_pos_of_isPrimary hpe
    have he0 : e ≠ 0 := isPrimary_ne_zero hpe
    rcases Finset.mem_filter.1 hk with ⟨hkB, hpk, hVk, _⟩
    rw [mem_embBox] at hkB
    have hk_pos : ∀ v, 0 < realVal k v := fun v =>
      (mul_pos hc_k_lo_pos hXV_pos).trans_le (hkB v).1
    have hek_pos : ∀ v, 0 < realVal (e * k) v := fun v => by
      rw [realVal_mul]; exact mul_pos (he_pos v) (hk_pos v)
    have hek0 : e * k ≠ 0 := mul_ne_zero he0 hpk.ne_zero
    have hne_pos : (0 : ℝ) < (CMGold.nrm e : ℝ) := by exact_mod_cast (nrm_pos_iff e).2 he0
    have hnk_pos : (0 : ℝ) < (CMGold.nrm k : ℝ) := by exact_mod_cast (nrm_pos_iff k).2 hpk.ne_zero
    let S_ek : ℝ := C_w * S /
      ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)))
    have hSek_nn : 0 ≤ S_ek := by dsimp [S_ek, C_w]; positivity
    have hLU_ek : ∀ v,
        boxWLo w v / realVal (e * k) v ≤ boxWHi w v / realVal (e * k) v ∧
          boxWHi w v / realVal (e * k) v - boxWLo w v / realVal (e * k) v ≤ S_ek := by
      intro v
      have hsub_v : boxWHi w v / realVal (e * k) v - boxWLo w v / realVal (e * k) v =
          (boxWHi w v - boxWLo w v) / realVal (e * k) v := by
        field_simp [(hek_pos v).ne']
      refine ⟨div_le_div_of_nonneg_right (boxW_coord_bounds hw v).2.1 (hek_pos v).le, ?_⟩
      rw [hsub_v]
      have hw_diff : boxWHi w v - boxWLo w v ≤ ((2 / 10000 : ℝ) * cmax7) * S := by
        have h1 := (hw.2 v).2
        unfold boxWHi boxWLo; nlinarith
      have he_lo : cmin7 * (CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal e v :=
        (realVal_bounds_of_isPrimary hpe v).1
      have hnk_13 : (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) ≤ 2 * X_V := by
        have hkVhi := (Finset.mem_filter.1 hk).2.2.2
        have h1 : (CMGold.nrm k : ℝ) ≤ (2 : ℝ) ^ 3 * (V : ℝ) := by
          have hr : (CMGold.nrm k : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hkVhi.trans hVhi2
          have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
          linarith
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h2
        have h23 : ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rwa [h23] at h2
      have hk_lo2 : (c_k_lo / 2) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal k v := by
        have h1 : (c_k_lo / 2) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)) ≤ c_k_lo * X_V := by
          have := mul_le_mul_of_nonneg_left hnk_13 (by positivity : 0 ≤ c_k_lo / 2)
          linarith only [this]
        exact h1.trans (hkB v).1
      have hek_lo :
          (cmin7 * (c_k_lo / 2)) *
              ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) ≤
            realVal (e * k) v := by
        rw [realVal_mul]
        calc (cmin7 * (c_k_lo / 2)) *
              ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)))
            = (cmin7 * (CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ))) *
                ((c_k_lo / 2) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by ring
          _ ≤ realVal e v * realVal k v :=
              mul_le_mul he_lo hk_lo2 (by positivity) (he_pos v).le
      calc (boxWHi w v - boxWLo w v) / realVal (e * k) v
          ≤ (((2 / 10000 : ℝ) * cmax7) * S) /
              ((cmin7 * (c_k_lo / 2)) *
                ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ)))) :=
            div_le_div₀ (by positivity) hw_diff (by positivity) hek_lo
        _ = (((4 / 10000 : ℝ) * cmax7) / (cmin7 * c_k_lo)) * S /
              ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) := by
            rw [show (cmin7 * (c_k_lo / 2)) *
                ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) =
              ((cmin7 * c_k_lo) / 2) *
                ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) by ring,
              ← div_div, div_div_eq_mul_div]
            ring
        _ = S_ek := rfl
    have hvol_ek :
        (∏ v : InfinitePlace K7,
            (boxWHi w v / realVal (e * k) v - boxWLo w v / realVal (e * k) v)) / 7 ≤
          (CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ)) := by
      have hsub_v : ∀ v,
          boxWHi w v / realVal (e * k) v - boxWLo w v / realVal (e * k) v =
            (boxWHi w v - boxWLo w v) / realVal (e * k) v := fun v => by
        field_simp [(hek_pos v).ne']
      simp_rw [hsub_v, Finset.prod_div_distrib, prod_realVal_of_pos hek_pos,
        prod_boxW_width hw.1, CMGold.nrm_mul, Nat.cast_mul, div_div]
      have hfrac : (2 / 10000 : ℝ) ^ 3 ≤ 7 := by norm_num
      have hnw_nn : (0 : ℝ) ≤ (CMGold.nrm w : ℝ) := Nat.cast_nonneg _
      have hden_pos : (0 : ℝ) < (CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) := mul_pos hne_pos hnk_pos
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith only [hfrac, hnw_nn, hden_pos]
    have hSek_sq :
        S_ek ^ 2 = C_w ^ 2 * (S ^ 2 /
          ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) * (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) := by
      dsimp [S_ek]
      rw [div_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((CMGold.nrm e : ℝ) ^ (1 / (3 : ℝ))) 2,
        ← Real.rpow_natCast ((CMGold.nrm k : ℝ) ^ (1 / (3 : ℝ))) 2,
        ← Real.rpow_mul hne_pos.le, ← Real.rpow_mul hnk_pos.le]
      norm_num; ring
    refine ⟨?_, fun d hd => ?_⟩
    · have hbij1 : ((boxW w).filter (fun z => e * k ∣ z)).card =
          (rescaledBoxW w (e * k)).card := by
        symm
        refine Finset.card_bij (fun l _ => (e * k) * l) ?_ ?_ ?_
        · intro l hl
          exact Finset.mem_filter.2 ⟨(mem_rescaledBoxW_iff hek_pos).1 hl, dvd_mul_right _ _⟩
        · intro l1 _ l2 _ heq; exact mul_left_cancel₀ hek0 heq
        · intro z hz
          rcases Finset.mem_filter.1 hz with ⟨hzB, hekz⟩
          refine ⟨kDiv z (e * k), (mem_rescaledBoxW_iff hek_pos).2 ?_, mul_kDiv hekz⟩
          rwa [mul_kDiv hekz]
      rw [hbij1]
      have happ := (abs_le.1 (card_embBox_approx hSek_nn hLU_ek)).2
      have herr1 : 500 * (1 + S_ek ^ 2) ≤
          C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
            (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) := by
        rw [hSek_sq]
        have h1 : 500 ≤ C_lat0 := by
          dsimp [C_lat0]
          have : 0 ≤ 1 / cmin7 ^ 2 := by positivity
          linarith
        have hC0 : 0 < C_lat0 := lt_of_lt_of_le (by norm_num) h1
        have h2 : 0 ≤ C_w ^ 2 := sq_nonneg C_w
        have h3 : 0 ≤ S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
            (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) := by positivity
        calc 500 * (1 + C_w ^ 2 * (S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))))
            ≤ C_lat0 * (1 + C_w ^ 2 * (S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) := by
              dsimp [C_lat]; nlinarith only [hC0, h2, h3]
      unfold rescaledBoxW
      linarith only [happ, hvol_ek, herr1]
    · rcases Finset.mem_filter.1 hd with ⟨hdB, hcop_wd⟩
      have hpd : IsPrimary d := (mem_kPrimaryBall.1 hdB).1
      have hd0 : d ≠ 0 := isPrimary_ne_zero hpd
      have hnd_pos : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd0
      have hbij2 : ((boxW w).filter (fun z => d ∣ w - z ∧ e * k ∣ z)).card =
          ((rescaledBoxW w (e * k)).filter (fun l => d ∣ w - (e * k) * l)).card := by
        symm
        refine Finset.card_bij (fun l _ => (e * k) * l) ?_ ?_ ?_
        · intro l hl
          rcases Finset.mem_filter.1 hl with ⟨hlB, hdl⟩
          exact Finset.mem_filter.2
            ⟨(mem_rescaledBoxW_iff hek_pos).1 hlB, hdl, dvd_mul_right _ _⟩
        · intro l1 _ l2 _ heq; exact mul_left_cancel₀ hek0 heq
        · intro z hz
          rcases Finset.mem_filter.1 hz with ⟨hzB, hdz, hekz⟩
          refine ⟨kDiv z (e * k), Finset.mem_filter.2 ⟨(mem_rescaledBoxW_iff hek_pos).2 ?_, ?_⟩,
            mul_kDiv hekz⟩
          · rwa [mul_kDiv hekz]
          · rwa [mul_kDiv hekz]
      rw [hbij2]
      by_cases hcop_ekd : IsCoprime (e * k) d
      · obtain ⟨r0, hr0⟩ := exists_cong_inv_of_isCoprime hcop_ekd w
        have hfilt : (rescaledBoxW w (e * k)).filter (fun l => d ∣ w - (e * k) * l) =
            (rescaledBoxW w (e * k)).filter (fun l => d ∣ l - r0) := by
          ext l
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hl, h1⟩ => ⟨hl, (hr0 l).1 ?_⟩, fun ⟨hl, h2⟩ => ⟨hl, ?_⟩⟩
          · have hneg := dvd_neg.2 h1; simpa only [neg_sub] using hneg
          · have hneg := dvd_neg.2 ((hr0 l).2 h2); simpa only [neg_sub] using hneg
        rw [hfilt]
        have hcong := (abs_le.1 (card_embBox_cong_approx hSek_nn hLU_ek hpd r0)).2
        have hvol_d :
            (∏ v : InfinitePlace K7,
                (boxWHi w v / realVal (e * k) v - boxWLo w v / realVal (e * k) v)) /
              (7 * (CMGold.nrm d : ℝ)) ≤
            (CMGold.nrm w : ℝ) /
              ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ)) := by
          rw [← div_div]
          exact (div_le_div_of_nonneg_right hvol_ek hnd_pos.le).trans_eq (by rw [div_div])
        have herr2 : C_lat0 * (1 + S_ek ^ 2 / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) ≤
            C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)))) := by
          rw [hSek_sq, mul_div_assoc, div_div]
          have h1 : 0 < C_lat0 := by dsimp [C_lat0]; positivity
          have h2 : 0 ≤ C_w ^ 2 := sq_nonneg C_w
          have h3 : 0 ≤ S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) := by positivity
          dsimp [C_lat]; nlinarith only [h1, h2, h3]
        unfold rescaledBoxW
        linarith only [hcong, hvol_d, herr2]
      · have hemp : (rescaledBoxW w (e * k)).filter (fun l => d ∣ w - (e * k) * l) = ∅ := by
          ext l
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hdl
          have hneg := dvd_neg.2 hdl
          rw [neg_sub] at hneg
          exact not_dvd_sub_of_not_isCoprime hcop_wd hcop_ekd hneg
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
  -- Step 4: Sum over `(d, e, k)`
  have hlog2V_nn : 0 ≤ Real.log (2 * (V : ℝ)) := by
    have hV2r : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV2
    exact Real.log_nonneg (by linarith only [hV2r])
  have hlogk_le : ∀ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) ≤ Real.log (2 * (V : ℝ)) := by
    intro k hk
    rcases Finset.mem_filter.1 hk with ⟨_, hpk, _, hkVhi⟩
    have hnk_pos : (0 : ℝ) < (CMGold.nrm k : ℝ) := by exact_mod_cast (nrm_pos_iff k).2 hpk.ne_zero
    exact Real.log_le_log hnk_pos (by exact_mod_cast hkVhi.trans hVhi2)
  have hsum_e_inv : ∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ≤
      2 * kBallConst * (Real.log (U : ℝ) + 1) := sum_inv_nrm_le U
  have hsum_d_inv : ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ≤
      (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 := by
    have h1 := sum_inv_kPhi_le hQ
    have h2 : ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ≤
        ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
      exact one_div_le_one_div_of_le (by exact_mod_cast kPhi_pos hd0)
        (by exact_mod_cast kPhi_le_nrm d)
    exact (h2.trans h1).trans_eq (by ring)
  have hsum_d_phi : ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ) ≤
      (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 :=
    (sum_inv_kPhi_le hQ).trans_eq (by ring)
  -- Congruence part
  have hcong_tot :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), kStraddleTerm U V V_hi z ≤
        ((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) *
          ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
            (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
        (C_lat * C_f * (54 * kBallConst ^ 3 + 2 * kBallConst ^ 3)) *
          (Real.log (2 * (V : ℝ)) *
            ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))))) := by
    have h1 :
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), kStraddleTerm U V V_hi z ≤
          ∑ d ∈ kPrimaryBall Q, ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
            (Real.log (CMGold.nrm k : ℝ) *
              ((CMGold.nrm w : ℝ) /
                ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ))) +
              Real.log (2 * (V : ℝ)) * C_lat *
                (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                  (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                  (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))))) := by
      refine (Finset.sum_le_sum fun d hd => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => by
            have := Real.log_natCast_nonneg (CMGold.nrm k); positivity))
      calc ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), kStraddleTerm U V V_hi z
          ≤ ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z),
              ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
                if e * k ∣ z then Real.log (CMGold.nrm k : ℝ) else 0 :=
            Finset.sum_le_sum fun z hz => hpt_le z (Finset.mem_filter.1 hz).1
        _ = ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
              Real.log (CMGold.nrm k : ℝ) *
                (((boxW w).filter (fun z => d ∣ w - z ∧ e * k ∣ z)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
        _ ≤ ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
              (Real.log (CMGold.nrm k : ℝ) *
                ((CMGold.nrm w : ℝ) /
                  ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ))) +
                Real.log (2 * (V : ℝ)) * C_lat *
                  (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))))) := by
            refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun k hk => ?_
            have hcard_d := (hrescaled_bounds e he k hk).2 d hd
            have hlog_nn : 0 ≤ Real.log (CMGold.nrm k : ℝ) := Real.log_natCast_nonneg _
            have hm1 := mul_le_mul_of_nonneg_left hcard_d hlog_nn
            have hm2 : Real.log (CMGold.nrm k : ℝ) *
                  (C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))))) ≤
                Real.log (2 * (V : ℝ)) * C_lat *
                  (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)))) := by
              rw [mul_assoc (Real.log (2 * (V : ℝ)))]
              exact mul_le_mul_of_nonneg_right (hlogk_le k hk) (by positivity)
            rw [mul_add] at hm1
            linarith only [hm1, hm2]
    refine h1.trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hv_part :
        (∑ d ∈ kPrimaryBall Q, ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
          Real.log (CMGold.nrm k : ℝ) *
            ((CMGold.nrm w : ℝ) /
              ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ)))) ≤
        ((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) *
          ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
            (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) := by
      have hfact :
          (∑ d ∈ kPrimaryBall Q, ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
            Real.log (CMGold.nrm k : ℝ) *
              ((CMGold.nrm w : ℝ) /
                ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ)))) =
          (CMGold.nrm w : ℝ) *
            (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ)) *
            (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ)) *
            (∑ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ)) := by
        have hpt : ∀ d e k : 𝓞 K7,
            Real.log (CMGold.nrm k : ℝ) *
              ((CMGold.nrm w : ℝ) /
                ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ) * (CMGold.nrm d : ℝ))) =
            (((CMGold.nrm w : ℝ) * ((1 : ℝ) / (CMGold.nrm d : ℝ))) *
              ((1 : ℝ) / (CMGold.nrm e : ℝ))) *
              (Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ)) := by
          intro d e k; simp_rw [div_eq_mul_inv, mul_inv]; ring
        simp only [hpt, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfact]
      have hm_de := mul_le_mul hsum_d_inv hsum_e_inv
        (Finset.sum_nonneg fun _ _ => by positivity)
        (by have := Real.log_natCast_nonneg Q; positivity)
      have hm_dek := mul_le_mul hm_de hK_log_div
        (Finset.sum_nonneg fun _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
        (by have := Real.log_natCast_nonneg Q; have := Real.log_natCast_nonneg U; positivity)
      have hm_all := mul_le_mul_of_nonneg_left hm_dek (Nat.cast_nonneg (CMGold.nrm w))
      refine (le_of_eq (by ring :
        (CMGold.nrm w : ℝ) *
          (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ)) *
          (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ)) *
          (∑ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ)) =
        (CMGold.nrm w : ℝ) *
          (((∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ)) *
            (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ))) *
            (∑ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ))))).trans
        (hm_all.trans_eq (by ring))
    have he_part :
        (∑ d ∈ kPrimaryBall Q, ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
          Real.log (2 * (V : ℝ)) * C_lat *
            (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
              (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))))) ≤
        (C_lat * C_f * (54 * kBallConst ^ 3 + 2 * kBallConst ^ 3)) *
          (Real.log (2 * (V : ℝ)) *
            ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))))) := by
      have hfact :
          (∑ d ∈ kPrimaryBall Q, ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
            Real.log (2 * (V : ℝ)) * C_lat *
              (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))))) =
          Real.log (2 * (V : ℝ)) * C_lat *
            (((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall U).card : ℝ) * (K_str.card : ℝ) +
              S ^ 2 *
                (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
                (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ))) *
                (∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        congr 1
        · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        · have hpt : ∀ d e k : 𝓞 K7,
              S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) =
              ((S ^ 2 * ((1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ)))) *
                ((1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)))) *
                ((1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) := by
            intro d e k; simp_rw [div_eq_mul_inv, mul_inv]; ring
          simp only [hpt, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfact, hS2]
      have hc1 : ((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall U).card : ℝ) * (K_str.card : ℝ) ≤
          (2 * C_f * kBallConst ^ 3) * ((Q : ℝ) * (U : ℝ) * (V : ℝ)) := by
        have hm1 := mul_le_mul (card_kPrimaryBall_le Q) (card_kPrimaryBall_le U)
          (Nat.cast_nonneg _) (by positivity)
        have hm2 := mul_le_mul hm1 hK_card (Nat.cast_nonneg _) (by positivity)
        exact hm2.trans_eq (by ring)
      have hc2 :
          (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
            (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ))) *
            (∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) ≤
          (54 * C_f * kBallConst ^ 3) *
            ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))) := by
        have hm1 := mul_le_mul (sum_inv_rpow_two_thirds_le Q) (sum_inv_rpow_two_thirds_le U)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hK_rpow23
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact hm2.trans_eq (by ring)
      have hc2' := mul_le_mul_of_nonneg_left hc2
        (by positivity : 0 ≤ (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)))
      have hX1 : 0 ≤ (Q : ℝ) * (U : ℝ) * (V : ℝ) := by positivity
      have hX2 : 0 ≤ (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
          ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))) := by
        positivity
      have hinner :
          ((kPrimaryBall Q).card : ℝ) * ((kPrimaryBall U).card : ℝ) * (K_str.card : ℝ) +
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
              (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (CMGold.nrm d : ℝ) ^ (2 / (3 : ℝ))) *
              (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ))) *
              (∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) ≤
          (C_f * (54 * kBallConst ^ 3 + 2 * kBallConst ^ 3)) *
            ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) := by
        have : 0 ≤ C_f * kBallConst ^ 3 := by positivity
        nlinarith [hc1, hc2', hX1, hX2, this]
      exact (mul_le_mul_of_nonneg_left hinner (mul_nonneg hlog2V_nn hC_lat_pos.le)).trans_eq
        (by ring)
    exact (add_le_add hv_part he_part)
  -- Main-term part
  have hmain_tot :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, kStraddleTerm U V V_hi z ≤
        ((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) *
          ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
            (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
        (C_lat * C_f * (20 * kBallConst ^ 2 * (2 * kBallConst) ^ 2)) *
          (Real.log (2 * (V : ℝ)) *
            (((U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
              (Real.log (Q : ℝ) + 1) ^ 2)) := by
    have hbox_sum :
        ∑ z ∈ boxW w, kStraddleTerm U V V_hi z ≤
          (2 * kBallConst * C_f * (1 + 2 * C_ann)) *
            ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) *
              (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
          (C_lat * C_f * (20 * kBallConst ^ 2)) *
            (Real.log (2 * (V : ℝ)) *
              ((U : ℝ) * (V : ℝ) +
                (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                  ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))))) := by
      have h1 :
          ∑ z ∈ boxW w, kStraddleTerm U V V_hi z ≤
            ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
              (Real.log (CMGold.nrm k : ℝ) *
                ((CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ))) +
                Real.log (2 * (V : ℝ)) * C_lat *
                  (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                    (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))))) := by
        calc ∑ z ∈ boxW w, kStraddleTerm U V V_hi z
            ≤ ∑ z ∈ boxW w, ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
                if e * k ∣ z then Real.log (CMGold.nrm k : ℝ) else 0 :=
              Finset.sum_le_sum hpt_le
          _ = ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
                Real.log (CMGold.nrm k : ℝ) *
                  (((boxW w).filter (fun z => e * k ∣ z)).card : ℝ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
                (Real.log (CMGold.nrm k : ℝ) *
                  ((CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ))) +
                  Real.log (2 * (V : ℝ)) * C_lat *
                    (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                      (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))))) := by
              refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun k hk => ?_
              have hcard := (hrescaled_bounds e he k hk).1
              have hlog_nn : 0 ≤ Real.log (CMGold.nrm k : ℝ) := Real.log_natCast_nonneg _
              have hm1 := mul_le_mul_of_nonneg_left hcard hlog_nn
              have hm2 : Real.log (CMGold.nrm k : ℝ) *
                    (C_lat * (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                      (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))))) ≤
                  Real.log (2 * (V : ℝ)) * C_lat *
                    (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                      (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) := by
                rw [mul_assoc (Real.log (2 * (V : ℝ)))]
                exact mul_le_mul_of_nonneg_right (hlogk_le k hk) (by positivity)
              rw [mul_add] at hm1
              linarith only [hm1, hm2]
      refine h1.trans ?_
      simp_rw [Finset.sum_add_distrib]
      have hv_part2 :
          (∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
            Real.log (CMGold.nrm k : ℝ) *
              ((CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ)))) ≤
          (2 * kBallConst * C_f * (1 + 2 * C_ann)) *
            ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) *
              (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) := by
        have hfact :
            (∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
              Real.log (CMGold.nrm k : ℝ) *
                ((CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ)))) =
            (CMGold.nrm w : ℝ) *
              ((∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ)) *
                (∑ k ∈ K_str, Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ))) := by
          have hpt : ∀ e k : 𝓞 K7,
              Real.log (CMGold.nrm k : ℝ) *
                ((CMGold.nrm w : ℝ) / ((CMGold.nrm e : ℝ) * (CMGold.nrm k : ℝ))) =
              ((CMGold.nrm w : ℝ) * ((1 : ℝ) / (CMGold.nrm e : ℝ))) *
                (Real.log (CMGold.nrm k : ℝ) / (CMGold.nrm k : ℝ)) := by
            intro e k; simp_rw [div_eq_mul_inv, mul_inv]; ring
          simp only [hpt, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hfact]
        have hm := mul_le_mul hsum_e_inv hK_log_div
          (Finset.sum_nonneg fun _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (by have := Real.log_natCast_nonneg U; positivity)
        exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (CMGold.nrm w))).trans_eq (by ring)
      have he_part2 :
          (∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
            Real.log (2 * (V : ℝ)) * C_lat *
              (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))))) ≤
          (C_lat * C_f * (20 * kBallConst ^ 2)) *
            (Real.log (2 * (V : ℝ)) *
              ((U : ℝ) * (V : ℝ) +
                (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                  ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))))) := by
        have hfact :
            (∑ e ∈ kPrimaryBall U, ∑ k ∈ K_str,
              Real.log (2 * (V : ℝ)) * C_lat *
                (1 + S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                  (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))))) =
            Real.log (2 * (V : ℝ)) * C_lat *
              (((kPrimaryBall U).card : ℝ) * (K_str.card : ℝ) +
                S ^ 2 *
                  (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ))) *
                  (∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ)))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          congr 1
          · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          · have hpt : ∀ e k : 𝓞 K7,
                S ^ 2 / ((CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)) *
                  (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) =
                (S ^ 2 * ((1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ)))) *
                  ((1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) := by
              intro e k; simp_rw [div_eq_mul_inv, mul_inv]; ring
            simp only [hpt, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hfact, hS2]
        have hc1 : ((kPrimaryBall U).card : ℝ) * (K_str.card : ℝ) ≤
            (2 * C_f * kBallConst ^ 2) * ((U : ℝ) * (V : ℝ)) :=
          (mul_le_mul (card_kPrimaryBall_le U) hK_card (Nat.cast_nonneg _) (by positivity)).trans_eq
            (by ring)
        have hc2 :
            (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ))) *
              (∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) ≤
            (18 * C_f * kBallConst ^ 2) * ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))) :=
          (mul_le_mul (sum_inv_rpow_two_thirds_le U) hK_rpow23
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by ring)
        have hc2' := mul_le_mul_of_nonneg_left hc2
          (by positivity : 0 ≤ (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)))
        have hX1 : 0 ≤ (U : ℝ) * (V : ℝ) := by positivity
        have hX2 : 0 ≤ (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
            ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))) := by positivity
        have hinner :
            ((kPrimaryBall U).card : ℝ) * (K_str.card : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                (∑ e ∈ kPrimaryBall U, (1 : ℝ) / (CMGold.nrm e : ℝ) ^ (2 / (3 : ℝ))) *
                (∑ k ∈ K_str, (1 : ℝ) / (CMGold.nrm k : ℝ) ^ (2 / (3 : ℝ))) ≤
            (20 * C_f * kBallConst ^ 2) *
              ((U : ℝ) * (V : ℝ) +
                (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                  ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) := by
          have : 0 ≤ C_f * kBallConst ^ 2 := by positivity
          nlinarith [hc1, hc2', hX1, hX2, this]
        exact (mul_le_mul_of_nonneg_left hinner (mul_nonneg hlog2V_nn hC_lat_pos.le)).trans_eq
          (by ring)
      exact (add_le_add hv_part2 he_part2)
    have hbox_nn : 0 ≤ ∑ z ∈ boxW w, kStraddleTerm U V V_hi z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num)
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, kStraddleTerm U V V_hi z
        ≤ (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ)) *
            (∑ z ∈ boxW w, kStraddleTerm U V V_hi z) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) *
            ((2 * kBallConst * C_f * (1 + 2 * C_ann)) *
              ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) *
                (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
            (C_lat * C_f * (20 * kBallConst ^ 2)) *
              (Real.log (2 * (V : ℝ)) *
                ((U : ℝ) * (V : ℝ) +
                  (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                    ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))))) :=
          mul_le_mul hsum_d_phi hbox_sum hbox_nn
            (by have := Real.log_natCast_nonneg Q; positivity)
      _ = ((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) *
            ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
              (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
          (C_lat * C_f * (20 * kBallConst ^ 2 * (2 * kBallConst) ^ 2)) *
            (Real.log (2 * (V : ℝ)) *
              (((U : ℝ) * (V : ℝ) +
                (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                  ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
                (Real.log (Q : ℝ) + 1) ^ 2)) := by ring
  rw [Finset.sum_add_distrib]
  have hsum := (add_le_add hcong_tot hmain_tot)
  have hT_main_nn :
      0 ≤ (CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
        (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) := by
    have hdiff_nn : 0 ≤ ((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) :=
      div_nonneg (sub_nonneg.2 (by exact_mod_cast hVV)) (Nat.cast_nonneg V)
    have hlogV_pos : 0 < (Real.log (V : ℝ)) ^ A_th :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < V))) A_th
    have := Real.log_natCast_nonneg U; have := Real.log_natCast_nonneg Q
    positivity
  have hT_err1_nn :
      0 ≤ Real.log (2 * (V : ℝ)) *
        ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
          (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
            ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) := by
    positivity
  have hT_err2_nn :
      0 ≤ Real.log (2 * (V : ℝ)) *
        (((U : ℝ) * (V : ℝ) +
          (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
            ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
          (Real.log (Q : ℝ) + 1) ^ 2) := by
    have := Real.log_natCast_nonneg Q; positivity
  have hc_m : 2 * ((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) ≤ C_tot := by
    dsimp [C_tot, C_main, C_err]
    have : 0 ≤ C_lat * C_f * (90 * kBallConst ^ 3 + 30 * kBallConst ^ 2 * (2 * kBallConst) ^ 2 + 1) := by
      positivity
    linarith
  have hc_e1 : C_lat * C_f * (54 * kBallConst ^ 3 + 2 * kBallConst ^ 3) ≤ C_tot := by
    dsimp [C_tot, C_main, C_err]
    have h1 : 0 ≤ 2 * (2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann) := by positivity
    have h2 : 0 ≤ C_lat * C_f := by positivity
    have h3 : 56 * kBallConst ^ 3 ≤
        90 * kBallConst ^ 3 + 30 * kBallConst ^ 2 * (2 * kBallConst) ^ 2 + 1 := by
      have : 0 ≤ kBallConst ^ 3 := by positivity
      have : 0 ≤ kBallConst ^ 2 * (2 * kBallConst) ^ 2 := by positivity
      linarith
    nlinarith
  have hc_e2 : C_lat * C_f * (20 * kBallConst ^ 2 * (2 * kBallConst) ^ 2) ≤ C_tot := by
    dsimp [C_tot, C_main, C_err]
    have h1 : 0 ≤ 2 * (2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann) := by positivity
    have h2 : 0 ≤ C_lat * C_f := by positivity
    have h3 : 20 * kBallConst ^ 2 * (2 * kBallConst) ^ 2 ≤
        90 * kBallConst ^ 3 + 30 * kBallConst ^ 2 * (2 * kBallConst) ^ 2 + 1 := by
      have : 0 ≤ kBallConst ^ 3 := by positivity
      have : 0 ≤ kBallConst ^ 2 * (2 * kBallConst) ^ 2 := by positivity
      linarith
    nlinarith
  have hsum_regroup :
      (((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) *
          ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
            (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
        (C_lat * C_f * (54 * kBallConst ^ 3 + 2 * kBallConst ^ 3)) *
          (Real.log (2 * (V : ℝ)) *
            ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))))) +
      (((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann)) *
          ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
            (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
        (C_lat * C_f * (20 * kBallConst ^ 2 * (2 * kBallConst) ^ 2)) *
          (Real.log (2 * (V : ℝ)) *
            (((U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
              (Real.log (Q : ℝ) + 1) ^ 2))) =
      (2 * ((2 * kBallConst) ^ 3 * C_f * (1 + 2 * C_ann))) *
        ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
          (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
      (C_lat * C_f * (54 * kBallConst ^ 3 + 2 * kBallConst ^ 3)) *
        (Real.log (2 * (V : ℝ)) *
          ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
              ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))))) +
      (C_lat * C_f * (20 * kBallConst ^ 2 * (2 * kBallConst) ^ 2)) *
        (Real.log (2 * (V : ℝ)) *
          (((U : ℝ) * (V : ℝ) +
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
              ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
            (Real.log (Q : ℝ) + 1) ^ 2)) := by ring
  rw [hsum_regroup] at hsum
  refine hsum.trans ?_
  have hb_m := mul_le_mul_of_nonneg_right hc_m hT_main_nn
  have hb_e1 := mul_le_mul_of_nonneg_right hc_e1 hT_err1_nn
  have hb_e2 := mul_le_mul_of_nonneg_right hc_e2 hT_err2_nn
  have hrhs_expand :
      C_tot * ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
          (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th) +
        Real.log (2 * (V : ℝ)) *
          ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
              ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))) +
            ((U : ℝ) * (V : ℝ) +
              (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
                ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
              (Real.log (Q : ℝ) + 1) ^ 2)) =
      C_tot * ((CMGold.nrm w : ℝ) * (Real.log (U : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
          (((V_hi : ℝ) - (V : ℝ)) / (V : ℝ) + (1 : ℝ) / (Real.log (V : ℝ)) ^ A_th)) +
      C_tot * (Real.log (2 * (V : ℝ)) *
          ((Q : ℝ) * (U : ℝ) * (V : ℝ) +
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
              ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ))))) +
      C_tot * (Real.log (2 * (V : ℝ)) *
          (((U : ℝ) * (V : ℝ) +
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
              ((U : ℝ) ^ (1 / (3 : ℝ)) * (V : ℝ) ^ (1 / (3 : ℝ)))) *
            (Real.log (Q : ℝ) + 1) ^ 2)) := by ring
  rw [hrhs_expand]
  linarith only [hb_m, hb_e1, hb_e2]

/-- Primes in `boxWPrimes w` that fail coprimality with `d` divide `d`; by `spanI_injOn_boxW`,
at most `kTau d` such primes exist for each `d`, contributing `O((log Q + 1)^4)` in total. -/
lemma boxW_noncoprime_primes_bv_bound {w : 𝓞 K7} (hw : IsBalancedTP w) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ kPrimaryBall Q,
        (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ) ≤
      (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 := by
  have hinj_p : Set.InjOn primary (boxW w : Set (𝓞 K7)) :=
    primary_injOn_embBox
      (fun v => by have := hw.1 v; unfold boxWLo; positivity)
      (fun v => by unfold boxWLo boxWHi; linarith [hw.1 v])
  have hcard_le : ∀ d ∈ kPrimaryBall Q,
      ((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card ≤ kTau d := by
    intro d hd
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
    let S_bad := (boxWPrimes w).filter (fun p => ¬ IsCoprime p d)
    have hsub : S_bad.image primary ⊆ kDivisors d := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hpP, hnot_cop⟩
      rcases Finset.mem_filter.1 hpP with ⟨_hpB, hprime⟩
      have hpd : p ∣ d := by
        by_contra hnd
        apply hnot_cop
        set g := IsBezout.gcd p d
        have hgp : g ∣ p := IsBezout.gcd_dvd_left p d
        have hgd : g ∣ d := IsBezout.gcd_dvd_right p d
        rcases hgp with ⟨c, hc⟩
        rcases hprime.irreducible.isUnit_or_isUnit hc with hgu | hcu
        · rcases hgu with ⟨u, hu⟩
          obtain ⟨a, b, hab⟩ : ∃ a b, a * p + b * d = g := IsBezout.gcd_eq_sum p d
          refine ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * a, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * b, ?_⟩
          calc ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * a * p + ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * b * d
              = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (a * p + b * d) := by ring
            _ = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (u : 𝓞 K7) := by rw [hab, ← hu]
            _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        · rcases hcu with ⟨u, rfl⟩
          have hpg : p ∣ g := ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7), by
            rw [hc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
          exact False.elim (hnd (hpg.trans hgd))
      exact mem_kDivisors.2 ⟨hd0, isPrimary_primary hprime.ne_zero,
        (primary_associated p).dvd_iff_dvd_left.2 hpd⟩
    have hcard_img : (S_bad.image primary).card = S_bad.card := by
      refine Finset.card_image_of_injOn (hinj_p.mono ?_)
      intro p hp
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    unfold kTau
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  have h1 :
      ∑ d ∈ kPrimaryBall Q,
          (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ) ≤
        ∑ d ∈ kPrimaryBall Q, ((kTau d : ℝ) ^ 2) / (CMGold.nrm d : ℝ) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
    have hn0 : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd0
    have hphi_le : (1 : ℝ) / (kPhi d : ℝ) ≤ (kTau d : ℝ) / (CMGold.nrm d : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right (nrm_div_kPhi_le_kTau hd0) hn0.le
      have hlhs : ((CMGold.nrm d : ℝ) / (kPhi d : ℝ)) / (CMGold.nrm d : ℝ) =
          (1 : ℝ) / (kPhi d : ℝ) := by field_simp [hn0.ne']
      rwa [hlhs] at hdiv
    calc (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ)
        ≤ (kTau d : ℝ) * ((1 : ℝ) / (kPhi d : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le d hd) (by positivity)
      _ ≤ (kTau d : ℝ) * ((kTau d : ℝ) / (CMGold.nrm d : ℝ)) :=
          mul_le_mul_of_nonneg_left hphi_le (Nat.cast_nonneg _)
      _ = ((kTau d : ℝ) ^ 2) / (CMGold.nrm d : ℝ) := by ring
  exact h1.trans (sum_kTau_pow_div_nrm_le 2 hQ)

end Shanks7
end
