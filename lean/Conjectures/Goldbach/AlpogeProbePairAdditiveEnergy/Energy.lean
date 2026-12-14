import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Sieve
import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.FourSift
import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Saving
import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Scale
import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Recip

/-!
## Additive energy of the reflected prime pairs

Outside three exceptional fibres the four primality conditions leave
exactly four forbidden congruence classes at each sieving prime.
The fixed margin of one quarter of a logarithm absorbs the omitted primes,
truncation and endpoints, and still leaves a square root of a logarithm
after squaring and summing the estimates.
-/
noncomputable section
namespace ProbeSieve
open Finset Real Filter

theorem upper : Upper := upper_of recip saving scale

private theorem good {L N w : ℝ} (hL : 36 ≤ L) (hw : 0 ≤ w)
    (h : w * L^4 ≤ N * L ^ (1/4:ℝ)) : w^2 * L^7 ≤ N^2 / 6 := by
  have hl : 0 < L := by linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg hw (pow_nonneg hl.le _)) h 2
  have he : (L ^ (1/4:ℝ)) ^ 2 = Real.sqrt L := by
    rw [← Real.rpow_mul_natCast hl.le, Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, mul_pow, he] at h2
  have hu : 6 * Real.sqrt L ≤ L := by
    nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg L]
  apply le_of_mul_le_mul_right _ hl
  linarith only [h2, mul_le_mul_of_nonneg_left hu (sq_nonneg N)]

private theorem thresholds :
    ∀ᶠ N : ℕ in atTop, 36 ≤ log (N:ℝ) ∧ 6 * log (N:ℝ)^7 ≤ N := by
  have ht := (isLittleO_log_rpow_rpow_atTop 7 (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/6 by norm_num)
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 36), tendsto_natCast_atTop_atTop.eventually ht] with N h h'
  change 36 ≤ log (N:ℝ) at h
  change ‖log (N:ℝ) ^ (7:ℝ)‖ ≤ (1/6:ℝ) * ‖(N:ℝ) ^ (1:ℝ)‖ at h'
  rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (show 0 ≤ log (N:ℝ) by linarith) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at h'
  exact ⟨h, by linarith⟩

theorem energy :
    ∀ᶠ N : ℕ in atTop,
    (∑ t ∈ Finset.range (2*N+1), ((ways N t).card : ℝ)^2) * Real.log (N:ℝ)^7 ≤ (N:ℝ)^3 := by
  have hU := upper
  unfold Upper at hU
  filter_upwards [hU, thresholds, eventually_ge_atTop 10] with N h hL hn
  let L := Real.log (N:ℝ)
  have hl : 0 ≤ L := by unfold L; linarith [hL.1]
  let T := Finset.range (2*N+1)
  let E : Finset ℕ := {0,N,2*N}
  have he : (T ∩ E).card ≤ 3 :=
    le_trans (card_le_card inter_subset_right) (by
      unfold E
      have h1 := card_insert_le 0 ({N,2*N} : Finset ℕ)
      have h2 := card_insert_le N ({2*N} : Finset ℕ)
      rw [card_singleton] at h2
      omega)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ t ∈ T, ((N:ℝ)^2 / 6 + if t ∈ E then (N:ℝ)^2 * L^7 else 0) := by
      refine Finset.sum_le_sum ?_
      intro t ht
      by_cases htE : t ∈ E
      · rw [ite_eq_left htE]
        have hc : (ways N t).card ≤ N := by
          have he' : ways N t ⊆ range N := by
            intro x hx
            have hx' := mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1
            exact mem_range.mpr (by omega)
          exact (card_le_card he').trans (card_range N).le
        exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (show ((ways N t).card:ℝ) ≤ N by exact_mod_cast hc) _) (pow_nonneg hl _))
      rw [ite_eq_right htE, add_zero]
      simp only [E, mem_insert, mem_singleton, not_or] at htE
      have htr := mem_range.mp ht
      obtain ⟨D,hD,hD',hv⟩ := four_valid (t:=t) hn (by omega) (by omega) htE.2.1
      exact good hL.1 (by positivity) (h N D 4 (roots N t) (ways N t) (by nlinarith)
        le_rfl hD hD' (by decide) (by decide) hv (four_sift N t D))
    _ ≤ (N:ℝ)^3 := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hb : ((T ∩ E).card:ℝ) ≤ 3 := by exact_mod_cast he
      have ht : (T.card:ℝ) ≤ 3*N := by
        unfold T
        rw [card_range]
        exact_mod_cast (show 2*N+1 ≤ 3*N by omega)
      have he' := mul_le_mul_of_nonneg_right hb (show 0 ≤ (N:ℝ)^2 * L^7 by positivity)
      have hu := mul_le_mul_of_nonneg_left hL.2 (sq_nonneg (N:ℝ))
      unfold L at *
      linarith only [he', hu, mul_le_mul_of_nonneg_right ht (sq_nonneg (N:ℝ))]
end ProbeSieve
