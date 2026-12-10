import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanMultiples
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanPair

open Finset KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- Removing the coprimality condition in the pair main term costs at most a
fixed polynomial in log U times 1/z. This applies to signed factors on both
Vaughan indices. -/
theorem noncoprime_pair_error {U z X M : ℝ} (hz : 0 < z) (hM : 0 ≤ M) (hX : 1 ≤ X)
    (hsize : ∀ i ∈ I12 U, (hS i : ℝ) ≤ X)
    (f g : (ℕ ⊕ (ℕ × ℕ)) → ℝ)
    (hf : ∀ i ∈ I12 U, |f i| ≤ M) (hg : ∀ i ∈ I12 U, |g i| ≤ M)
    (hrough : ∀ i ∈ I12 U, f i ≠ 0 → Rz z (hS i) = 1) :
    let H := (1 + Real.log ⌊U⌋₊)^2
    let F := fun i => f i / ((hS i).totient : ℝ)
    let G := fun i => g i / ((hS i).totient : ℝ)
    |(∑ i ∈ I12 U, ∑ j ∈ I12 U, if (hS i).Coprime (hS j) then F i * G j else 0) -
        (∑ i ∈ I12 U, F i)*(∑ j ∈ I12 U, G j)| ≤
      M^2 * (H+H^2) * (Real.log X/Real.log 2) * (2/z) * (H+2*H^2) := by
  classical
  intro H F G
  let I := I12 U
  let u := fun i => 1 / ((hS i).totient : ℝ)
  have hH : 0 ≤ H := sq_nonneg _
  have hP : 0 ≤ H+2*H^2 := by positivity
  have hlog := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have hxlog := Real.log_nonneg hX
  have hu (i) : 0 ≤ u i := by dsimp [u]; positivity
  have huS : ∑ i ∈ I, u i ≤ H+H^2 := sum_I12_inv_totient_le U
  have hcard (i) (hi : i ∈ I) : ((hS i).primeFactors.card : ℝ) ≤ Real.log X / Real.log 2 := by
    have h0 := Nat.pos_of_ne_zero (hS_ne_zero U i hi)
    have hpow : 2^(hS i).primeFactors.card ≤ hS i := calc
      _ = ∏ _p ∈ (hS i).primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ (hS i).primeFactors, p := prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ _ := Nat.le_of_dvd h0 (Nat.prod_primeFactors_dvd _)
    have hp := (show (2 : ℝ)^(hS i).primeFactors.card ≤ hS i by exact_mod_cast hpow).trans (hsize i hi)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    exact (le_div_iff₀ hlog).mpr hl
  let B := (Real.log X/Real.log 2)*(2/z)*(H+2*H^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbad (i) (hi : i ∈ I) (hfi : f i ≠ 0) :
      ∑ j ∈ I, (if (hS i).Coprime (hS j) then 0 else u j) ≤ B := by
    let S := (hS i).primeFactors
    have hcov (j) : (if (hS i).Coprime (hS j) then 0 else u j) ≤
        ∑ p ∈ S, if p ∣ hS j then u j else 0 := by
      split_ifs with h
      · exact sum_nonneg (fun _ _ => by split <;> positivity)
      · obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        have hps : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp,hpi,hS_ne_zero U i hi⟩
        simpa only [hpj, ↓reduceIte] using (single_le_sum
          (f := fun p => if p ∣ hS j then u j else 0) (fun p _ => by split <;> positivity) hps)
    calc _ ≤ ∑ j ∈ I, ∑ p ∈ S, if p ∣ hS j then u j else 0 := sum_le_sum (fun j _ => hcov j)
         _ = ∑ p ∈ S, ∑ j ∈ I, if p ∣ hS j then u j else 0 := sum_comm
         _ ≤ ∑ _p ∈ S, (2/z)*(H+2*H^2) := by
            apply sum_le_sum
            intro p hp
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hpz := (Rz_eq_one_iff z (hS_ne_zero U i hi)).mp (hrough i hi hfi) p hpr
               (Nat.dvd_of_mem_primeFactors hp)
            exact (vaughan_multiple_mass U hpr).trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) hz hpz.le) hP)
         _ ≤ B := by
            rw [sum_const,nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (hcard i hi) (by positivity : 0 ≤ (2/z)*(H+2*H^2))).trans_eq
              (by dsimp [B]; ring)
  have hF (i) (hi : i ∈ I) : |F i| ≤ M*u i := by
    dsimp [F,u]; rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (hS i).totient), mul_one_div]
    exact div_le_div_of_nonneg_right (hf i hi) (by positivity)
  have hG (i) (hi : i ∈ I) : |G i| ≤ M*u i := by
    dsimp [G,u]; rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (hS i).totient), mul_one_div]
    exact div_le_div_of_nonneg_right (hg i hi) (by positivity)
  rw [sum_mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i ∈ I, (M^2*u i)*B := by
          apply sum_le_sum
          intro i hi
          rw [← sum_sub_distrib]
          by_cases hfi : f i = 0
          · simp [F,hfi]; positivity
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ j ∈ I, (M^2*u i)*(if (hS i).Coprime (hS j) then 0 else u j) := by
                  apply sum_le_sum
                  intro j hj
                  split_ifs with hc
                  · simp
                  · simp only [zero_sub,abs_neg,abs_mul]
                    exact (mul_le_mul (hF i hi) (hG j hj) (abs_nonneg _) (mul_nonneg hM (hu i))).trans_eq (by ring)
               _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hbad i hi hfi) (by positivity)
       _ ≤ _ := by
          rw [← sum_mul, ← mul_sum]
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huS (sq_nonneg M)) hB).trans_eq ?_
          dsimp [B]; ring

end KcShiftTuple
