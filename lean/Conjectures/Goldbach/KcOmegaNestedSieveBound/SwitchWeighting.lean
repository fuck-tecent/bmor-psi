import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingBound
import Conjectures.Goldbach.KcOmegaNestedSieveBound.PairWeights

namespace KcNestedSieve

open Finset Filter ArithmeticFunction
open scoped BigOperators Topology Classical

noncomputable section

lemma shiftedInput_nonprime_sum (b : ℤ) {d X : ℕ} (hd : 0 < d) (hB : 1 ≤ shiftedInput b d X) :
    (∑ n ∈ (Icc 1 X).filter (fun n => ¬ (shiftedInput b d n).Prime), inputWeight b d n) ≤
      2 * Real.sqrt (shiftedInput b d X : ℝ) * Real.log (shiftedInput b d X : ℝ) := by
  let B := shiftedInput b d X
  let S := (Icc 1 X).filter (fun n => ¬ (shiftedInput b d n).Prime)
  let Spos := S.filter (fun n => 0 < shiftedInput b d n)
  let T := (Ioc 0 B).filter (fun n : ℕ => ¬ n.Prime)
  have hS : (∑ n ∈ S, inputWeight b d n) = ∑ n ∈ Spos, inputWeight b d n := by
    change _ = ∑ n ∈ S.filter (fun n => 0 < shiftedInput b d n), inputWeight b d n
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : 0 < shiftedInput b d n
    · rw [if_pos hp]
    · have hz : shiftedInput b d n = 0 := by omega
      rw [if_neg hp, inputWeight, hz, ArithmeticFunction.map_zero]
  have hinj : Set.InjOn (shiftedInput b d) (Spos : Set ℕ) := by
    intro n hn m hm h
    have hn' := shiftedInput_nonneg_of_pos (mem_filter.mp hn).2
    have hm' := shiftedInput_nonneg_of_pos (mem_filter.mp hm).2
    have h' : (shiftedInput b d n : ℤ) = (shiftedInput b d m : ℤ) := by exact_mod_cast h
    unfold shiftedInput at h'
    rw [Int.toNat_of_nonneg hn', Int.toNat_of_nonneg hm', add_left_cancel_iff] at h'
    exact Nat.eq_of_mul_eq_mul_left hd (by exact_mod_cast h')
  have hsub : Spos.image (shiftedInput b d) ⊆ T := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    obtain ⟨hs, hp⟩ := mem_filter.mp hn
    obtain ⟨hnX, hnP⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp, ?_⟩, hnP⟩
    have hn' := shiftedInput_nonneg_of_pos hp
    have hB' := shiftedInput_nonneg_of_pos (show 0 < shiftedInput b d X from hB)
    have hdx := Nat.mul_le_mul_left d (mem_Icc.mp hnX).2
    exact_mod_cast (show (shiftedInput b d n : ℤ) ≤ (shiftedInput b d X : ℤ) by
      unfold shiftedInput
      rw [Int.toNat_of_nonneg hn', Int.toNat_of_nonneg hB']
      exact add_le_add le_rfl (by exact_mod_cast hdx))
  calc
    _ = ∑ n ∈ Spos, inputWeight b d n := hS
    _ = ∑ n ∈ Spos.image (shiftedInput b d), vonMangoldt n := (sum_image hinj).symm
    _ ≤ ∑ n ∈ T, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      have h := Chebyshev.psi_sub_theta_le (x := B) (by exact_mod_cast hB)
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
      exact h

lemma shiftedInput_range (b : ℤ) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 50000 : ℝ) →
      1 ≤ shiftedInput b d X ∧ (shiftedInput b d X : ℝ) ≤ (X : ℝ) ^ (10001 / 10000 : ℝ) := by
  let a : ℝ := 1 + 1 / 50000
  let c : ℝ := 10001 / 10000
  filter_upwards [eventually_ge_atTop (2 * b.natAbs + 2),
    const_rpow_lt_rpow (a := a) (c := c) (by norm_num [a,c]) 2] with X hX hc
  intro d hd hcut
  have hX₁ : (2 : ℝ) * (b.natAbs : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hX₀ : 0 < (X : ℝ) := by linarith
  have hdx : (X : ℝ) ≤ (d : ℝ) * (X : ℝ) := le_mul_of_one_le_left hX₀.le (Nat.cast_le.mpr hd)
  have hb : -(b.natAbs : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ (b.natAbs : ℝ) := by
    have hi : -(b.natAbs : ℤ) ≤ b ∧ b ≤ (b.natAbs : ℤ) := by
      rcases Int.natAbs_eq b with h | h <;> omega
    exact ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using
      (Int.cast_le.mpr hi.1 : ((-(b.natAbs : ℤ) : ℤ) : ℝ) ≤ (b : ℝ)),
      by simpa only [Int.cast_natCast] using
        (Int.cast_le.mpr hi.2 : (b : ℝ) ≤ ((b.natAbs : ℤ) : ℝ))⟩
  have hshift : 0 ≤ b + (d : ℤ) * (X : ℤ) := by
    exact_mod_cast (show 0 ≤ (b : ℝ) + (d : ℝ) * (X : ℝ) by linarith [hb.1])
  have hB : (shiftedInput b d X : ℝ) = (b : ℝ) + (d : ℝ) * (X : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hshift)
  refine ⟨by exact_mod_cast (show (1 : ℝ) ≤ (shiftedInput b d X : ℝ) by rw [hB]; linarith [hb.1]), ?_⟩
  calc
    _ ≤ 2 * ((d : ℝ) * (X : ℝ)) := by rw [hB]; linarith [hb.2]
    _ ≤ 2 * (X : ℝ) ^ a := by
      rw [show a = (1 / 50000 : ℝ) + 1 by unfold a; ring, Real.rpow_add hX₀, Real.rpow_one]
      gcongr
    _ ≤ _ := hc.le

theorem input_switch_bound (b : ℤ) (hb : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, valid b d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 50000 : ℝ) →
      inputSwitch b d X ≤ ((10001 / 10000) * (21 / 5) * switchedMassCoeff + ε) *
        singular b * rho d * (X : ℝ) / Real.log (X : ℝ) := by
  have hS := singular_pos b
  have hR := (log_power_over_power_tendsto 2 (show 0 < (1 / 4 : ℝ) by norm_num)).const_mul 36
  have hz := (tendsto_rpow_atTop wideLow_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [switched_prime_count_bound b hb, shiftedInput_range b, wideBand_eventually_contains,
    switch_log_comparison, hz.eventually_ge_atTop 2,
    const_rpow_lt_rpow (a := 1) (c := wideLow * 10) (by norm_num [wideLow, lowPower, theta]) 1,
    hR.eventually (gt_mem_nhds (show (36 : ℝ) * 0 < ε * singular b by
      simpa only [mul_zero] using mul_pos hε hS))]
    with X hP hEnd hWide hlog hZ hZcut hErr
  simp only [Function.comp_apply] at hZ
  intro d hd hcut
  let k (n : ℕ) := (bandFactors (X : ℝ) n).card - 2
  let P (n : ℕ) := (shiftedInput b d n).Prime
  let A := (Icc 1 X).filter (rough (zLower (X : ℝ)))
  let B := shiftedInput b d X
  let L := Real.log (X : ℝ)
  have hL : 0 < L := by unfold L; linarith only [hlog.1]
  have hXp : 0 < (X : ℝ) := by
    by_contra! h
    have hz : (X : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    unfold L at hL
    rw [hz, Real.log_zero] at hL
    exact lt_irrefl _ hL
  have hρ₀ := rho_nonneg d
  obtain ⟨hB, hBupper⟩ := hEnd d hd.1 hcut
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : 0 < (B : ℝ) := zero_lt_one.trans_le hB'
  have hBlog : Real.log (B : ℝ) ≤ (10001 / 10000) * L := by
    have h := Real.log_le_log hBpos hBupper
    simpa only [Real.log_rpow hXp, mul_comm] using h
  have hBsqrt : Real.sqrt (B : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hX₁ : 1 ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.cast_pos.mp hXp)
    calc
      _ ≤ Real.sqrt ((X : ℝ) ^ (10001 / 10000 : ℝ)) := Real.sqrt_le_sqrt hBupper
      _ = (X : ℝ) ^ ((10001 / 10000 : ℝ) * (1 / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)
  have hcard (n : ℕ) (hn : n ∈ A) : k n ≤ 9 := by
    obtain ⟨hi, hnR⟩ := mem_filter.mp hn
    have hn₁ := (mem_Icc.mp hi).1
    have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hi).2
    have hZ' : (X : ℝ) < ((X : ℝ) ^ wideLow) ^ (9 + 1 : ℕ) := by
      change (X : ℝ) < ((X : ℝ) ^ wideLow) ^ (10 : ℕ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
      simpa only [Real.rpow_one, one_mul, Nat.cast_ofNat] using hZcut
    have hcard' := divisor_card_bound hn₁ (by linarith : 1 ≤ (X : ℝ) ^ wideLow)
      hnX hZ' (fun p hp => (hWide.1.trans_le (by
        have h : 0 ≤ zLower (X : ℝ) := by unfold zLower sieveLevel; positivity
        linarith)).le.trans (hnR p hp))
    unfold k bandFactors
    have hsub := card_le_card (inter_subset_left : n.primeFactors ∩ band (X : ℝ) ⊆ n.primeFactors)
    omega
  have hWt (n : ℕ) (hn : n ∈ A.filter P) : inputWeight b d n ≤ (10001 / 10000) * L := by
    obtain ⟨hna, hnP⟩ := mem_filter.mp hn
    have hnp : 0 < shiftedInput b d n := hnP.pos
    have hh := shiftedInput_nonneg_of_pos hnp
    have hposB := shiftedInput_nonneg_of_pos (show 0 < shiftedInput b d X from hB)
    have hnx := (mem_Icc.mp (mem_filter.mp hna).1).2
    have hle : (shiftedInput b d n : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show (shiftedInput b d n : ℤ) ≤ (shiftedInput b d X : ℤ) by
        unfold shiftedInput
        rw [Int.toNat_of_nonneg hh, Int.toNat_of_nonneg hposB]
        exact add_le_add le_rfl (by exact_mod_cast Nat.mul_le_mul_left d hnx))
    rw [inputWeight, vonMangoldt_apply_prime hnP]
    exact (Real.log_le_log (Nat.cast_pos.mpr hnp) hle).trans hBlog
  have hsumP : (∑ n ∈ A.filter P, (k n : ℝ)) = switchScore X P := by
    unfold A switchScore
    rw [filter_filter, sum_filter] <;> refine sum_congr rfl fun n _ => ?_
    change (if rough (zLower (X : ℝ)) n ∧ P n then (k n : ℝ) else 0) = _
    by_cases hp : rough (zLower (X : ℝ)) n ∧ P n
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp]
  have hprime :
      (∑ n ∈ A.filter P, inputWeight b d n * (k n : ℝ)) ≤
      ((10001 / 10000 : ℝ) * L) * switchScore X P := by
    rw [← hsumP, mul_sum]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hWt n hn) (Nat.cast_nonneg _)
  have hnon :
      (∑ n ∈ A.filter (fun n => ¬ P n), inputWeight b d n * (k n : ℝ)) ≤
        ε * singular b * rho d * (X : ℝ) / L := by
    have hsub : A.filter (fun n => ¬ P n) ⊆ (Icc 1 X).filter (fun n => ¬ P n) := by
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    have hcount := shiftedInput_nonprime_sum b hd.1 hB
    have hbase : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) * 9 ≤
        36 * ((X : ℝ) ^ (3 / 4 : ℝ) * L) := by
      calc
        _ = 18 * (Real.sqrt (B : ℝ) * Real.log (B : ℝ)) := by ring
        _ ≤ 18 * ((X : ℝ) ^ (3 / 4 : ℝ) * ((10001 / 10000 : ℝ) * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hBsqrt hBlog (Real.log_nonneg hB') (by positivity))
            (by norm_num)
        _ = (18 * (10001 / 10000) : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hRatio : 36 * ((X : ℝ) ^ (3 / 4 : ℝ) * L) ≤ ε * singular b * (X : ℝ) / L := by
      apply (le_div_iff₀ hL).mpr
      have hErr' : (36 * L ^ 2) / (X : ℝ) ^ (1 / 4 : ℝ) ≤ ε * singular b := by
        simpa only [mul_div_assoc] using hErr.le
      have h := (div_le_iff₀ (Real.rpow_pos_of_pos hXp (1 / 4))).mp hErr'
      have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hXp.le (3 / 4 : ℝ))
      rw [mul_assoc (ε * singular b), ← Real.rpow_add hXp,
        show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at h'
      convert h' using 1 <;> ring
    calc
      _ ≤ ∑ n ∈ A.filter (fun n => ¬ P n), inputWeight b d n * 9 :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hcard n (mem_filter.mp hn).1)) (inputWeight_nonneg _ _ _)
      _ ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ P n), inputWeight b d n * 9 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (inputWeight_nonneg _ _ _) (by norm_num))
      _ ≤ 36 * ((X : ℝ) ^ (3 / 4 : ℝ) * L) := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hcount (by norm_num)).trans hbase
      _ ≤ _ := hRatio.trans (by
        have h := le_mul_of_one_le_right
          (show 0 ≤ ε * singular b * (X : ℝ) / L by positivity) (rho_one_le d)
        exact h.trans_eq (by ring))
  change (∑ n ∈ A, inputWeight b d n * (k n : ℝ)) ≤
    ((10001 / 10000) * (21 / 5) * switchedMassCoeff + ε) * singular b * rho d * (X : ℝ) / L
  rw [← sum_filter_add_sum_filter_not A P]
  have hb' := mul_le_mul_of_nonneg_left (hP d hd)
    (show 0 ≤ (10001 / 10000 : ℝ) * L by positivity)
  rw [show Real.log (X : ℝ) = L from rfl] at hb'
  refine (add_le_add (hprime.trans hb') hnon).trans_eq ?_
  field_simp [hL.ne']
  <;> ring

end
end KcNestedSieve
