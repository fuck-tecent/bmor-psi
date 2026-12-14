import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIModelMain
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3Aux

/-!
# Weighted Dispersion Model Approximation (`WeightedModelApproxProp`)

Proves `coarseAngleProfile_sub_four_boxProfileWeight_sum_le` and
`weighted_model_approx : WeightedModelApproxProp`.
-/

open scoped BigOperators Classical
open Filter MeasureTheory GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section CoarseAngleVsBoxProfile

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private lemma coarseAngleProfile_sub_boxProfileCut_pointwise {X z₀ J n : ℕ}
    (hX : 100000 ≤ X) (hJ : 1 ≤ J) (hP1 : 16 ≤ boxP1 X) (hJ_le : (J : ℝ) ≤ (boxP1 X : ℝ))
    (hK0_pos : 1 ≤ boxK0Cut X) (hK0_le : boxK0Cut X ≤ boxK X)
    (hbrun : ∀ j ∈ Finset.range J,
      |((subRoughs X z₀ J j).card : ℝ) / ((subRight X J j : ℝ) - (subLeft X J j : ℝ)) -
        allPrimesProd z₀| ≤ 1 / (Real.log (X : ℝ)) ^ 50)
    (hlog_pos : 0 < Real.log (X : ℝ)) :
    |coarseAngleProfile X z₀ J n - boxProfileCut X z₀ n| ≤
      ((boxP2 X : ℝ) / (2 * (boxK0Cut X : ℝ))) *
        ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (2 * (boxK0Cut X : ℝ)) ^ 2) + 1 / (Real.log (X : ℝ)) ^ 50) +
      2 * ((40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ))) +
        (2 * (boxP2 X : ℝ) / (J : ℝ)) / (2 * (boxK0Cut X : ℝ))) := by
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hK0R_pos : (0 : ℝ) < 2 * (boxK0Cut X : ℝ) := by exact_mod_cast (by omega : 0 < 2 * boxK0Cut X)
  have hap1 : allPrimesProd z₀ ≤ 1 := by
    unfold allPrimesProd
    calc ∏ p ∈ allPrimesLt z₀, (1 - 1 / (p : ℝ)) ≤ ∏ _p ∈ allPrimesLt z₀, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => by
            unfold allPrimesLt at hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
            linarith [(div_le_one (by linarith)).2 (by linarith : (1 : ℝ) ≤ (p : ℝ))])
          (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
      _ = 1 := by simp
  have hrew_cut : boxProfileCut X z₀ n = ∑ j ∈ Finset.range J, ∑ b ∈ subRoughs X z₀ J j,
      if (2 * boxK0Cut X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4 then
        1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ)
      else 0 := by
    unfold boxProfileCut
    rw [← biUnion_subRoughs_eq hX hJ, Finset.sum_biUnion (subRoughs_pairwiseDisjoint X z₀ J)]
  rw [hrew_cut]; unfold coarseAngleProfile
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set K0 := 2 * boxK0Cut X
  set K1 := 2 * boxK X
  let isBdy : ℕ → Prop := fun j =>
    (K0 ^ 2 + (subLeft X J j) ^ 4 < n ∧ n ≤ K0 ^ 2 + (subRight X J j) ^ 4) ∨
    (K1 ^ 2 + (subLeft X J j) ^ 4 < n ∧ n ≤ K1 ^ 2 + (subRight X J j) ^ 4)
  have hlen_le : ∀ j < J, (subRight X J j : ℝ) - (subLeft X J j : ℝ) ≤ 2 * (boxP2 X : ℝ) / (J : ℝ) := fun j _ => by
    have hstep : subRight X J j - subLeft X J j ≤ (boxP2 X - (boxP1 X - 1)) / J + 1 := by
      unfold subRight subLeft
      set W := boxP2 X - (boxP1 X - 1)
      have h1 : (j + 1) * W ≤ j * W + W := by nlinarith
      have h2 : (j * W + W) / J ≤ j * W / J + W / J + 1 := by
        have hq : j * W = J * (j * W / J) + j * W % J := (Nat.div_add_mod _ _).symm
        have hr : W = J * (W / J) + W % J := (Nat.div_add_mod _ _).symm
        have hm1 : j * W % J < J := Nat.mod_lt _ (by omega)
        have hm2 : W % J < J := Nat.mod_lt _ (by omega)
        have hmul : j * W + W < J * (j * W / J + W / J + 2) := by nlinarith
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith))
      have h3 := Nat.div_le_div_right h1 (c := J)
      have h4 : (j + 1) * W / J ≤ j * W / J + W / J + 1 := h3.trans h2
      change ((boxP1 X - 1) + (j + 1) * W / J) - ((boxP1 X - 1) + j * W / J) ≤ W / J + 1
      rw [Nat.add_sub_add_left]; exact Nat.sub_le_of_le_add (by omega)
    have hsubR : (subRight X J j : ℝ) - (subLeft X J j : ℝ) ≤ (boxP2 X : ℝ) / (J : ℝ) + 1 := by
      rw [← Nat.cast_sub (subLeft_le_subRight X J j)]
      have hc : (((boxP2 X - (boxP1 X - 1)) / J : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (J : ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity))
      exact ((Nat.cast_le (α := ℝ)).2 hstep).trans (by push_cast; linarith)
    have h1_le : (1 : ℝ) ≤ (boxP2 X : ℝ) / (J : ℝ) := by
      rw [one_le_div hJ_pos]; exact hJ_le.trans (by exact_mod_cast (box_params_ge hX).2.1)
    linarith only [hsubR, h1_le, show (boxP2 X : ℝ) / (J : ℝ) + (boxP2 X : ℝ) / (J : ℝ) = 2 * (boxP2 X : ℝ) / (J : ℝ) by ring]
  have hper_j : ∀ j ∈ Finset.range J,
      |(allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
            binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) -
        ∑ b ∈ subRoughs X z₀ J j,
          if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0| ≤
      (if isBdy j then
        40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ)) + (2 * (boxP2 X : ℝ) / (J : ℝ)) / (K0 : ℝ)
       else
        (((subRight X J j : ℝ) - (subLeft X J j : ℝ)) / (K0 : ℝ)) *
          ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2) + 1 / (Real.log (X : ℝ)) ^ 50)) := by
    intro j hj
    have hjlt := Finset.mem_range.1 hj
    set L := subLeft X J j; set R := subRight X J j
    have hLR : L ≤ R := subLeft_le_subRight X J j
    have hR_le : R ≤ boxP2 X := subRight_le_boxP2 hX hJ hjlt
    have hL_ge : boxP1 X - 1 ≤ L := by have := boxP1_le_subLeft_add_one (H := J) (j := j) hX; omega
    have hL_pos : 1 ≤ L := by omega
    have hLR_pos : (0 : ℝ) < (L : ℝ) + (R : ℝ) := by exact_mod_cast (by omega : 0 < L + R)
    have hcard_le : ((subRoughs X z₀ J j).card : ℝ) ≤ (R : ℝ) - (L : ℝ) := by
      have hsub : subRoughs X z₀ J j ⊆ Finset.Icc (L + 1) R := fun b hb => by
        have := (mem_roughInterval_iff.1 hb); exact Finset.mem_Icc.2 ⟨this.1, this.2.1⟩
      have hc : (subRoughs X z₀ J j).card ≤ R - L := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      rw [← Nat.cast_sub hLR]; exact_mod_cast hc
    by_cases hB : isBdy j
    · rw [ite_eq_left hB]
      have hn_pos : 0 < n := by rcases hB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn_pos)
      have hterm1 : (allPrimesProd z₀ / ((L : ℝ) + (R : ℝ))) *
          max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
            binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) ≤
          40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ)) := by
        have hcoeff : allPrimesProd z₀ / ((L : ℝ) + (R : ℝ)) ≤ 1 / (boxP1 X : ℝ) := by
          have hden : (boxP1 X : ℝ) ≤ (L : ℝ) + (R : ℝ) := by
            have h1 : (boxP1 X : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast boxP1_le_subLeft_add_one (H := J) (j := j) hX
            have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1
            linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]
          exact div_le_div₀ zero_le_one hap1 hP1_pos hden
        have hhi_lo : binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
            binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) ≤
            Real.arcsin (min 1 ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ))) -
            Real.arcsin (min 1 ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ))) := by
          have h1 : binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) ≤
              Real.arcsin (min 1 ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ))) := min_le_left _ _
          have h2 : Real.arcsin (min 1 ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ))) ≤
              binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) := le_max_left _ _
          linarith
        have harc : Real.arcsin (min 1 ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ))) -
            Real.arcsin (min 1 ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ))) ≤
            3 * Real.sqrt (((R : ℝ) ^ 2 - (L : ℝ) ^ 2) / Real.sqrt (n : ℝ)) := by
          have h1 := arcsin_sub_le_three_sqrt (u := min 1 ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)))
            (v := min 1 ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)))
            (le_min zero_le_one (by positivity))
            (min_le_min_left 1 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR) 2) hr_pos.le))
            (min_le_left _ _)
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
          have hsub : min 1 ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)) - min 1 ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ≤
              (R : ℝ) ^ 2 / Real.sqrt (n : ℝ) - (L : ℝ) ^ 2 / Real.sqrt (n : ℝ) := by
            by_cases h1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 / Real.sqrt (n : ℝ)
            · have h2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 / Real.sqrt (n : ℝ) := h1.trans
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR) 2) hr_pos.le)
              rw [min_eq_left h1, min_eq_left h2, sub_self]
              exact sub_nonneg.2 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR) 2) hr_pos.le)
            · push Not at h1; rw [min_eq_right h1.le]; linarith [min_le_right (1 : ℝ) ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ))]
          exact hsub.trans_eq (sub_div _ _ _).symm
        have hr_ge : ((boxP1 X : ℝ) / 2) ^ 2 ≤ Real.sqrt (n : ℝ) := by
          have hL_half : (boxP1 X : ℝ) / 2 ≤ (L : ℝ) := by
            have h1 : (boxP1 X : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast boxP1_le_subLeft_add_one (H := J) (j := j) hX
            have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1
            linarith
          have hL4 : L ^ 4 ≤ n := by
            dsimp only [isBdy] at hB
            change (K0 ^ 2 + L ^ 4 < n ∧ n ≤ K0 ^ 2 + R ^ 4) ∨ (K1 ^ 2 + L ^ 4 < n ∧ n ≤ K1 ^ 2 + R ^ 4) at hB
            rcases hB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          have hrL2 : (L : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
            rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
            calc ((L : ℝ) ^ 2) ^ 2 = ((L ^ 4 : ℕ) : ℝ) := by push_cast; ring
              _ ≤ (n : ℝ) := by exact_mod_cast hL4
          exact (pow_le_pow_left₀ (by positivity) hL_half 2).trans hrL2
        have hP2_le : (boxP2 X : ℝ) ≤ 3 * (boxP1 X : ℝ) := by
          unfold boxP2 boxP1
          have h16 : 16 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 := hP1
          have hnat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ 3 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4) := by omega
          exact_mod_cast hnat
        have hfrac_le : ((R : ℝ) ^ 2 - (L : ℝ) ^ 2) / Real.sqrt (n : ℝ) ≤ 144 / (J : ℝ) := by
          have hnum : (R : ℝ) ^ 2 - (L : ℝ) ^ 2 ≤ 36 * (boxP1 X : ℝ) ^ 2 / (J : ℝ) := by
            have hsum : (L : ℝ) + (R : ℝ) ≤ 6 * (boxP1 X : ℝ) := by
              have hR2 : (R : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast hR_le
              have hL2 : (L : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast (hLR.trans hR_le)
              linarith
            have hd : (R : ℝ) - (L : ℝ) ≤ 6 * (boxP1 X : ℝ) / (J : ℝ) :=
              (hlen_le j hjlt).trans (div_le_div_of_nonneg_right (by linarith) hJ_pos.le)
            calc (R : ℝ) ^ 2 - (L : ℝ) ^ 2 = ((L : ℝ) + (R : ℝ)) * ((R : ℝ) - (L : ℝ)) := by ring
              _ ≤ (6 * (boxP1 X : ℝ)) * (6 * (boxP1 X : ℝ) / (J : ℝ)) :=
                  mul_le_mul hsum hd (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]) (by positivity)
              _ = 36 * (boxP1 X : ℝ) ^ 2 / (J : ℝ) := by ring
          calc ((R : ℝ) ^ 2 - (L : ℝ) ^ 2) / Real.sqrt (n : ℝ)
              ≤ (36 * (boxP1 X : ℝ) ^ 2 / (J : ℝ)) / (((boxP1 X : ℝ) / 2) ^ 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hr_ge
            _ = 144 / (J : ℝ) := by field_simp [hP1_pos.ne', hJ_pos.ne']; ring
        have h3rt : 3 * Real.sqrt (((R : ℝ) ^ 2 - (L : ℝ) ^ 2) / Real.sqrt (n : ℝ)) ≤ 40 / Real.sqrt (J : ℝ) := by
          calc 3 * Real.sqrt (((R : ℝ) ^ 2 - (L : ℝ) ^ 2) / Real.sqrt (n : ℝ))
              ≤ 3 * Real.sqrt (144 / (J : ℝ)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac_le) (by norm_num)
            _ = 3 * (Real.sqrt 144 / Real.sqrt (J : ℝ)) := by rw [Real.sqrt_div (by norm_num)]
            _ = 36 / Real.sqrt (J : ℝ) := by rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
            _ ≤ 40 / Real.sqrt (J : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
        have hmax_le : max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
            binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) ≤ 40 / Real.sqrt (J : ℝ) :=
          max_le (by positivity) (hhi_lo.trans (harc.trans h3rt))
        calc (allPrimesProd z₀ / ((L : ℝ) + (R : ℝ))) * max 0 _
            ≤ (1 / (boxP1 X : ℝ)) * (40 / Real.sqrt (J : ℝ)) := mul_le_mul hcoeff hmax_le (le_max_left _ _) (by positivity)
          _ = 40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ)) := by ring
      have hterm2 : ∑ b ∈ subRoughs X z₀ J j,
          (if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0) ≤
          (2 * (boxP2 X : ℝ) / (J : ℝ)) / (K0 : ℝ) := by
        have hle_k0 : ∀ b ∈ subRoughs X z₀ J j,
            (if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0) ≤ 1 / (K0 : ℝ) := by
          intro b _
          split_ifs with hcond
          · have hge : (K0 : ℝ) ≤ Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) := by
              rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
              have hnat : K0 ^ 2 ≤ n - b ^ 4 := by omega
              exact_mod_cast hnat
            exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < K0)) hge
          · positivity
        calc ∑ b ∈ subRoughs X z₀ J j, _
            ≤ ∑ _b ∈ subRoughs X z₀ J j, (1 / (K0 : ℝ)) := Finset.sum_le_sum hle_k0
          _ = ((subRoughs X z₀ J j).card : ℝ) * (1 / (K0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (boxP2 X : ℝ) / (J : ℝ)) * (1 / (K0 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hcard_le.trans (hlen_le j hjlt)) (by positivity)
          _ = (2 * (boxP2 X : ℝ) / (J : ℝ)) / (K0 : ℝ) := by ring
      have h1_nn : 0 ≤ (allPrimesProd z₀ / ((L : ℝ) + (R : ℝ))) * max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
          binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) :=
        mul_nonneg (div_nonneg (allPrimesProd_pos z₀).le (by positivity)) (le_max_left _ _)
      have h2_nn : 0 ≤ ∑ b ∈ subRoughs X z₀ J j,
          (if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]; exact add_le_add hterm1 hterm2)
    · rw [ite_eq_right hB]
      have hcase : n ≤ K0 ^ 2 + L ^ 4 ∨ K1 ^ 2 + R ^ 4 < n ∨ (K0 ^ 2 + R ^ 4 < n ∧ n ≤ K1 ^ 2 + L ^ 4) := by
        dsimp only [isBdy] at hB
        change ¬ ((K0 ^ 2 + L ^ 4 < n ∧ n ≤ K0 ^ 2 + R ^ 4) ∨ (K1 ^ 2 + L ^ 4 < n ∧ n ≤ K1 ^ 2 + R ^ 4)) at hB
        push Not at hB
        have hK01 : K0 ^ 2 ≤ K1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hLR4 : L ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hLR 4
        by_cases h1 : n ≤ K0 ^ 2 + L ^ 4
        · exact Or.inl h1
        · by_cases h2 : K1 ^ 2 + R ^ 4 < n
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      rcases hcase with hlow | hhigh | ⟨hint_lo, hint_hi⟩
      · have hzero1 : max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
            binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) = 0 := by
          refine max_eq_left (sub_nonpos.2 ?_)
          by_cases hn0 : n = 0
          · subst hn0; unfold binAngleHi binAngleLo
            simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, min_eq_right zero_le_one, Real.arcsin_zero, Real.arccos_zero]
            exact le_trans (min_le_left _ _) (le_trans (by linarith [Real.pi_pos]) (le_max_right _ _))
          · have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
            have hge : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((L : ℝ) ^ 2) ^ 2 + (2 * (boxK0Cut X : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]
              have hcast : ((K0 ^ 2 + L ^ 4 : ℕ) : ℝ) = ((L : ℝ) ^ 2) ^ 2 + (2 * (boxK0Cut X : ℝ)) ^ 2 := by dsimp [K0]; push_cast; ring
              rw [← hcast]; exact_mod_cast hlow
            unfold binAngleHi binAngleLo
            exact le_trans (min_le_right _ _)
              ((arccos_min_le_arcsin_min_of_le_sq_add (by positivity) (by positivity) hr_pos hge).trans (le_max_left _ _))
        have hzero2 : ∑ b ∈ subRoughs X z₀ J j,
            (if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have hbL : L < b := by have := (mem_roughInterval_iff.1 hb).1; omega
            have hb4 : L ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hbL.le 4
            rw [ite_eq_right]; intro h; omega
        rw [hzero1, mul_zero, hzero2, sub_zero, abs_zero]
        exact mul_nonneg (div_nonneg (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]) (Nat.cast_nonneg _)) (by positivity)
      · have hzero1 : max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
            binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) = 0 := by
          refine max_eq_left (sub_nonpos.2 ?_)
          have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
          have hle : ((R : ℝ) ^ 2) ^ 2 + (2 * (boxK X : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
            have hcast : ((K1 ^ 2 + R ^ 4 : ℕ) : ℝ) = ((R : ℝ) ^ 2) ^ 2 + (2 * (boxK X : ℝ)) ^ 2 := by dsimp [K1]; push_cast; ring
            rw [← hcast]; exact_mod_cast hhigh.le
          unfold binAngleHi binAngleLo
          exact le_trans (min_le_left _ _)
            ((arcsin_min_le_arccos_min_of_sq_add_le (by positivity) (by positivity) hr_pos hle).trans (le_max_right _ _))
        have hzero2 : ∑ b ∈ subRoughs X z₀ J j,
            (if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have hbR : b ≤ R := (mem_roughInterval_iff.1 hb).2.1
            have hb4 : b ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hbR 4
            rw [ite_eq_right]; intro h; omega
        rw [hzero1, mul_zero, hzero2, sub_zero, abs_zero]
        exact mul_nonneg (div_nonneg (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]) (Nat.cast_nonneg _)) (by positivity)
      · -- Strictly interior bin: K0^2 + R^4 < n <= K1^2 + L^4
        have hn_pos : 0 < n := by omega
        have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn_pos)
        have hR2_lt : (R : ℝ) ^ 2 / Real.sqrt (n : ℝ) < 1 := by
          rw [div_lt_one hr_pos]
          have h1 : ((R : ℝ) ^ 2) ^ 2 < (n : ℝ) := by
            calc ((R : ℝ) ^ 2) ^ 2 = ((R ^ 4 : ℕ) : ℝ) := by push_cast; ring
              _ < (n : ℝ) := by exact_mod_cast (by omega : R ^ 4 < n)
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 2)]
          exact Real.sqrt_lt_sqrt (by positivity) h1
        have hL2_le_R2 : (L : ℝ) ^ 2 / Real.sqrt (n : ℝ) ≤ (R : ℝ) ^ 2 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hLR) 2) hr_pos.le
        have hL2_lt : (L : ℝ) ^ 2 / Real.sqrt (n : ℝ) < 1 := lt_of_le_of_lt hL2_le_R2 hR2_lt
        have hlo_eq : binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) = Real.arcsin ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) := by
          unfold binAngleLo
          have hge : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((L : ℝ) ^ 2) ^ 2 + (2 * (boxK X : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
            have hcast : ((K1 ^ 2 + L ^ 4 : ℕ) : ℝ) = ((L : ℝ) ^ 2) ^ 2 + (2 * (boxK X : ℝ)) ^ 2 := by dsimp [K1]; push_cast; ring
            rw [← hcast]; exact_mod_cast hint_hi
          change max (Real.arcsin (min 1 ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)))) _ = _
          rw [max_eq_left (arccos_min_le_arcsin_min_of_le_sq_add (by positivity) (by positivity) hr_pos hge), min_eq_right hL2_lt.le]
        have hhi_eq : binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) = Real.arcsin ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)) := by
          unfold binAngleHi
          have hle : ((R : ℝ) ^ 2) ^ 2 + (2 * (boxK0Cut X : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
            have hcast : ((K0 ^ 2 + R ^ 4 : ℕ) : ℝ) = ((R : ℝ) ^ 2) ^ 2 + (2 * (boxK0Cut X : ℝ)) ^ 2 := by dsimp [K0]; push_cast; ring
            rw [← hcast]; exact_mod_cast hint_lo.le
          change min (Real.arcsin (min 1 ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)))) _ = _
          rw [min_eq_left (arcsin_min_le_arccos_min_of_sq_add_le (by positivity) (by positivity) hr_pos hle), min_eq_right hR2_lt.le]
        rw [hlo_eq, hhi_eq, max_eq_right (sub_nonneg.2 (Real.arcsin_le_arcsin hL2_le_R2))]
        obtain ⟨hmvt_lo, hmvt_hi⟩ := arcsin_sub_bounds_mvt (by positivity) hL2_le_R2 hR2_lt
        have hrtL : Real.sqrt (n : ℝ) * Real.sqrt (1 - ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ^ 2) = Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
          congr 1; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          field_simp [(by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ)).ne']
        have hrtR : Real.sqrt (n : ℝ) * Real.sqrt (1 - ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ^ 2) = Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
          congr 1; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          field_simp [(by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ)).ne']
        have hR4_lt_n : (R : ℝ) ^ 4 < (n : ℝ) := by exact_mod_cast (by omega : R ^ 4 < n)
        have hL4_lt_n : (L : ℝ) ^ 4 < (n : ℝ) := by
          have : L ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hLR 4
          exact_mod_cast (by omega : L ^ 4 < n)
        have hK0_le_rtR : (K0 : ℝ) ≤ Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]
          have : ((K0 ^ 2 + R ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hint_lo.le
          push_cast at this; linarith
        have hrtR_le_rtL : Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) ≤ Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) :=
          Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) (show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR) 4])
        have hrtR_pos : 0 < Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < K0)) hK0_le_rtR
        have hrtL_pos : 0 < Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) := lt_of_lt_of_le hrtR_pos hrtR_le_rtL
        set A := allPrimesProd z₀ * ((R : ℝ) - (L : ℝ))
        set C := ((subRoughs X z₀ J j).card : ℝ)
        set termC := (allPrimesProd z₀ / ((L : ℝ) + (R : ℝ))) *
          (Real.arcsin ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)) - Real.arcsin ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)))
        set termB := ∑ b ∈ subRoughs X z₀ J j,
          if K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 then 1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ) else 0
        have hC_bounds : A / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) ≤ termC ∧ termC ≤ A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
          have hsub_eq : (R : ℝ) ^ 2 / Real.sqrt (n : ℝ) - (L : ℝ) ^ 2 / Real.sqrt (n : ℝ) =
              ((L : ℝ) + (R : ℝ)) * ((R : ℝ) - (L : ℝ)) / Real.sqrt (n : ℝ) := by ring
          have hdenL_ne : Real.sqrt (1 - ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ^ 2) ≠ 0 := by
            intro h0; have := mul_eq_zero_of_right (Real.sqrt (n : ℝ)) h0; rw [hrtL] at this; exact hrtL_pos.ne' this
          have hdenR_ne : Real.sqrt (1 - ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ^ 2) ≠ 0 := by
            intro h0; have := mul_eq_zero_of_right (Real.sqrt (n : ℝ)) h0; rw [hrtR] at this; exact hrtR_pos.ne' this
          constructor
          · calc A / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)
                = (allPrimesProd z₀ / ((L : ℝ) + (R : ℝ))) *
                    (((R : ℝ) ^ 2 / Real.sqrt (n : ℝ) - (L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) /
                      Real.sqrt (1 - ((L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ^ 2)) := by
                  rw [← hrtL, hsub_eq]; dsimp only [A]; field_simp [hLR_pos.ne', hr_pos.ne', hdenL_ne]
              _ ≤ termC := mul_le_mul_of_nonneg_left hmvt_lo (div_nonneg (allPrimesProd_pos z₀).le hLR_pos.le)
          · calc termC
                ≤ (allPrimesProd z₀ / ((L : ℝ) + (R : ℝ))) *
                    (((R : ℝ) ^ 2 / Real.sqrt (n : ℝ) - (L : ℝ) ^ 2 / Real.sqrt (n : ℝ)) /
                      Real.sqrt (1 - ((R : ℝ) ^ 2 / Real.sqrt (n : ℝ)) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hmvt_hi (div_nonneg (allPrimesProd_pos z₀).le hLR_pos.le)
              _ = A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
                  rw [← hrtR, hsub_eq]; dsimp only [A]; field_simp [hLR_pos.ne', hr_pos.ne', hdenR_ne]
        have hB_bounds : C / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) ≤ termB ∧ termB ≤ C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
          have hcond_all : ∀ b ∈ subRoughs X z₀ J j, K0 ^ 2 + b ^ 4 < n ∧ n ≤ K1 ^ 2 + b ^ 4 := fun b hb => by
            have h1 : L < b := by have := (mem_roughInterval_iff.1 hb).1; omega
            have h2 : b ≤ R := (mem_roughInterval_iff.1 hb).2.1
            have h3 : L ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left h1.le 4
            have h4 : b ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left h2 4
            omega
          have htermB_eq : termB = ∑ b ∈ subRoughs X z₀ J j, 1 / Real.sqrt ((n : ℝ) - (b : ℝ) ^ 4) := by
            dsimp only [termB]; refine Finset.sum_congr rfl fun b hb => ?_
            rw [ite_eq_left (hcond_all b hb)]
            have hb4 : b ^ 4 ≤ n := by have := (hcond_all b hb).1; omega
            rw [Nat.cast_sub hb4, Nat.cast_pow]
          rw [htermB_eq]; constructor
          · calc C / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)
                = ∑ _b ∈ subRoughs X z₀ J j, (1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C]; ring
              _ ≤ ∑ b ∈ subRoughs X z₀ J j, 1 / Real.sqrt ((n : ℝ) - (b : ℝ) ^ 4) := Finset.sum_le_sum fun b hb => by
                  have hbL : (L : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := (mem_roughInterval_iff.1 hb).1; omega : L ≤ b)
                  have hbR : (b : ℝ) ≤ (R : ℝ) := by exact_mod_cast (mem_roughInterval_iff.1 hb).2.1
                  have hb4_lt : (b : ℝ) ^ 4 < (n : ℝ) := lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) hbR 4) hR4_lt_n
                  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith))
                    (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hbL 4]))
          · calc ∑ b ∈ subRoughs X z₀ J j, 1 / Real.sqrt ((n : ℝ) - (b : ℝ) ^ 4)
                ≤ ∑ _b ∈ subRoughs X z₀ J j, (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) := Finset.sum_le_sum fun b hb => by
                  have hbR : (b : ℝ) ≤ (R : ℝ) := by exact_mod_cast (mem_roughInterval_iff.1 hb).2.1
                  exact one_div_le_one_div_of_le hrtR_pos
                    (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hbR 4]))
              _ = C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C]; ring
        have htri : |termC - termB| ≤
            (A + C) * (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) +
            |A - C| / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
          have h1 : |termC - A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)| ≤
              A * (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) := by
            rw [abs_of_nonpos (by linarith [hC_bounds.2])]
            linarith [hC_bounds.1, show A * (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) =
              A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - A / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) by ring]
          have h2 : |C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - termB| ≤
              C * (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) := by
            rw [abs_of_nonneg (by linarith [hB_bounds.2])]
            linarith [hB_bounds.1, show C * (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) =
              C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - C / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) by ring]
          have h3 : |A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)| =
              |A - C| / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by
            rw [← sub_div, abs_div, abs_of_pos hrtR_pos]
          have hdecomp : termC - termB = (termC - A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) +
              ((A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) +
                (C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - termB)) := by ring
          rw [hdecomp]
          have ha1 := abs_add_le (termC - A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4))
            ((A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) +
              (C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - termB))
          have ha2 := abs_add_le (A / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4))
            (C / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - termB)
          linarith only [ha1, ha2, h1, h2, h3]
        have hAC_le : A + C ≤ 2 * ((R : ℝ) - (L : ℝ)) := by
          have hA : A ≤ (R : ℝ) - (L : ℝ) := mul_le_of_le_one_left (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]) hap1
          linarith
        have hAC_diff : |A - C| ≤ ((R : ℝ) - (L : ℝ)) / (Real.log (X : ℝ)) ^ 50 := by
          by_cases hRL : (R : ℝ) - (L : ℝ) = 0
          · have hLReq : L = R := by exact_mod_cast (by linarith : (L : ℝ) = (R : ℝ))
            have hC0 : C = 0 := by
              have hle : C ≤ 0 := by linarith
              linarith [Nat.cast_nonneg (α := ℝ) (subRoughs X z₀ J j).card]
            have hA0 : A = 0 := by dsimp only [A]; rw [hRL, mul_zero]
            rw [hA0, hC0, hRL, sub_self, abs_zero, zero_div]
          · have hRL_pos : 0 < (R : ℝ) - (L : ℝ) := lt_of_le_of_ne (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]) (Ne.symm hRL)
            have hb := hbrun j hj
            rw [abs_sub_comm] at hb
            have hmul := mul_le_mul_of_nonneg_right hb hRL_pos.le
            have hL_eq : |A - C| = |allPrimesProd z₀ - C / ((R : ℝ) - (L : ℝ))| * ((R : ℝ) - (L : ℝ)) := by
              rw [show |allPrimesProd z₀ - C / ((R : ℝ) - (L : ℝ))| * ((R : ℝ) - (L : ℝ)) =
                |allPrimesProd z₀ - C / ((R : ℝ) - (L : ℝ))| * |(R : ℝ) - (L : ℝ)| by rw [abs_of_pos hRL_pos],
                ← abs_mul]
              congr 1; dsimp only [A]; field_simp [hRL_pos.ne']
            rw [hL_eq]; exact hmul.trans_eq (by ring)
        have hgap : 1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) ≤
            (4 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 3) := by
          have hdiff_id : 1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) =
              ((R : ℝ) ^ 4 - (L : ℝ) ^ 4) /
                (Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) * Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) *
                  (Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) + Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4))) := by
            have hsum_pos : 0 < Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) + Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by positivity
            have hsq : (Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) - Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) *
                (Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) + Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) = (R : ℝ) ^ 4 - (L : ℝ) ^ 4 := by
              rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
            field_simp [hrtR_pos.ne', hrtL_pos.ne', hsum_pos.ne']; linarith
          have hnum4 : (R : ℝ) ^ 4 - (L : ℝ) ^ 4 ≤ 8 * (boxP2 X : ℝ) ^ 4 / (J : ℝ) := by
            have hR2 : (R : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast hR_le
            have hL2 : (L : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast (hLR.trans hR_le)
            have hfac : (R : ℝ) ^ 4 - (L : ℝ) ^ 4 = ((R : ℝ) - (L : ℝ)) * (((R : ℝ) + (L : ℝ)) * ((R : ℝ) ^ 2 + (L : ℝ) ^ 2)) := by ring
            have hcub : ((R : ℝ) + (L : ℝ)) * ((R : ℝ) ^ 2 + (L : ℝ) ^ 2) ≤ 4 * (boxP2 X : ℝ) ^ 3 := by
              have h1 : (R : ℝ) + (L : ℝ) ≤ 2 * (boxP2 X : ℝ) := by linarith
              have h2 : (R : ℝ) ^ 2 + (L : ℝ) ^ 2 ≤ 2 * (boxP2 X : ℝ) ^ 2 := by
                have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hR2 2
                have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) hL2 2
                linarith
              calc _ ≤ (2 * (boxP2 X : ℝ)) * (2 * (boxP2 X : ℝ) ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = 4 * (boxP2 X : ℝ) ^ 3 := by ring
            calc (R : ℝ) ^ 4 - (L : ℝ) ^ 4
                ≤ (2 * (boxP2 X : ℝ) / (J : ℝ)) * (4 * (boxP2 X : ℝ) ^ 3) := by
                  rw [hfac]; exact mul_le_mul (hlen_le j hjlt) hcub (by positivity) (by positivity)
              _ = 8 * (boxP2 X : ℝ) ^ 4 / (J : ℝ) := by ring
          have hden3 : 2 * (K0 : ℝ) ^ 3 ≤ Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) * Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) *
              (Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) + Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)) := by
            have hK0_L : (K0 : ℝ) ≤ Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) := hK0_le_rtR.trans hrtR_le_rtL
            have hprod : (K0 : ℝ) ^ 2 ≤ Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) * Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) := by
              rw [sq]; exact mul_le_mul hK0_le_rtR hK0_L (Nat.cast_nonneg _) hrtR_pos.le
            have hsum2 : 2 * (K0 : ℝ) ≤ Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) + Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) := by linarith
            calc 2 * (K0 : ℝ) ^ 3 = (K0 : ℝ) ^ 2 * (2 * (K0 : ℝ)) := by ring
              _ ≤ _ := mul_le_mul hprod hsum2 (by positivity) (by positivity)
          rw [hdiff_id]
          calc ((R : ℝ) ^ 4 - (L : ℝ) ^ 4) / _
              ≤ (8 * (boxP2 X : ℝ) ^ 4 / (J : ℝ)) / (2 * (K0 : ℝ) ^ 3) :=
                div_le_div₀ (by positivity) hnum4 (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * (K0 : ℝ) ^ 3)) hden3
            _ = (4 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 3) := by
                have hK0ne : (K0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : K0 ≠ 0)
                field_simp [hJ_pos.ne', hK0ne]; ring
        have hpart1 : (A + C) * (1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4)) ≤
            (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) * ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2)) := by
          have hgap_nn : 0 ≤ 1 / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) - 1 / Real.sqrt ((n : ℝ) - (L : ℝ) ^ 4) :=
            sub_nonneg.2 (one_div_le_one_div_of_le hrtR_pos hrtR_le_rtL)
          calc (A + C) * _
              ≤ (2 * ((R : ℝ) - (L : ℝ))) * ((4 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 3)) :=
                mul_le_mul hAC_le hgap hgap_nn (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR])
            _ = (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) * ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2)) := by
                have hK0ne : (K0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : K0 ≠ 0)
                field_simp [hJ_pos.ne', hK0ne]; ring
        have hpart2 : |A - C| / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4) ≤
            (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50) := by
          calc |A - C| / Real.sqrt ((n : ℝ) - (R : ℝ) ^ 4)
              ≤ (((R : ℝ) - (L : ℝ)) / (Real.log (X : ℝ)) ^ 50) / (K0 : ℝ) :=
                div_le_div₀ (div_nonneg (by linarith [show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hLR]) (by positivity))
                  hAC_diff (by exact_mod_cast (by omega : 0 < K0)) hK0_le_rtR
            _ = (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50) := by ring
        calc |termC - termB| ≤ _ := htri
          _ ≤ (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) * ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2)) +
              (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50) := add_le_add hpart1 hpart2
          _ = (((R : ℝ) - (L : ℝ)) / (K0 : ℝ)) *
              ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2) + 1 / (Real.log (X : ℝ)) ^ 50) := by ring
  refine (Finset.sum_le_sum hper_j).trans ?_
  have hsplit : ∑ j ∈ Finset.range J,
        (if isBdy j then
          40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ)) + (2 * (boxP2 X : ℝ) / (J : ℝ)) / (K0 : ℝ)
         else
          (((subRight X J j : ℝ) - (subLeft X J j : ℝ)) / (K0 : ℝ)) *
            ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2) + 1 / (Real.log (X : ℝ)) ^ 50)) ≤
      (∑ j ∈ Finset.range J,
        (((subRight X J j : ℝ) - (subLeft X J j : ℝ)) / (K0 : ℝ)) *
          ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2) + 1 / (Real.log (X : ℝ)) ^ 50)) +
      (∑ _j ∈ (Finset.range J).filter isBdy,
        (40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ)) + (2 * (boxP2 X : ℝ) / (J : ℝ)) / (K0 : ℝ))) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hnn1 : 0 ≤ (((subRight X J j : ℝ) - (subLeft X J j : ℝ)) / (K0 : ℝ)) *
        ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (K0 : ℝ) ^ 2) + 1 / (Real.log (X : ℝ)) ^ 50) :=
      mul_nonneg (div_nonneg (by linarith [show (subLeft X J j : ℝ) ≤ (subRight X J j : ℝ) by exact_mod_cast subLeft_le_subRight X J j]) (Nat.cast_nonneg _)) (by positivity)
    split_ifs <;> linarith
  refine hsplit.trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_mul, ← Finset.sum_div]
    have htel : ∑ j ∈ Finset.range J, ((subRight X J j : ℝ) - (subLeft X J j : ℝ)) =
        (subLeft X J J : ℝ) - (subLeft X J 0 : ℝ) := by
      have : ∀ j, (subRight X J j : ℝ) - (subLeft X J j : ℝ) = (subLeft X J (j + 1) : ℝ) - (subLeft X J j : ℝ) :=
        fun j => by rw [subRight_eq_subLeft_succ]
      simp_rw [this]; exact Finset.sum_range_sub (fun j => (subLeft X J j : ℝ)) J
    have htel_le : (subLeft X J J : ℝ) - (subLeft X J 0 : ℝ) ≤ (boxP2 X : ℝ) := by
      have hJeq : subLeft X J J = boxP2 X := by
        unfold subLeft; rw [Nat.mul_div_cancel_left _ (by omega : 0 < J)]
        have := box_params_ge hX; omega
      rw [hJeq]; linarith [Nat.cast_nonneg (α := ℝ) (subLeft X J 0)]
    rw [htel]; dsimp only [K0]; push_cast
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htel_le (by positivity)) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [K0]; push_cast
    have hcard_bdy : ((Finset.range J).filter isBdy).card ≤ 2 := by
      set B1 := (Finset.range J).filter (fun j => K0 ^ 2 + (subLeft X J j) ^ 4 < n ∧ n ≤ K0 ^ 2 + (subRight X J j) ^ 4)
      set B2 := (Finset.range J).filter (fun j => K1 ^ 2 + (subLeft X J j) ^ 4 < n ∧ n ≤ K1 ^ 2 + (subRight X J j) ^ 4)
      have hsub : (Finset.range J).filter isBdy ⊆ B1 ∪ B2 := fun j hj => by
        rcases Finset.mem_filter.1 hj with ⟨hjR, h1 | h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hjR, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hjR, h2⟩)
      have hmono_L : ∀ {a b : ℕ}, a < b → subRight X J a ≤ subLeft X J b := fun {a b} hab => by
        unfold subRight subLeft
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hab)) _
      have hB1_le1 : B1.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        rcases (Finset.mem_filter.1 ha).2 with ⟨ha1, ha2⟩
        rcases (Finset.mem_filter.1 hb).2 with ⟨hb1, hb2⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso; have := Nat.pow_le_pow_left (hmono_L hlt) 4; omega
        · rfl
        · exfalso; have := Nat.pow_le_pow_left (hmono_L hgt) 4; omega
      have hB2_le1 : B2.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        rcases (Finset.mem_filter.1 ha).2 with ⟨ha1, ha2⟩
        rcases (Finset.mem_filter.1 hb).2 with ⟨hb1, hb2⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso; have := Nat.pow_le_pow_left (hmono_L hlt) 4; omega
        · rfl
        · exfalso; have := Nat.pow_le_pow_left (hmono_L hgt) 4; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (by omega))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_bdy) (by positivity)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private lemma coarseAngleProfile_sub_four_boxProfileWeight_sum_le :
    ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
        let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
        ∀ (M : ℕ) (α β : ℕ → ℝ),
          Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
          M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
          TypeIIAlphaSpec X M α → (∀ r, |β r| ≤ 1) →
          (∀ r, β r ≠ 0 → ∀ p, Nat.Prime p → p < z₁ → ¬ p ∣ r) →
          ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            |α d| * |β m| * (rhoCM (d * m) : ℝ) *
              |coarseAngleProfile X z₀ J (d * m) - 4 * boxProfileWeight X z₀ (d * m)| ≤
            ((1 : ℝ) / 64) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
  intro δ hδ hδ_le
  obtain ⟨X_br, hXbr100, hXbr⟩ := subRoughs_density_approx
  obtain ⟨X_l1, hXl1⟩ := Filter.eventually_atTop.1
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (120 : ℝ)) (s := (1 : ℝ) / 100) (by norm_num))
  obtain ⟨X_l2, hXl2⟩ := Filter.eventually_atTop.1
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (40 : ℝ)) (s := (1 : ℝ) / 200) (by norm_num))
  let C_log : ℝ := max 10000000000 (cTwo405 * 100000000)
  let X₀ : ℕ := max (max (max X_br 100000) (Nat.ceil (max X_l1 X_l2) + 1)) (Nat.ceil (Real.exp C_log) + 1)
  refine ⟨X₀, le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun X hX => ?_⟩
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hXbr_le : X_br ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  set Lr := Real.log (X : ℝ)
  have hlog_C : C_log ≤ Lr := by
    have h1 : Real.exp C_log ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog_ge : (10000000000 : ℝ) ≤ Lr := (le_max_left _ _).trans hlog_C
  have hlog_pos : 0 < Lr := by linarith only [hlog_ge]
  have hXl1' : Lr ^ (120 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
    hXl1 (X : ℝ) ((le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))))))
  have hXl2' : Lr ^ (40 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) :=
    hXl2 (X : ℝ) ((le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))))))
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    unfold boxP1
    have hx4 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (16 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (16 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact h1.trans (hXl2'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := Nat.sub_one_lt_floor _
    have hdiv : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℕ) : ℝ) / 4 - 1 < ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) < 4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 + 1) := by omega
      have hR : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) < 4 * (((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    linarith
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
    unfold boxP2
    exact (Nat.cast_div_le (m := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (n := 2)).trans
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
  have hK_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (boxK X : ℝ) := by
    unfold boxK
    have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) - 1 < (Nat.sqrt X : ℝ) := by
      have h1 : X < (Nat.sqrt X + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
      have h2 : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by exact_mod_cast h1
      have h3 : (X : ℝ) ^ ((1 : ℝ) / 2) < (Nat.sqrt X : ℝ) + 1 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]; exact h2
      linarith
    have hx2 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (16 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (16 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact h1.trans (hXl2'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    have hdiv : (Nat.sqrt X : ℝ) / 4 - 1 < ((Nat.sqrt X / 4 : ℕ) : ℝ) := by
      have : Nat.sqrt X < 4 * (Nat.sqrt X / 4 + 1) := by omega
      have hR : (Nat.sqrt X : ℝ) < 4 * (((Nat.sqrt X / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    linarith
  have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / 4 := by
    unfold boxK
    have hsq : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le X)
    exact (Nat.cast_div_le (m := Nat.sqrt X) (n := 4)).trans (div_le_div_of_nonneg_right hsq (by norm_num))
  have hP1_16 : 16 ≤ boxP1 X := by
    have h1 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by
      have h128 : (128 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have ha : (128 : ℝ) ≤ Lr ^ (40 : ℝ) := by
          rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact (by linarith only [hlog_ge] : (128 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
        exact ha.trans (hXl2'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
      linarith only [hP1_ge, h128]
    exact_mod_cast h1
  have hJ_ge : Lr ^ 118 / 2 ≤ (J : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Lr ^ 118)
    have h2 : (2 : ℝ) ≤ Lr ^ 118 := (by linarith only [hlog_ge] : (2 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
    exact (by linarith only [hfl, h2] : Lr ^ 118 / 2 ≤ (Nat.floor (Lr ^ 118) : ℝ))
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ (J : ℝ) := by
      have h2 : (2 : ℝ) ≤ Lr ^ 118 := (by linarith only [hlog_ge] : (2 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      linarith only [hJ_ge, h2]
    exact_mod_cast this
  have hJ_le50 : (J : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    have h1 : Lr ^ (118 : ℕ) ≤ Lr ^ (120 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge]) (by norm_num)
    exact h1.trans (hXl1'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
  have hJ_leP1 : (J : ℝ) ≤ (boxP1 X : ℝ) := by
    refine hJ_le50.trans (le_trans ?_ hP1_ge)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h8 : (8 : ℝ) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) := by
      have ha : (8 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (8 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans (hXl2'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    calc (X : ℝ) ^ ((1 : ℝ) / 50) * 8 ≤ (X : ℝ) ^ ((1 : ℝ) / 50) * (X : ℝ) ^ ((23 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hK0Cut_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / (16 * Lr ^ 36) ≤ (boxK0Cut X : ℝ) := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) ≤ (boxK X : ℝ) / Lr ^ 36 := by
      rw [show (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) = ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) / Lr ^ 36 by ring]
      exact div_le_div_of_nonneg_right hK_ge (by positivity)
    have hbig : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) := by
      rw [le_div_iff₀ (by positivity)]
      have h36 : 16 * Lr ^ (36 : ℕ) ≤ Lr ^ (40 : ℝ) := by
        have h4 : (16 : ℝ) ≤ Lr ^ (4 : ℕ) := (by linarith only [hlog_ge] : (16 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
        rw [show (40 : ℝ) = ((36 + 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
        exact (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Lr ^ 36)).trans_eq' (by ring)
      have hx : (X : ℝ) ^ ((1 : ℝ) / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [h36, hXl2', hx]
    have hfl := Nat.sub_one_lt_floor ((boxK X : ℝ) / Lr ^ 36)
    have hle_max : (Nat.floor ((boxK X : ℝ) / Lr ^ 36) : ℝ) ≤ (boxK0Cut X : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith only [h1, hbig, hfl, hle_max, show (X : ℝ) ^ ((1 : ℝ) / 2) / (16 * Lr ^ 36) = ((X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36)) / 2 by ring]
  have hK0Cut_le : (boxK0Cut X : ℝ) ≤ (boxK X : ℝ) / Lr ^ 36 := by
    have hge1 : 1 ≤ Nat.floor ((boxK X : ℝ) / Lr ^ 36) := by
      have : (1 : ℝ) ≤ (boxK X : ℝ) / Lr ^ 36 := by
        have h36 : 8 * Lr ^ (36 : ℕ) ≤ Lr ^ (40 : ℝ) := by
          have h4 : (8 : ℝ) ≤ Lr ^ (4 : ℕ) := (by linarith only [hlog_ge] : (8 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
          rw [show (40 : ℝ) = ((36 + 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
          exact (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Lr ^ 36)).trans_eq' (by ring)
        rw [one_le_div (by positivity)]
        have hx : (X : ℝ) ^ ((1 : ℝ) / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        linarith only [h36, hXl2', hx, hK_ge]
      exact Nat.le_floor this
    have heq : boxK0Cut X = Nat.floor ((boxK X : ℝ) / Lr ^ 36) := max_eq_right hge1
    rw [heq]; exact Nat.floor_le (by positivity)
  have hK0Cut_le_K : boxK0Cut X ≤ boxK X := by
    have hR : (boxK0Cut X : ℝ) ≤ (boxK X : ℝ) := hK0Cut_le.trans (div_le_self (Nat.cast_nonneg _)
      (by exact (by linarith only [hlog_ge] : (1 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))))
    exact_mod_cast hR
  have hK0_le_K0Cut : boxK0 X ≤ boxK0Cut X := by
    unfold boxK0
    refine max_le (le_max_left 1 _) (le_trans (min_le_right _ _) ?_)
    have hR : (Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) : ℝ) ≤ (boxK0Cut X : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans (le_trans ?_ hK0Cut_ge)
      rw [le_div_iff₀ (by positivity)]
      have h36 : 16 * Lr ^ (36 : ℕ) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) := by
        have h4 : (16 : ℝ) ≤ Lr ^ (4 : ℕ) := (by linarith only [hlog_ge] : (16 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
        have h40 : 16 * Lr ^ (36 : ℕ) ≤ Lr ^ (40 : ℝ) := by
          rw [show (40 : ℝ) = ((36 + 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
          exact (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Lr ^ 36)).trans_eq' (by ring)
        exact h40.trans (hXl2'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
      calc (X : ℝ) ^ ((48 : ℝ) / 100) * (16 * Lr ^ 36)
          ≤ (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 50) := mul_le_mul_of_nonneg_left h36 (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact_mod_cast hR
  have hz1_ge3 : 3 ≤ z₁ := by
    have : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have ha : (3 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (3 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans hXl2'
    exact Nat.le_floor this
  have h2X_lt_z1 : 2 * X < z₁ ^ 201 := by
    have h2_202 : cTwo202 < (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have hc : cTwo202 < cTwo405 := by
        unfold cTwo202 cTwo405; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have h1 : cTwo405 < Lr ^ (40 : ℝ) := by
        have hC := (le_max_right _ _).trans hlog_C
        have hpos := cTwo_pos.2.1
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact lt_of_lt_of_le (by linarith only [hC, hpos]) (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact (hc.trans h1).trans_le hXl2'
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 200))
    have hge10 : (10 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have ha : (10 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (10 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans hXl2'
    have hhalf : (X : ℝ) ^ ((1 : ℝ) / 200) / 2 < (z₁ : ℝ) := by linarith only [hfl, hge10]
    have hpow : ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) < (z₁ : ℝ) ^ (201 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hhalf (by norm_num)
    have h2X_ltR : 2 * (X : ℝ) < ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX_pos.le]
      rw [show (1 : ℝ) / 200 * (201 : ℝ) = 1 + (1 : ℝ) / 200 by norm_num, Real.rpow_add hX_pos, Real.rpow_one, lt_div_iff₀ (by positivity)]
      have h202_eq : 2 * (2 : ℝ) ^ (201 : ℝ) = cTwo202 := by
        unfold cTwo202; rw [show (202 : ℝ) = 1 + (201 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
      linarith [mul_lt_mul_of_pos_left h2_202 hX_pos,
        show 2 * (X : ℝ) * (2 : ℝ) ^ (201 : ℝ) = (X : ℝ) * cTwo202 by rw [← h202_eq]; ring]
    have hltR : ((2 * X : ℕ) : ℝ) < ((z₁ ^ 201 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← Real.rpow_natCast]
      have h201 : ((201 : ℕ) : ℝ) = (201 : ℝ) := by norm_num
      rw [h201]; exact h2X_ltR.trans hpow
    exact Nat.cast_lt.1 hltR
  have hbrun := hXbr X hXbr_le J hJ1 hJ_le50
  intro M α β hM_lo hM_hi hα hβ_le1 hβ_rough
  have hM_ge_z1 : z₁ ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ]))).trans hM_lo
  have hsupp := typeIIAlphaSpec_support_props hα hM_ge_z1 hz1_ge3
  have hpt : ∀ n : ℕ, |coarseAngleProfile X z₀ J n - boxProfileCut X z₀ n| ≤ 2000 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := fun n => by
    refine (coarseAngleProfile_sub_boxProfileCut_pointwise hX100 hJ1 hP1_16 hJ_leP1 (le_max_left 1 _) hK0Cut_le_K hbrun hlog_pos).trans ?_
    have hA : (boxP2 X : ℝ) / (2 * (boxK0Cut X : ℝ)) ≤ 4 * Lr ^ 36 / (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hden : (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) ≤ 2 * (boxK0Cut X : ℝ) := by
        linarith only [hK0Cut_ge, show 2 * ((X : ℝ) ^ ((1 : ℝ) / 2) / (16 * Lr ^ 36)) = (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) by ring]
      calc (boxP2 X : ℝ) / (2 * (boxK0Cut X : ℝ))
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) / ((X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36)) :=
            div_le_div₀ (by positivity) hP2_le (by positivity) hden
        _ = 4 * Lr ^ 36 / (X : ℝ) ^ ((1 : ℝ) / 4) := by
            have hhalf : (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_add hX_pos]; norm_num
            rw [hhalf]; field_simp [(Real.rpow_pos_of_pos hX_pos _).ne', hlog_pos.ne']; ring
    have hB : (8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (2 * (boxK0Cut X : ℝ)) ^ 2) ≤ 64 / Lr ^ 46 := by
      have hP24 : (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) / 16 := by
        calc (boxP2 X : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hP2_le 4
          _ = ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) / 16 := by ring
          _ = (X : ℝ) / 16 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have hKsq : (X : ℝ) / (64 * Lr ^ 72) ≤ (2 * (boxK0Cut X : ℝ)) ^ 2 := by
        have hden : (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) ≤ 2 * (boxK0Cut X : ℝ) := by
          linarith only [hK0Cut_ge, show 2 * ((X : ℝ) ^ ((1 : ℝ) / 2) / (16 * Lr ^ 36)) = (X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36) by ring]
        calc (X : ℝ) / (64 * Lr ^ 72) = ((X : ℝ) ^ ((1 : ℝ) / 2) / (8 * Lr ^ 36)) ^ (2 : ℕ) := by
              rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hX_pos.le]; norm_num; ring
          _ ≤ (2 * (boxK0Cut X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hden 2
      have hdenJ : (Lr ^ 118 / 2) * ((X : ℝ) / (64 * Lr ^ 72)) ≤ (J : ℝ) * (2 * (boxK0Cut X : ℝ)) ^ 2 :=
        mul_le_mul hJ_ge hKsq (by positivity) (by positivity)
      calc (8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (2 * (boxK0Cut X : ℝ)) ^ 2)
          ≤ (8 * ((X : ℝ) / 16)) / ((Lr ^ 118 / 2) * ((X : ℝ) / (64 * Lr ^ 72))) :=
            div_le_div₀ (by positivity) (by linarith only [hP24]) (by positivity) hdenJ
        _ = 64 / Lr ^ 46 := by field_simp [hX_pos.ne', hlog_pos.ne']; ring
    have hB2 : 1 / Lr ^ 50 ≤ 1 / Lr ^ 46 := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith only [hlog_ge]) (by norm_num))
    have hterm1 : ((boxP2 X : ℝ) / (2 * (boxK0Cut X : ℝ))) *
        ((8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (2 * (boxK0Cut X : ℝ)) ^ 2) + 1 / Lr ^ 50) ≤
        260 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := by
      have h65 : (8 * (boxP2 X : ℝ) ^ 4) / ((J : ℝ) * (2 * (boxK0Cut X : ℝ)) ^ 2) + 1 / Lr ^ 50 ≤ 65 / Lr ^ 46 := by
        linarith only [hB, hB2, show 64 / Lr ^ 46 + 1 / Lr ^ 46 = 65 / Lr ^ 46 by ring]
      calc _ ≤ (4 * Lr ^ 36 / (X : ℝ) ^ ((1 : ℝ) / 4)) * (65 / Lr ^ 46) :=
            mul_le_mul hA h65 (by positivity) (by positivity)
        _ = 260 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := by field_simp [(Real.rpow_pos_of_pos hX_pos _).ne', hlog_pos.ne']; ring
    have hterm2 : 40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ)) ≤ 640 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := by
      have hrtJ : Lr ^ 10 / 2 ≤ Real.sqrt (J : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have h20 : Lr ^ 20 ≤ Lr ^ 118 := pow_le_pow_right₀ (by linarith only [hlog_ge]) (by norm_num)
        linarith only [hJ_ge, h20, show (Lr ^ 10 / 2) ^ 2 = Lr ^ 20 / 4 by ring, show (0 : ℝ) ≤ Lr ^ 20 by positivity]
      calc 40 / ((boxP1 X : ℝ) * Real.sqrt (J : ℝ))
          ≤ 40 / (((X : ℝ) ^ ((1 : ℝ) / 4) / 8) * (Lr ^ 10 / 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul hP1_ge hrtJ (by positivity) (by positivity))
        _ = 640 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := by field_simp [(Real.rpow_pos_of_pos hX_pos _).ne', hlog_pos.ne']; ring
    have hterm3 : (2 * (boxP2 X : ℝ) / (J : ℝ)) / (2 * (boxK0Cut X : ℝ)) ≤ 16 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := by
      have hrew : (2 * (boxP2 X : ℝ) / (J : ℝ)) / (2 * (boxK0Cut X : ℝ)) =
          ((boxP2 X : ℝ) / (2 * (boxK0Cut X : ℝ))) * (2 / (J : ℝ)) := by ring
      have h2J : 2 / (J : ℝ) ≤ 4 / Lr ^ 46 := by
        have h46 : Lr ^ 46 / 2 ≤ (J : ℝ) := by
          have hpow := pow_le_pow_right₀ (by linarith only [hlog_ge] : (1 : ℝ) ≤ Lr) (show 46 ≤ 118 by norm_num)
          linarith only [hJ_ge, hpow]
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) h46
        have heq4 : (2 : ℝ) / (Lr ^ 46 / 2) = 4 / Lr ^ 46 := by field_simp [hlog_pos.ne']; ring
        linarith only [hdiv, heq4]
      rw [hrew]
      calc _ ≤ (4 * Lr ^ 36 / (X : ℝ) ^ ((1 : ℝ) / 4)) * (4 / Lr ^ 46) :=
            mul_le_mul hA h2J (by positivity) (by positivity)
        _ = 16 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) := by field_simp [(Real.rpow_pos_of_pos hX_pos _).ne', hlog_pos.ne']; ring
    linarith only [hterm1, hterm2, hterm3,
      show (260 : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) +
        2 * (640 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) + 16 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10)) =
        1572 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) by ring,
      show (1572 : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) ≤ 2000 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10) from
        div_le_div_of_nonneg_right (by norm_num) (by positivity)]
  have htri_sum : ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        |α d| * |β m| * (rhoCM (d * m) : ℝ) * |coarseAngleProfile X z₀ J (d * m) - 4 * boxProfileWeight X z₀ (d * m)| ≤
      (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        |α d| * |β m| * (rhoCM (d * m) : ℝ) * |coarseAngleProfile X z₀ J (d * m) - boxProfileCut X z₀ (d * m)|) +
      (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        |α d| * |β m| * (rhoCM (d * m) : ℝ) * boxProfileStrip X z₀ (d * m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [four_mul_boxProfileWeight_eq hK0_le_K0Cut hK0Cut_le_K, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnn : 0 ≤ boxProfileStrip X z₀ (d * m) := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc |coarseAngleProfile X z₀ J (d * m) - (boxProfileCut X z₀ (d * m) + boxProfileStrip X z₀ (d * m))|
        = |(coarseAngleProfile X z₀ J (d * m) - boxProfileCut X z₀ (d * m)) - boxProfileStrip X z₀ (d * m)| := by ring_nf
      _ ≤ |coarseAngleProfile X z₀ J (d * m) - boxProfileCut X z₀ (d * m)| + |boxProfileStrip X z₀ (d * m)| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg hnn]
  have hrho_bd : ∀ d ∈ Finset.Icc M (2 * M), ∀ m ∈ Finset.Icc 1 (X / M),
      α d ≠ 0 → β m ≠ 0 → (rhoCM (d * m) : ℝ) ≤ cTwo202 := fun d hd m hm hαd hβm => by
    have hdp := hsupp d hαd
    have hd1 : 1 ≤ d := le_trans (by omega : 1 ≤ z₁) (hM_ge_z1.trans (Finset.mem_Icc.1 hd).1)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hdm_le : d * m ≤ 2 * X := by
      have h1 : d ≤ 2 * M := (Finset.mem_Icc.1 hd).2
      have h2 : M * m ≤ X := (Nat.mul_le_mul_left M (Finset.mem_Icc.1 hm).2).trans (Nat.mul_div_le X M)
      calc d * m ≤ (2 * M) * m := Nat.mul_le_mul_right m h1
        _ = 2 * (M * m) := by ring
        _ ≤ 2 * X := Nat.mul_le_mul_left 2 h2
    have hrough : ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ d * m := fun p hp hpz hpdm => by
      rcases hp.dvd_mul.1 hpdm with hpd | hpm
      · have := hdp.2.2.2.2.2 p (Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩); omega
      · exact hβ_rough m hβm p hp hpz hpm
    have hle := rhoCM_le_two_pow_of_rough (X := 2 * X) (z₁ := z₁) (R := 201) (n := d * m)
      (Nat.mul_pos hd1 hm1) hdm_le (by omega : 2 ≤ z₁) h2X_lt_z1 hrough
    exact ((Nat.cast_le (α := ℝ)).2 hle).trans two_pow_201_le_cTwo202
  have hpart1 : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
      |α d| * |β m| * (rhoCM (d * m) : ℝ) * |coarseAngleProfile X z₀ J (d * m) - boxProfileCut X z₀ (d * m)|) ≤
      ((1 : ℝ) / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    have hle_const : ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        |α d| * |β m| * (rhoCM (d * m) : ℝ) * |coarseAngleProfile X z₀ J (d * m) - boxProfileCut X z₀ (d * m)| ≤
        ∑ _d ∈ Finset.Icc M (2 * M), ∑ _m ∈ Finset.Icc 1 (X / M),
          cTwo202 * (2000 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10)) := by
      refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun m hm => ?_
      by_cases h0 : α d = 0 ∨ β m = 0
      · rcases h0 with h | h <;> (simp [h]; have := cTwo_pos.1; positivity)
      · push Not at h0
        have h1 : |α d| * |β m| * (rhoCM (d * m) : ℝ) ≤ cTwo202 := by
          have ha1 := typeIIAlphaSpec_abs_le_one hα d
          have hb1 := hβ_le1 m
          have hab : |α d| * |β m| ≤ 1 := (mul_le_mul ha1 hb1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hab).trans (hrho_bd d hd m hm h0.1 h0.2)
        exact mul_le_mul h1 (hpt (d * m)) (abs_nonneg _) cTwo_pos.1.le
    refine hle_const.trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_prod : ((Finset.Icc M (2 * M)).card : ℝ) * ((Finset.Icc 1 (X / M)).card : ℝ) ≤ 2 * (X : ℝ) := by
      have hM1 : 1 ≤ M := le_trans (by omega : 1 ≤ z₁) hM_ge_z1
      have h1 : (Finset.Icc M (2 * M)).card ≤ 2 * M := by rw [Nat.card_Icc]; omega
      have h2 : (Finset.Icc 1 (X / M)).card = X / M := by rw [Nat.card_Icc]; simp
      have h3 : (2 * M) * (X / M) ≤ 2 * X := by
        calc (2 * M) * (X / M) = 2 * (M * (X / M)) := by ring
          _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.mul_div_le X M)
      exact_mod_cast (Nat.mul_le_mul h1 h2.le).trans h3
    calc ((Finset.Icc M (2 * M)).card : ℝ) * (((Finset.Icc 1 (X / M)).card : ℝ) *
            (cTwo202 * (2000 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10))))
        = (((Finset.Icc M (2 * M)).card : ℝ) * ((Finset.Icc 1 (X / M)).card : ℝ)) *
            (cTwo202 * (2000 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10))) := by ring
      _ ≤ (2 * (X : ℝ)) * (cTwo202 * (2000 / ((X : ℝ) ^ ((1 : ℝ) / 4) * Lr ^ 10))) :=
            mul_le_mul_of_nonneg_right hcard_prod (by have := cTwo_pos.1; positivity)
      _ = (4000 * cTwo202 / Lr ^ 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
            have hXdiv : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [div_eq_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]; norm_num
            have h10 : Lr ^ 10 = Lr ^ 4 * Lr ^ 6 := by ring
            have hx14 : (X : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
            rw [← hXdiv, h10]; field_simp [hx14, hlog_pos.ne']; ring
      _ ≤ ((1 : ℝ) / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hC := (le_max_right _ _).trans hlog_C
            have h202_le : cTwo202 ≤ cTwo405 := by
              unfold cTwo202 cTwo405; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hL4 : Lr ≤ Lr ^ 4 := le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num)
            linarith only [hC, h202_le, hL4, cTwo_pos.1, cTwo_pos.2.1]
  have hpart2 : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
      |α d| * |β m| * (rhoCM (d * m) : ℝ) * boxProfileStrip X z₀ (d * m)) ≤
      ((1 : ℝ) / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    have hX_lt_z1 : X < z₁ ^ 201 := lt_of_le_of_lt (by omega) h2X_lt_z1
    have hdiv_le := typeIIAlphaSpec_card_div_le hα hM_ge_z1 hz1_ge3 hX_lt_z1
    -- Swap sums: sum over b in boxRoughs and k in Icc 1 ((2 * boxK0Cut X)^2)
    have hswap : ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        |α d| * |β m| * (rhoCM (d * m) : ℝ) * boxProfileStrip X z₀ (d * m) ≤
        ∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc (1 : ℕ) ((2 * boxK0Cut X) ^ 2),
          cTwo405 * (1 / Real.sqrt (k : ℝ)) := by
      have hterm_le : ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          |α d| * |β m| * (rhoCM (d * m) : ℝ) * boxProfileStrip X z₀ (d * m) ≤
          ∑ b ∈ boxRoughs X z₀, ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            if α d ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4 then
              cTwo202 * (1 / Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ))
            else 0 := by
        calc _ = ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M), ∑ b ∈ boxRoughs X z₀,
              |α d| * |β m| * (rhoCM (d * m) : ℝ) *
                (if (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4 then
                  1 / Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
              unfold boxProfileStrip; rw [Finset.mul_sum]
          _ = ∑ b ∈ boxRoughs X z₀, ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
              |α d| * |β m| * (rhoCM (d * m) : ℝ) *
                (if (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4 then
                  1 / Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ) else 0) := by
              calc _ = ∑ d ∈ Finset.Icc M (2 * M), ∑ b ∈ boxRoughs X z₀, ∑ m ∈ Finset.Icc 1 (X / M), _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
          _ ≤ _ := by
              refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun m hm => ?_
              by_cases h0 : α d = 0 ∨ β m = 0
              · rcases h0 with h | h <;> (simp only [h, abs_zero, zero_mul, mul_zero]; split_ifs <;> first | exact le_rfl | (have := cTwo_pos.1; positivity))
              · push Not at h0
                by_cases h1 : (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4
                · rw [ite_eq_left h1, ite_eq_left ⟨h0.1, h1⟩]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have hab : |α d| * |β m| ≤ 1 :=
                    (mul_le_mul (typeIIAlphaSpec_abs_le_one hα d) (hβ_le1 m) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hab).trans (hrho_bd d hd m hm h0.1 h0.2)
                · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2), mul_zero]
      refine hterm_le.trans (Finset.sum_le_sum fun b hb => ?_)
      have hb_le : b ≤ boxP2 X := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2
      have hpair_eq : ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            (if α d ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4 then
              cTwo202 * (1 / Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)) else 0) =
          ∑ dm ∈ ((Finset.Icc M (2 * M) ×ˢ Finset.Icc 1 (X / M)).filter (fun dm =>
              α dm.1 ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4)),
            cTwo202 * (1 / Real.sqrt ((dm.1 * dm.2 - b ^ 4 : ℕ) : ℝ)) := by
        rw [← Finset.sum_product', Finset.sum_filter]
      rw [hpair_eq]
      have hmaps : ∀ dm ∈ (Finset.Icc M (2 * M) ×ˢ Finset.Icc 1 (X / M)).filter (fun dm =>
            α dm.1 ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4),
          dm.1 * dm.2 - b ^ 4 ∈ Finset.Icc 1 ((2 * boxK0Cut X) ^ 2) := fun dm hdm => by
        rcases (Finset.mem_filter.1 hdm).2 with ⟨_, h1, h2⟩
        have hK0 := boxK0_pos X
        have hsq : 1 ≤ (2 * boxK0 X) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hfib_sum := Finset.sum_fiberwise_of_maps_to
        (f := fun dm : ℕ × ℕ => cTwo202 * (1 / Real.sqrt ((dm.1 * dm.2 - b ^ 4 : ℕ) : ℝ))) hmaps
      rw [← hfib_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hconst_val : ∀ dm ∈ ((Finset.Icc M (2 * M) ×ˢ Finset.Icc 1 (X / M)).filter (fun dm =>
            α dm.1 ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4)).filter
            (fun dm => dm.1 * dm.2 - b ^ 4 = k),
          cTwo202 * (1 / Real.sqrt ((dm.1 * dm.2 - b ^ 4 : ℕ) : ℝ)) = cTwo202 * (1 / Real.sqrt (k : ℝ)) := fun dm hdm => by
        rw [(Finset.mem_filter.1 hdm).2]
      rw [Finset.sum_congr rfl hconst_val, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hn_mem : k + b ^ 4 ∈ Finset.Icc 2 X := by
        rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
        have hup := box_upper_le_X hX100
        have hb4 : b ^ 4 ≤ boxP2 X ^ 4 := Nat.pow_le_pow_left hb_le 4
        have hK2 : (2 * boxK0Cut X) ^ 2 ≤ (2 * boxK X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hP1 := (box_params_ge hX100).1
        have hb_ge : 4 ≤ b := le_trans hP1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).1
        have : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b (by omega)
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hfib_le : (((Finset.Icc M (2 * M) ×ˢ Finset.Icc 1 (X / M)).filter (fun dm =>
            α dm.1 ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4)).filter
            (fun dm => dm.1 * dm.2 - b ^ 4 = k)).card ≤ 2 ^ 200 := by
        have hmaps_d : ∀ dm ∈ ((Finset.Icc M (2 * M) ×ˢ Finset.Icc 1 (X / M)).filter (fun dm =>
              α dm.1 ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4)).filter
              (fun dm => dm.1 * dm.2 - b ^ 4 = k),
            dm.1 ∈ (Finset.Icc M (2 * M)).filter (fun d => α d ≠ 0 ∧ d ∣ k + b ^ 4) := fun dm hdm => by
          rcases Finset.mem_filter.1 hdm with ⟨hdm1, hsubk⟩
          rcases Finset.mem_filter.1 hdm1 with ⟨hpr, hαd, hlo, _⟩
          have heq : dm.1 * dm.2 = k + b ^ 4 := by omega
          exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 hpr).1, hαd, ⟨dm.2, heq.symm⟩⟩
        have hinj_d : Set.InjOn Prod.fst (↑(((Finset.Icc M (2 * M) ×ˢ Finset.Icc 1 (X / M)).filter (fun dm =>
              α dm.1 ≠ 0 ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4)).filter
              (fun dm => dm.1 * dm.2 - b ^ 4 = k)) : Set (ℕ × ℕ)) := fun p hp q hq heq => by
          rcases Finset.mem_filter.1 hp with ⟨hp1, hpk⟩
          rcases Finset.mem_filter.1 hq with ⟨hq1, hqk⟩
          rcases Finset.mem_filter.1 hp1 with ⟨_, _, hplo, _⟩
          rcases Finset.mem_filter.1 hq1 with ⟨_, _, hqlo, _⟩
          have hp_eq : p.1 * p.2 = k + b ^ 4 := by omega
          have hq_eq : q.1 * q.2 = k + b ^ 4 := by omega
          have hp1_pos : 0 < p.1 := by
            rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
            · rw [h0, zero_mul] at hplo; omega
            · exact hpos
          have hmul_eq : p.1 * p.2 = p.1 * q.2 := by rw [hp_eq, ← hq_eq, heq]
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos hmul_eq)
        exact (Finset.card_le_card_of_injOn Prod.fst hmaps_d hinj_d).trans (hdiv_le (k + b ^ 4) hn_mem)
      exact (mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).2 hfib_le).trans two_pow_200_le_cTwo202) cTwo_pos.1.le).trans
        cTwo202_sq_le_cTwo405
    refine hswap.trans ?_
    have hinner : ∀ b ∈ boxRoughs X z₀,
        ∑ k ∈ Finset.Icc (1 : ℕ) ((2 * boxK0Cut X) ^ 2), cTwo405 * (1 / Real.sqrt (k : ℝ)) ≤
        cTwo405 * (4 * (boxK0Cut X : ℝ)) := fun b _ => by
      have hsum_k : ∑ k ∈ Finset.Icc (1 : ℕ) ((2 * boxK0Cut X) ^ 2), (1 / Real.sqrt (k : ℝ)) ≤ 4 * (boxK0Cut X : ℝ) :=
        (sum_inv_sqrt_Icc_sq_le (2 * boxK0Cut X)).trans_eq (by push_cast; ring)
      calc ∑ k ∈ Finset.Icc (1 : ℕ) ((2 * boxK0Cut X) ^ 2), cTwo405 * (1 / Real.sqrt (k : ℝ))
          = cTwo405 * ∑ k ∈ Finset.Icc (1 : ℕ) ((2 * boxK0Cut X) ^ 2), (1 / Real.sqrt (k : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ cTwo405 * (4 * (boxK0Cut X : ℝ)) := mul_le_mul_of_nonneg_left hsum_k cTwo_pos.2.1.le
    have hcard_b : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by
      have h1 : (boxRoughs X z₀).card ≤ boxP2 X :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast h1
    calc ∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc (1 : ℕ) ((2 * boxK0Cut X) ^ 2), cTwo405 * (1 / Real.sqrt (k : ℝ))
        ≤ ∑ _b ∈ boxRoughs X z₀, cTwo405 * (4 * (boxK0Cut X : ℝ)) := Finset.sum_le_sum hinner
      _ = ((boxRoughs X z₀).card : ℝ) * (cTwo405 * (4 * (boxK0Cut X : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (boxP2 X : ℝ) * (cTwo405 * (4 * ((boxK X : ℝ) / Lr ^ 36))) :=
          mul_le_mul hcard_b (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK0Cut_le (by norm_num)) cTwo_pos.2.1.le)
            (by have := cTwo_pos.2.1; positivity) (Nat.cast_nonneg _)
      _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) * (cTwo405 * (4 * (((X : ℝ) ^ ((1 : ℝ) / 2) / 4) / Lr ^ 36))) :=
          mul_le_mul hP2_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hK_le (by positivity)) (by norm_num)) cTwo_pos.2.1.le)
            (by have := cTwo_pos.2.1; positivity) (by positivity)
      _ = (cTwo405 / (2 * Lr ^ 30)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          have h34 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hX_pos]; norm_num
          have h36 : Lr ^ 36 = Lr ^ 30 * Lr ^ 6 := by ring
          rw [h36]; field_simp [hlog_pos.ne']; linarith [show (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) * cTwo405 =
            cTwo405 * (X : ℝ) ^ ((3 : ℝ) / 4) by rw [h34]; ring]
      _ ≤ ((1 : ℝ) / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hC := (le_max_right _ _).trans hlog_C
          have hL30 : Lr ≤ Lr ^ 30 := le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num)
          linarith only [hC, hL30, cTwo_pos.2.1]
  linarith only [htri_sum, hpart1, hpart2,
    show ((1 : ℝ) / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) + ((1 : ℝ) / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) =
      ((1 : ℝ) / 64) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) by ring]

end CoarseAngleVsBoxProfile

section WeightedModelApprox

private lemma card_zBox_norm_eq_le_four_mul_divisors_sq {X M m : ℕ}
    (hm1 : 1 ≤ m) (hodd : Odd m) :
    ((zBox X M).filter (fun z => z.norm.natAbs = m)).card ≤ 4 * (m.divisors.card) ^ 2 := by
  set S := (zBox X M).filter (fun z => z.norm.natAbs = m)
  have hmaps_g : ∀ z ∈ S, Int.gcd z.re z.im ∈ m.divisors := fun z hz => by
    have hzn : z.norm.natAbs = m := (Finset.mem_filter.1 hz).2
    have hre : (Int.gcd z.re z.im : ℤ) ∣ z.re := Int.gcd_dvd_left _ _
    have him : (Int.gcd z.re z.im : ℤ) ∣ z.im := Int.gcd_dvd_right _ _
    have hdvdZ : (Int.gcd z.re z.im : ℤ) ∣ z.norm := by
      rw [gnorm_eq]; exact dvd_add (by rw [sq]; exact dvd_mul_of_dvd_left hre z.re) (by rw [sq]; exact dvd_mul_of_dvd_left him z.im)
    have hdvd : Int.gcd z.re z.im ∣ m := by rw [← hzn]; exact Int.natCast_dvd.1 hdvdZ
    exact Nat.mem_divisors.2 ⟨hdvd, by omega⟩
  have hsub_bi : S ⊆ m.divisors.biUnion (fun g => S.filter (fun z => Int.gcd z.re z.im = g)) := fun z hz =>
    Finset.mem_biUnion.2 ⟨Int.gcd z.re z.im, hmaps_g z hz, Finset.mem_filter.2 ⟨hz, rfl⟩⟩
  refine (Finset.card_le_card hsub_bi).trans ?_
  rw [Finset.card_biUnion (by
    intro g₁ _ g₂ _ hne; exact Finset.disjoint_filter.2 fun z _ h1 h2 => hne (h1.symm.trans h2))]
  have hper_g : ∀ g ∈ m.divisors, (S.filter (fun z => Int.gcd z.re z.im = g)).card ≤ 4 * m.divisors.card := fun g hg => by
    set Sg := S.filter (fun z => Int.gcd z.re z.im = g)
    by_cases hSg : Sg = ∅
    · rw [hSg, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.2 hSg
    have hg_pos : 0 < g := by
      have hg_dvd : g ∣ m := (Nat.mem_divisors.1 hg).1
      rcases Nat.eq_zero_or_pos g with rfl | hpos
      · simp at hg_dvd; omega
      · exact hpos
    have hg2_dvd : g ^ 2 ∣ m := by
      rcases Finset.mem_filter.1 hz0 with ⟨hz0S, hgz0⟩
      have hzn : z0.norm.natAbs = m := (Finset.mem_filter.1 hz0S).2
      have hre : (g : ℤ) ∣ z0.re := by rw [← hgz0]; exact Int.gcd_dvd_left _ _
      have him : (g : ℤ) ∣ z0.im := by rw [← hgz0]; exact Int.gcd_dvd_right _ _
      rcases hre with ⟨a, ha⟩; rcases him with ⟨b, hb⟩
      have hn : z0.norm = ((g ^ 2 : ℕ) : ℤ) * (a ^ 2 + b ^ 2) := by rw [gnorm_eq, ha, hb]; push_cast; ring
      have hdvdZ : ((g ^ 2 : ℕ) : ℤ) ∣ z0.norm := ⟨a ^ 2 + b ^ 2, hn⟩
      rw [← hzn]; exact Int.natCast_dvd.1 hdvdZ
    set m' := m / g ^ 2
    have hm'_eq : g ^ 2 * m' = m := Nat.mul_div_cancel' hg2_dvd
    have hm'_pos : 1 ≤ m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | hpos
      · rw [h0, mul_zero] at hm'_eq; omega
      · exact hpos
    have hm'_odd : Odd m' := by
      rcases Nat.even_or_odd m' with ⟨k, hk⟩ | h
      · exfalso; rcases hodd with ⟨t, ht⟩
        have hev : m = 2 * (g ^ 2 * k) := by rw [← hm'_eq, hk]; ring
        omega
      · exact h
    let U : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}
    let scale : GaussianInt → GaussianInt := fun z => ⟨z.re / (g : ℤ), z.im / (g : ℤ)⟩
    have hscale_props : ∀ z ∈ Sg, IsPrimitive (scale z) ∧ (scale z).norm = (m' : ℤ) ∧ z = ((g : ℕ) : GaussianInt) * scale z := by
      intro z hz
      rcases Finset.mem_filter.1 hz with ⟨hzS, hgz⟩
      have hzn : z.norm.natAbs = m := (Finset.mem_filter.1 hzS).2
      have hre : (g : ℤ) ∣ z.re := by rw [← hgz]; exact Int.gcd_dvd_left _ _
      have him : (g : ℤ) ∣ z.im := by rw [← hgz]; exact Int.gcd_dvd_right _ _
      have hmul_z : z = ((g : ℕ) : GaussianInt) * scale z := by
        apply Zsqrtd.ext
        · rw [gmul_re]; simp [scale, Int.mul_ediv_cancel' hre]
        · rw [gmul_im]; simp [scale, Int.mul_ediv_cancel' him]
      have hnorm' : (scale z).norm = (m' : ℤ) := by
        have hzn_eq : z.norm = (m : ℤ) := by
          have : 0 ≤ z.norm := by rw [gnorm_eq]; positivity
          rw [← hzn, Int.natAbs_of_nonneg this]
        have h1 : ((g ^ 2 : ℕ) : ℤ) * (scale z).norm = ((g ^ 2 : ℕ) : ℤ) * (m' : ℤ) := by
          have hgn : (((g : ℕ) : GaussianInt)).norm = ((g ^ 2 : ℕ) : ℤ) := by rw [gnorm_eq]; simp [sq]
          calc ((g ^ 2 : ℕ) : ℤ) * (scale z).norm = (((g : ℕ) : GaussianInt) * scale z).norm := by rw [Zsqrtd.norm_mul, hgn]
            _ = (m : ℤ) := by rw [← hmul_z, hzn_eq]
            _ = ((g ^ 2 : ℕ) : ℤ) * (m' : ℤ) := by exact_mod_cast hm'_eq.symm
        exact mul_left_cancel₀ (show ((g ^ 2 : ℕ) : ℤ) ≠ 0 by positivity) h1
      have hprim' : IsPrimitive (scale z) := by
        unfold IsPrimitive; by_contra hne
        have h1 : g * Int.gcd (scale z).re (scale z).im = Int.gcd z.re z.im := by
          have hr : z.re = (g : ℤ) * (scale z).re := (Int.mul_ediv_cancel' hre).symm
          have hi : z.im = (g : ℤ) * (scale z).im := (Int.mul_ediv_cancel' him).symm
          rw [hr, hi, Int.gcd_mul_left, Int.natAbs_natCast]
        rw [hgz] at h1
        have : Int.gcd (scale z).re (scale z).im = 1 := Nat.eq_of_mul_eq_mul_left hg_pos (by omega)
        exact hne this
      exact ⟨hprim', hnorm', hmul_z⟩
    let P_u : GaussianInt → Finset GaussianInt := fun u =>
      (Sg.image (fun z => u * scale z)).filter (fun w => IsPrimary w ∧ IsPrimitive w ∧ w.norm = (m' : ℤ))
    have hSg_sub : Sg ⊆ U.biUnion (fun u => (P_u u).image (fun w => ((g : ℕ) : GaussianInt) * (star u * w))) := by
      intro z hz
      obtain ⟨hprim', hnorm', hmul_z⟩ := hscale_props z hz
      obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate (by rw [hnorm']; exact_mod_cast hm'_odd : Odd (scale z).norm)
      have huU : u ∈ U := by
        rcases eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl <;> simp [U]
      have hu_star : star u * u = 1 := by
        rcases eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl <;> (ext <;> simp)
      have hw_prim : IsPrimitive (u * scale z) := by
        rcases eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl
        · have heq : (⟨1, 0⟩ : GaussianInt) * scale z = scale z := by ext <;> simp
          rwa [heq]
        · unfold IsPrimitive at hprim' ⊢; simpa [gmul_re, gmul_im] using hprim'
        · unfold IsPrimitive at hprim' ⊢
          have hr : ((⟨0, 1⟩ : GaussianInt) * scale z).re = -(scale z).im := by rw [gmul_re]; ring
          have hi : ((⟨0, 1⟩ : GaussianInt) * scale z).im = (scale z).re := by rw [gmul_im]; ring
          rw [hr, hi, Int.gcd_comm]; simpa [Int.gcd] using hprim'
        · unfold IsPrimitive at hprim' ⊢
          have hr : ((⟨0, -1⟩ : GaussianInt) * scale z).re = (scale z).im := by rw [gmul_re]; ring
          have hi : ((⟨0, -1⟩ : GaussianInt) * scale z).im = -(scale z).re := by rw [gmul_im]; ring
          rw [hr, hi, Int.gcd_comm]; simpa [Int.gcd] using hprim'
      refine Finset.mem_biUnion.2 ⟨u, huU, Finset.mem_image.2 ⟨u * scale z, ?_, ?_⟩⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨z, hz, rfl⟩, hu_prim, hw_prim, ?_⟩
        rw [Zsqrtd.norm_mul, hu_norm, one_mul, hnorm']
      · rw [← mul_assoc (star u), hu_star, one_mul, ← hmul_z]
    have hPu_le : ∀ u ∈ U, (P_u u).card ≤ m.divisors.card := fun u _ => by
      have h1 := card_primaryPrimitive_norm_eq_le_divisors hm'_pos hm'_odd (S := P_u u) (fun w hw => (Finset.mem_filter.1 hw).2)
      have hsub : m'.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd (by omega) ⟨g ^ 2, by linarith⟩
      exact h1.trans (Finset.card_le_card hsub)
    have hU_le4 : U.card ≤ 4 := by
      dsimp only [U]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    calc Sg.card ≤ (U.biUnion (fun u => (P_u u).image (fun w => ((g : ℕ) : GaussianInt) * (star u * w)))).card :=
          Finset.card_le_card hSg_sub
      _ ≤ ∑ u ∈ U, ((P_u u).image (fun w => ((g : ℕ) : GaussianInt) * (star u * w))).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ U, (P_u u).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _u ∈ U, m.divisors.card := Finset.sum_le_sum hPu_le
      _ = U.card * m.divisors.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * m.divisors.card := Nat.mul_le_mul_right _ hU_le4
  calc ∑ g ∈ m.divisors, (S.filter (fun z => Int.gcd z.re z.im = g)).card
      ≤ ∑ _g ∈ m.divisors, (4 * m.divisors.card) := Finset.sum_le_sum hper_g
    _ = m.divisors.card * (4 * m.divisors.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 4 * (m.divisors.card) ^ 2 := by ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
/-- Full weighted dispersion model approximation (`WeightedModelApproxProp`), closing
the model side of `typeII_box_of_weighted_jacobi_and_model`. -/
theorem weighted_model_approx : WeightedModelApproxProp := by
  intro δ hδ hδ_le
  obtain ⟨X_c, hXc100, hXc⟩ := dispModelEAlpha_sub_coarse_le δ hδ hδ_le
  obtain ⟨X_sw, hXsw100, hXsw⟩ := fixedZ_coarse_sw_approx δ hδ hδ_le
  obtain ⟨X_p, hXp100, hXp⟩ := coarseAngleProfile_sub_four_boxProfileWeight_sum_le δ hδ hδ_le
  obtain ⟨X_l, hXl⟩ := Filter.eventually_atTop.1
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (40 : ℝ)) (s := (1 : ℝ) / 200) (by norm_num))
  let C_log : ℝ := max 10000000000 (cTwo610 * 10000000000)
  let X₀ : ℕ := max (max (max X_c X_sw) (max X_p (Nat.ceil X_l + 1))) (Nat.ceil (Real.exp C_log) + 1)
  refine ⟨X₀, le_trans hXc100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun X hX => ?_⟩
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
  set J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  set Lr := Real.log (X : ℝ)
  have hXc_le : X_c ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hXsw_le : X_sw ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hXp_le : X_p ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hX100 : 100000 ≤ X := hXc100.trans hXc_le
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_C : C_log ≤ Lr := by
    have h1 : Real.exp C_log ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog_ge : (10000000000 : ℝ) ≤ Lr := (le_max_left _ _).trans hlog_C
  have hlog_pos : 0 < Lr := by linarith only [hlog_ge]
  have hXl' : Lr ^ (40 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) :=
    hXl (X : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))))))
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    unfold boxP1
    have hx4 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have ha : (16 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (16 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans (hXl'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    have hdiv : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℕ) : ℝ) / 4 - 1 < ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) < 4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 + 1) := by omega
      have hR : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) < 4 * (((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    linarith
  have hP1_16 : 16 ≤ boxP1 X := by
    have h128 : (128 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have ha : (128 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (128 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans (hXl'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    exact_mod_cast (by linarith only [hP1_ge, h128] : (16 : ℝ) ≤ (boxP1 X : ℝ))
  have hG0_ge24 : 24 ≤ G₀ := by
    have : (24 : ℝ) ≤ Lr ^ 28 := (by linarith only [hlog_ge] : (24 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
    exact Nat.le_floor this
  have hG0_ge_half : Lr ^ 28 / 2 ≤ (G₀ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Lr ^ 28)
    have h2 : (2 : ℝ) ≤ Lr ^ 28 := (by linarith only [hlog_ge] : (2 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
    linarith only [hfl, h2]
  have hG0_lt_z1 : G₀ < z₁ := by
    have h1 : (G₀ : ℝ) + 1 < (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have hG : (G₀ : ℝ) ≤ Lr ^ 28 := Nat.floor_le (by positivity)
      have h40 : Lr ^ 28 + 1 < Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((28 + 12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
        have h12 : (2 : ℝ) ≤ Lr ^ 12 := (by linarith only [hlog_ge] : (2 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
        have h28 : (2 : ℝ) ≤ Lr ^ 28 := (by linarith only [hlog_ge] : (2 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
        nlinarith only [h12, h28]
      linarith only [hG, h40, hXl']
    have hlt : (G₀ : ℝ) < (z₁ : ℝ) := by linarith only [h1, Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 200))]
    exact Nat.cast_lt.1 hlt
  have hz1_ge3 : 3 ≤ z₁ := by
    have : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have ha : (3 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (3 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans hXl'
    exact Nat.le_floor this
  have h2X_lt_z1 : 2 * X < z₁ ^ 201 := by
    have h2_202 : cTwo202 < (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have h202_le : cTwo202 ≤ cTwo610 := by unfold cTwo202 cTwo610; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hC := (le_max_right _ _).trans hlog_C
      have h1 : cTwo610 < Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact lt_of_lt_of_le (by linarith only [hC, cTwo_pos.2.2]) (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact (lt_of_le_of_lt h202_le h1).trans_le hXl'
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 200))
    have hge10 : (10 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have ha : (10 : ℝ) ≤ Lr ^ (40 : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog_ge] : (10 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
      exact ha.trans hXl'
    have hhalf : (X : ℝ) ^ ((1 : ℝ) / 200) / 2 < (z₁ : ℝ) := by linarith only [hfl, hge10]
    have hpow : ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) < (z₁ : ℝ) ^ (201 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hhalf (by norm_num)
    have h2X_ltR : 2 * (X : ℝ) < ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX_pos.le]
      rw [show (1 : ℝ) / 200 * (201 : ℝ) = 1 + (1 : ℝ) / 200 by norm_num, Real.rpow_add hX_pos, Real.rpow_one, lt_div_iff₀ (by positivity)]
      have h202_eq : 2 * (2 : ℝ) ^ (201 : ℝ) = cTwo202 := by
        unfold cTwo202; rw [show (202 : ℝ) = 1 + (201 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
      linarith [mul_lt_mul_of_pos_left h2_202 hX_pos,
        show 2 * (X : ℝ) * (2 : ℝ) ^ (201 : ℝ) = (X : ℝ) * cTwo202 by rw [← h202_eq]; ring]
    have hltR : ((2 * X : ℕ) : ℝ) < ((z₁ ^ 201 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← Real.rpow_natCast]
      have h201 : ((201 : ℕ) : ℝ) = (201 : ℝ) := by norm_num
      rw [h201]; exact h2X_ltR.trans hpow
    exact Nat.cast_lt.1 hltR
  set E_G : ℝ := (1 / Real.pi) * ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)
  have hEuler : |8 * E_G - 1 / C2Const| ≤ 600000 / Lr ^ 7 := by
    have h1 := euler_prod_psiAvg_approx hG0_ge24
    have h8eq : 8 * E_G = (8 / Real.pi) * ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ) := by dsimp only [E_G]; ring
    rw [h8eq]; refine h1.trans ?_
    have hG4 : Lr ^ 7 / 2 ≤ (G₀ : ℝ) ^ ((1 : ℝ) / 4) := by
      have h14 : (Lr ^ 28 / 2) ^ ((1 : ℝ) / 4) ≤ (G₀ : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hG0_ge_half (by norm_num)
      have hrew : (Lr ^ 28 / 2) ^ ((1 : ℝ) / 4) = Lr ^ 7 / (2 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
        norm_num
      have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h24).trans (hrew ▸ h14)
    calc 300000 / (G₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ 300000 / (Lr ^ 7 / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hG4
      _ = 600000 / Lr ^ 7 := by ring
  have hEG_abs : |E_G| ≤ 2 := by
    have hC2 := C2Const_bounds
    have hC2_pos : 0 < C2Const := by linarith only [hC2.1]
    have hinv_le : 1 / C2Const ≤ 6 := by rw [div_le_iff₀ hC2_pos]; linarith only [hC2.1]
    have hinv_nn : 0 ≤ 1 / C2Const := div_nonneg zero_le_one hC2_pos.le
    have h600 : 600000 / Lr ^ 7 ≤ 1 := (div_le_one (by positivity)).2
      ((by linarith only [hlog_ge] : (600000 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num)))
    have h8 : |8 * E_G| ≤ 7 := by
      have := abs_sub_abs_le_abs_sub (8 * E_G) (1 / C2Const)
      rw [abs_of_nonneg hinv_nn] at this; linarith only [this, hEuler, h600, hinv_le]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h8; linarith only [h8]
  intro M α β hM_lo hM_hi hα hβ_le1 hβ_rough
  have hM_ge_z1 : z₁ ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ]))).trans hM_lo
  have hM1 : 1 ≤ M := le_trans (by omega : 1 ≤ z₁) hM_ge_z1
  have hM_le_X : M ≤ X := hM_hi.trans (by
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ] : (1 : ℝ) / 2 - δ ≤ 1)).trans (by rw [Real.rpow_one]))
    exact_mod_cast h1)
  have hXM1 : 1 ≤ X / M := Nat.div_pos hM_le_X hM1
  have hsupp := typeIIAlphaSpec_support_props hα hM_ge_z1 hz1_ge3
  -- Step 1: dispModelEAlpha -> dispModelCoarse
  have hS1 : |(∑ z ∈ zBox X M, β z.norm.natAbs * dispModelEAlpha X z₀ H M G₀ α z) -
      (∑ z ∈ zBox X M, β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z)| ≤
      ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heq : ∀ z ∈ zBox X M,
        |β z.norm.natAbs * dispModelEAlpha X z₀ H M G₀ α z - β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z| =
        |β z.norm.natAbs * (dispModelEAlpha X z₀ H M G₀ α z - dispModelCoarse X z₀ J M G₀ α z)| := fun z _ => by ring_nf
    rw [Finset.sum_congr rfl heq]
    exact hXc X hXc_le M α β hM_lo hM_hi hα hβ_le1
  -- Step 2: dispModelCoarse -> SW main term per z
  let F_z : ℕ → ℝ := fun m =>
    E_G * ∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ) * coarseAngleProfile X z₀ J (d * m)
  set Z_eo := (zBox X M).filter (fun z => (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  have hS2 : |(∑ z ∈ zBox X M, β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z) -
      (∑ z ∈ Z_eo, β z.norm.natAbs * F_z z.norm.natAbs)| ≤
      ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    have hfilt : ∑ z ∈ zBox X M, β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z =
        ∑ z ∈ Z_eo, β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with h
      · rfl
      · unfold dispModelCoarse; rw [ite_eq_right h, mul_zero]
    rw [hfilt, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_z : ∀ z ∈ Z_eo, |β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z - β z.norm.natAbs * F_z z.norm.natAbs| ≤
        (M : ℝ) / ((boxP1 X : ℝ) * Lr ^ 8) := fun z hz => by
      rcases Finset.mem_filter.1 hz with ⟨hzB, hre, him⟩
      rw [← mul_sub, abs_mul]
      by_cases hβ0 : β z.norm.natAbs = 0
      · rw [hβ0, abs_zero, zero_mul]; positivity
      · have hcop : ∀ g ∈ oddSqfUpTo G₀, Nat.Coprime g z.norm.natAbs := fun g hg => by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hg1 : 1 ≤ g := (Finset.mem_Icc.1 (Finset.mem_filter.1 hg).1).1
          have hg_le : g ≤ G₀ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hg).1).2
          have hp_le : p ≤ G₀ := (Nat.le_of_dvd (by omega) (dvd_trans hpd (Nat.gcd_dvd_left _ _))).trans hg_le
          exact hβ_rough z.norm.natAbs hβ0 p hp (lt_of_le_of_lt hp_le hG0_lt_z1) (dvd_trans hpd (Nat.gcd_dvd_right _ _))
        exact (mul_le_of_le_one_left (abs_nonneg _) (hβ_le1 _)).trans
          (hXsw X hXsw_le M α hM_lo hM_hi hα z hzB hre him hcop)
    refine (Finset.sum_le_sum hper_z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardZ : (Z_eo.card : ℝ) ≤ 9 * ((X : ℝ) / (M : ℝ)) := by
      have h1 : Z_eo.card ≤ 9 * (X / M) := (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_zBox_le hXM1)
      exact ((Nat.cast_le (α := ℝ)).2 h1).trans (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))
    calc (Z_eo.card : ℝ) * ((M : ℝ) / ((boxP1 X : ℝ) * Lr ^ 8))
        ≤ (9 * ((X : ℝ) / (M : ℝ))) * ((M : ℝ) / (((X : ℝ) ^ ((1 : ℝ) / 4) / 8) * Lr ^ 8)) :=
          mul_le_mul hcardZ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hP1_ge (by positivity))) (by positivity) (by positivity)
      _ = (72 / Lr ^ 2) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          have hXdiv : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]; norm_num
          have h8 : Lr ^ 8 = Lr ^ 2 * Lr ^ 6 := by ring
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hx14 : (X : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
          rw [← hXdiv, h8]; field_simp [hMpos.ne', hx14, hlog_pos.ne']; ring
      _ ≤ ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hlog_ge]
  -- Step 3: Group Z_eo by m = z.norm.natAbs and replace fiber card with 2 * rhoCM m
  have hS3 : |(∑ z ∈ Z_eo, β z.norm.natAbs * F_z z.norm.natAbs) -
      (∑ m ∈ Finset.Icc 1 (X / M), β m * (2 * (rhoCM m : ℝ)) * F_z m)| ≤
      ((1 : ℝ) / 32) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    have hmaps : ∀ z ∈ Z_eo, z.norm.natAbs ∈ Finset.Icc 1 (X / M) := fun z hz => by
      have hzB := mem_zBox_iff.1 (Finset.mem_filter.1 hz).1
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfib_eq : ∀ m ∈ Finset.Icc 1 (X / M),
        ∑ z ∈ Z_eo.filter (fun z => z.norm.natAbs = m), β z.norm.natAbs * F_z z.norm.natAbs =
        ((Z_eo.filter (fun z => z.norm.natAbs = m)).card : ℝ) * (β m * F_z m) := fun m _ => by
      have h1 : ∀ z ∈ Z_eo.filter (fun z => z.norm.natAbs = m), β z.norm.natAbs * F_z z.norm.natAbs = β m * F_z m :=
        fun z hz => by rw [(Finset.mem_filter.1 hz).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hterm_zero : ∀ m ∈ Finset.Icc 1 (X / M),
        |(∑ z ∈ Z_eo.filter (fun z => z.norm.natAbs = m), β z.norm.natAbs * F_z z.norm.natAbs) -
          β m * (2 * (rhoCM m : ℝ)) * F_z m| ≤
        if ¬ Squarefree m ∧ ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ m then
          ((6 * cTwo405) * (2 * (16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ))))
        else 0 := fun m hm => by
      rw [hfib_eq m hm, show ((Z_eo.filter (fun z => z.norm.natAbs = m)).card : ℝ) * (β m * F_z m) -
          β m * (2 * (rhoCM m : ℝ)) * F_z m =
          (((Z_eo.filter (fun z => z.norm.natAbs = m)).card : ℝ) - 2 * (rhoCM m : ℝ)) * (β m * F_z m) by ring]
      by_cases hβ0 : β m = 0
      · rw [hβ0, zero_mul, mul_zero, abs_zero]; split_ifs <;> (have := cTwo_pos.1; have := cTwo_pos.2.1; positivity)
      · have hrough_m : ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ m := hβ_rough m hβ0
        have hm_odd : Odd m := by
          rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
          · exfalso; exact hrough_m 2 Nat.prime_two (by omega) ⟨k, by omega⟩
          · exact h
        by_cases hsqf : Squarefree m
        · rw [ite_eq_right (by tauto)]
          have hcard_eq : (Z_eo.filter (fun z => z.norm.natAbs = m)).card = 2 * rho m := by
            have hfeq : Z_eo.filter (fun z => z.norm.natAbs = m) =
                (zBox X M).filter (fun z => z.norm.natAbs = m ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im) := by
              ext z; simp only [Z_eo, Finset.mem_filter]; tauto
            rw [hfeq]
            exact card_zBox_norm_evenOdd_eq_two_mul_rho (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2 hm_odd hsqf
          rw [hcard_eq, rhoCM_eq_rho_of_odd_sqf hm_odd hsqf, Nat.cast_mul, Nat.cast_ofNat, sub_self, zero_mul, abs_zero]
        · rw [ite_eq_left ⟨hsqf, hrough_m⟩, abs_mul, abs_mul]
          have hFz_le : |F_z m| ≤ 2 * (16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ)) := by
            dsimp only [F_z]; rw [abs_mul]
            refine mul_le_mul hEG_abs ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)
            have hper_d : ∀ d ∈ Finset.Icc M (2 * M),
                |α d * (rhoCM d : ℝ) * coarseAngleProfile X z₀ J (d * m)| ≤ cTwo202 * (2 / (boxP1 X : ℝ)) := fun d hd => by
              by_cases hαd : α d = 0
              · rw [hαd, zero_mul, zero_mul, abs_zero]; have := cTwo_pos.1; positivity
              · have hdp := hsupp d hαd
                have hrough_d : ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ d := fun p hp hpz hpd => by
                  have := hdp.2.2.2.2.2 p (Nat.mem_primeFactors.2 ⟨hp, hpd, by have := (Finset.mem_Icc.1 hd).1; omega⟩); omega
                have hd_le_2X : d ≤ 2 * X := (Finset.mem_Icc.1 hd).2.trans (by omega)
                have hrho_d : (rhoCM d : ℝ) ≤ cTwo202 :=
                  ((Nat.cast_le (α := ℝ)).2 (rhoCM_le_two_pow_of_rough (X := 2 * X) (z₁ := z₁) (R := 201)
                    (by have := (Finset.mem_Icc.1 hd).1; omega) hd_le_2X (by omega : 2 ≤ z₁) h2X_lt_z1 hrough_d)).trans two_pow_201_le_cTwo202
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rhoCM d)), abs_of_nonneg (coarseAngleProfile_nonneg X z₀ J _)]
                exact mul_le_mul ((mul_le_of_le_one_left (Nat.cast_nonneg _) (typeIIAlphaSpec_abs_le_one hα d)).trans hrho_d)
                  (coarseAngleProfile_le_two_div_boxP1 hX100 hP1_16) (coarseAngleProfile_nonneg _ _ _ _) cTwo_pos.1.le
            refine (Finset.sum_le_sum hper_d).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcardM : ((Finset.Icc M (2 * M)).card : ℝ) ≤ 2 * (M : ℝ) := by
              have : (Finset.Icc M (2 * M)).card ≤ 2 * M := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            calc ((Finset.Icc M (2 * M)).card : ℝ) * (cTwo202 * (2 / (boxP1 X : ℝ)))
                ≤ (2 * (M : ℝ)) * (cTwo202 * (2 / (boxP1 X : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcardM (by have := cTwo_pos.1; positivity)
              _ ≤ 16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ) := by
                  have hP1pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
                  have hnn : (0 : ℝ) ≤ (M : ℝ) * cTwo202 / (boxP1 X : ℝ) := by have := cTwo_pos.1; positivity
                  linarith only [hnn, show (2 * (M : ℝ)) * (cTwo202 * (2 / (boxP1 X : ℝ))) = 4 * ((M : ℝ) * cTwo202 / (boxP1 X : ℝ)) by ring,
                    show 16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ) = 16 * ((M : ℝ) * cTwo202 / (boxP1 X : ℝ)) by ring]
          have hdiff_le : |((Z_eo.filter (fun z => z.norm.natAbs = m)).card : ℝ) - 2 * (rhoCM m : ℝ)| ≤ 6 * cTwo405 := by
            have hm_le_2X : m ≤ 2 * X := (Finset.mem_Icc.1 hm).2.trans (by have := Nat.div_le_self X M; omega)
            have hdiv_m : (m.divisors.card : ℝ) ≤ cTwo202 :=
              ((Nat.cast_le (α := ℝ)).2 (card_divisors_le_two_pow_of_rough (Finset.mem_Icc.1 hm).1 hm_le_2X hz1_ge3 h2X_lt_z1 hrough_m)).trans two_pow_201_le_cTwo202
            have hfib_m : ((Z_eo.filter (fun z => z.norm.natAbs = m)).card : ℝ) ≤ 4 * cTwo405 := by
              have hsub : Z_eo.filter (fun z => z.norm.natAbs = m) ⊆ (zBox X M).filter (fun z => z.norm.natAbs = m) :=
                Finset.filter_subset_filter _ (Finset.filter_subset _ _)
              have h1 : ((Z_eo.filter (fun z => z.norm.natAbs = m)).card : ℝ) ≤ 4 * (m.divisors.card : ℝ) ^ 2 := by
                exact_mod_cast (Finset.card_le_card hsub).trans (card_zBox_norm_eq_le_four_mul_divisors_sq (Finset.mem_Icc.1 hm).1 hm_odd)
              calc _ ≤ 4 * cTwo202 ^ 2 := h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_m 2) (by norm_num))
                _ = 4 * (cTwo202 * cTwo202) := by ring
                _ ≤ 4 * cTwo405 := mul_le_mul_of_nonneg_left cTwo202_sq_le_cTwo405 (by norm_num)
            have h202_le_405 : cTwo202 ≤ cTwo405 := by
              unfold cTwo202 cTwo405; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hrho_m : (rhoCM m : ℝ) ≤ cTwo405 :=
              (((Nat.cast_le (α := ℝ)).2 (rhoCM_le_two_pow_of_rough (Finset.mem_Icc.1 hm).1 hm_le_2X (by omega : 2 ≤ z₁) h2X_lt_z1 hrough_m)).trans two_pow_201_le_cTwo202).trans h202_le_405
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
              linarith only [hfib_m, hrho_m])
          have hβFz : |β m| * |F_z m| ≤ 2 * (16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ)) :=
            (mul_le_of_le_one_left (abs_nonneg _) (hβ_le1 m)).trans hFz_le
          exact mul_le_mul hdiff_le hβFz (by positivity) (by have := cTwo_pos.2.1; positivity)
    refine (Finset.sum_le_sum hterm_zero).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hbad := card_nonSqf_rough_Icc_le (N := X / M) hz1_ge3
    have hXM_R : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
    have hz1_ge : (X : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ (z₁ : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 200))
      have h10 : (10 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
        have ha : (10 : ℝ) ≤ Lr ^ (40 : ℝ) := by
          rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact (by linarith only [hlog_ge] : (10 : ℝ) ≤ Lr).trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
        exact ha.trans hXl'
      linarith only [hfl, h10]
    have hconst_le : (6 * cTwo405) * (2 * (16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ))) ≤
        192 * cTwo610 * (M : ℝ) / (boxP1 X : ℝ) := by
      have h1 := cTwo405_mul_cTwo202_le_cTwo610
      have hP1pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
      have hrew : (6 * cTwo405) * (2 * (16 * (M : ℝ) * cTwo202 / (boxP1 X : ℝ))) =
          192 * (cTwo405 * cTwo202) * (M : ℝ) / (boxP1 X : ℝ) := by ring
      rw [hrew]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Nat.cast_nonneg _)) hP1pos.le
    calc _ ≤ (2 * ((X : ℝ) / (M : ℝ)) / ((X : ℝ) ^ ((1 : ℝ) / 200) / 2)) * (192 * cTwo610 * (M : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4) / 8)) :=
          mul_le_mul (hbad.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hXM_R (by norm_num)) (by positivity) hz1_ge))
            (hconst_le.trans (div_le_div_of_nonneg_left (by have := cTwo_pos.2.2; positivity) (by positivity) hP1_ge))
            (by have := cTwo_pos.1; have := cTwo_pos.2.1; positivity) (by positivity)
      _ = (6144 * cTwo610 * Lr ^ 6 / (X : ℝ) ^ ((1 : ℝ) / 200)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          have hXdiv : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]; norm_num
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hx14 : (X : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
          have hx200 : (X : ℝ) ^ ((1 : ℝ) / 200) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
          rw [← hXdiv]; field_simp [hMpos.ne', hx14, hx200, hlog_pos.ne']; ring
      _ ≤ ((1 : ℝ) / 32) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hC := (le_max_right _ _).trans hlog_C
          have h7 : 32 * 6144 * cTwo610 * Lr ^ 6 ≤ Lr ^ (40 : ℝ) := by
            rw [show (40 : ℝ) = ((1 + 6 + 33 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add, pow_add, pow_one]
            have h33 : (1 : ℝ) ≤ Lr ^ 33 := one_le_pow₀ (by linarith only [hlog_ge])
            have h1 : 32 * 6144 * cTwo610 ≤ Lr := by linarith only [hC, cTwo_pos.2.2]
            calc 32 * 6144 * cTwo610 * Lr ^ 6 ≤ Lr * Lr ^ 6 := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ ≤ Lr * Lr ^ 6 * Lr ^ 33 := le_mul_of_one_le_right (by positivity) h33
          linarith only [h7, hXl']
  -- Step 4: Replace 8 * E_G by 1 / C2Const
  have hS4 : |(∑ m ∈ Finset.Icc 1 (X / M), β m * (2 * (rhoCM m : ℝ)) * F_z m) -
      (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * (coarseAngleProfile X z₀ J (d * m) / 4))| ≤
      ((1 : ℝ) / 32) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    have hrewL : ∑ m ∈ Finset.Icc 1 (X / M), β m * (2 * (rhoCM m : ℝ)) * F_z m =
        ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          α d * β m * ((rhoCM (d * m) : ℝ) * (8 * E_G)) * (coarseAngleProfile X z₀ J (d * m) / 4) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [F_z]; rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [rhoCM_mul, Nat.cast_mul]; ring
    rw [hrewL, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_dm : ∀ d ∈ Finset.Icc M (2 * M),
        |∑ m ∈ Finset.Icc 1 (X / M), α d * β m * ((rhoCM (d * m) : ℝ) * (8 * E_G)) * (coarseAngleProfile X z₀ J (d * m) / 4) -
          ∑ m ∈ Finset.Icc 1 (X / M), α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * (coarseAngleProfile X z₀ J (d * m) / 4)| ≤
        ∑ _m ∈ Finset.Icc 1 (X / M), (600000 / Lr ^ 7) * (cTwo202 * (1 / (boxP1 X : ℝ))) := fun d hd => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hfac : α d * β m * ((rhoCM (d * m) : ℝ) * (8 * E_G)) * (coarseAngleProfile X z₀ J (d * m) / 4) -
          α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * (coarseAngleProfile X z₀ J (d * m) / 4) =
          (8 * E_G - 1 / C2Const) * (α d * β m * (rhoCM (d * m) : ℝ) * (coarseAngleProfile X z₀ J (d * m) / 4)) := by ring
      rw [hfac, abs_mul]
      by_cases h0 : α d = 0 ∨ β m = 0
      · rcases h0 with h | h <;> (simp [h]; have := cTwo_pos.1; positivity)
      · push Not at h0
        have hdp := hsupp d h0.1
        have hdm_le : d * m ≤ 2 * X := by
          have h1 := (Finset.mem_Icc.1 hd).2
          have h2 : M * m ≤ X := (Nat.mul_le_mul_left M (Finset.mem_Icc.1 hm).2).trans (Nat.mul_div_le X M)
          calc d * m ≤ (2 * M) * m := Nat.mul_le_mul_right m h1
            _ = 2 * (M * m) := by ring
            _ ≤ 2 * X := Nat.mul_le_mul_left 2 h2
        have hrough : ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ d * m := fun p hp hpz hpdm => by
          rcases hp.dvd_mul.1 hpdm with hpd | hpm
          · have := hdp.2.2.2.2.2 p (Nat.mem_primeFactors.2 ⟨hp, hpd, by have := (Finset.mem_Icc.1 hd).1; omega⟩); omega
          · exact hβ_rough m h0.2 p hp hpz hpm
        have hrho_dm : (rhoCM (d * m) : ℝ) ≤ cTwo202 :=
          ((Nat.cast_le (α := ℝ)).2 (rhoCM_le_two_pow_of_rough
            (Nat.mul_pos (le_trans hM1 (Finset.mem_Icc.1 hd).1) (Finset.mem_Icc.1 hm).1)
            hdm_le (by omega : 2 ≤ z₁) h2X_lt_z1 hrough)).trans two_pow_201_le_cTwo202
        have hprof : coarseAngleProfile X z₀ J (d * m) / 4 ≤ 1 / (boxP1 X : ℝ) := by
          have := coarseAngleProfile_le_two_div_boxP1 (z₀ := z₀) (J := J) (n := d * m) hX100 hP1_16
          linarith [show (2 : ℝ) / (boxP1 X : ℝ) / 4 = (1 / 2 : ℝ) * (1 / (boxP1 X : ℝ)) by ring,
            show (0 : ℝ) ≤ 1 / (boxP1 X : ℝ) by positivity]
        have hbody : |α d * β m * (rhoCM (d * m) : ℝ) * (coarseAngleProfile X z₀ J (d * m) / 4)| ≤ cTwo202 * (1 / (boxP1 X : ℝ)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rhoCM (d * m))),
            abs_of_nonneg (div_nonneg (coarseAngleProfile_nonneg _ _ _ _) (by norm_num))]
          have hab : |α d| * |β m| ≤ 1 :=
            (mul_le_mul (typeIIAlphaSpec_abs_le_one hα d) (hβ_le1 m) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact mul_le_mul ((mul_le_of_le_one_left (Nat.cast_nonneg _) hab).trans hrho_dm) hprof
            (div_nonneg (coarseAngleProfile_nonneg _ _ _ _) (by norm_num)) cTwo_pos.1.le
        exact mul_le_mul hEuler hbody (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hper_dm).trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_prod : ((Finset.Icc M (2 * M)).card : ℝ) * ((Finset.Icc 1 (X / M)).card : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 : (Finset.Icc M (2 * M)).card ≤ 2 * M := by rw [Nat.card_Icc]; omega
      have h2 : (Finset.Icc 1 (X / M)).card = X / M := by rw [Nat.card_Icc]; simp
      have h3 : (2 * M) * (X / M) ≤ 2 * X := by
        calc (2 * M) * (X / M) = 2 * (M * (X / M)) := by ring
          _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.mul_div_le X M)
      exact_mod_cast (Nat.mul_le_mul h1 h2.le).trans h3
    calc ((Finset.Icc M (2 * M)).card : ℝ) * (((Finset.Icc 1 (X / M)).card : ℝ) *
            ((600000 / Lr ^ 7) * (cTwo202 * (1 / (boxP1 X : ℝ)))))
        = (((Finset.Icc M (2 * M)).card : ℝ) * ((Finset.Icc 1 (X / M)).card : ℝ)) *
            ((600000 / Lr ^ 7) * (cTwo202 * (1 / (boxP1 X : ℝ)))) := by ring
      _ ≤ (2 * (X : ℝ)) * ((600000 / Lr ^ 7) * (cTwo202 * (1 / ((X : ℝ) ^ ((1 : ℝ) / 4) / 8)))) :=
          mul_le_mul hcard_prod (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity) hP1_ge) cTwo_pos.1.le) (by positivity))
            (mul_nonneg (by positivity) (mul_nonneg cTwo_pos.1.le (div_nonneg zero_le_one (Nat.cast_nonneg _)))) (by positivity)
      _ = (9600000 * cTwo202 / Lr) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          have hXdiv : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]; norm_num
          have h7 : Lr ^ 7 = Lr * Lr ^ 6 := by ring
          have hx14 : (X : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
          rw [← hXdiv, h7]; field_simp [hx14, hlog_pos.ne']; ring
      _ ≤ ((1 : ℝ) / 32) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ hlog_pos (by norm_num)]
          have hC := (le_max_right _ _).trans hlog_C
          have h202_le : cTwo202 ≤ cTwo610 := by unfold cTwo202 cTwo610; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith only [hC, h202_le, cTwo_pos.1, cTwo_pos.2.2]
  -- Step 5: Replace coarseAngleProfile / 4 by boxProfileWeight and restore Icc 2 X guard
  have hS5 : |(∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * (coarseAngleProfile X z₀ J (d * m) / 4)) -
      (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0)| ≤
      ((1 : ℝ) / 32) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by
    have hdrop_ite : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0) =
        ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * boxProfileWeight X z₀ (d * m) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
      unfold boxModel
      split_ifs with h
      · ring
      · rw [boxProfileWeight_eq_zero_of_not_Icc hX100 h, mul_zero]
    rw [hdrop_ite, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hC2_pos : 0 < C2Const := by linarith only [C2Const_bounds.1]
    have hinv_le2 : 1 / (4 * C2Const) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [C2Const_bounds.1]
    calc ∑ d ∈ Finset.Icc M (2 * M), |∑ m ∈ Finset.Icc 1 (X / M), _ - ∑ m ∈ Finset.Icc 1 (X / M), _|
        ≤ ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            (1 / (4 * C2Const)) * (|α d| * |β m| * (rhoCM (d * m) : ℝ) *
              |coarseAngleProfile X z₀ J (d * m) - 4 * boxProfileWeight X z₀ (d * m)|) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          have hfac : α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * (coarseAngleProfile X z₀ J (d * m) / 4) -
              α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * boxProfileWeight X z₀ (d * m) =
              (1 / (4 * C2Const)) * (α d * β m * (rhoCM (d * m) : ℝ) *
                (coarseAngleProfile X z₀ J (d * m) - 4 * boxProfileWeight X z₀ (d * m))) := by ring
          rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * C2Const)),
            abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rhoCM (d * m)))]
      _ ≤ ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            2 * (|α d| * |β m| * (rhoCM (d * m) : ℝ) *
              |coarseAngleProfile X z₀ J (d * m) - 4 * boxProfileWeight X z₀ (d * m)|) :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right hinv_le2 (by positivity)
      _ = 2 * ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            |α d| * |β m| * (rhoCM (d * m) : ℝ) *
              |coarseAngleProfile X z₀ J (d * m) - 4 * boxProfileWeight X z₀ (d * m)| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (((1 : ℝ) / 64) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6)) :=
          mul_le_mul_of_nonneg_left (hXp X hXp_le M α β hM_lo hM_hi hα hβ_le1 hβ_rough) (by norm_num)
      _ = ((1 : ℝ) / 32) * ((X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6) := by ring
  -- Combine Steps 1-5
  set T1 := ∑ z ∈ zBox X M, β z.norm.natAbs * dispModelEAlpha X z₀ H M G₀ α z
  set T2 := ∑ z ∈ zBox X M, β z.norm.natAbs * dispModelCoarse X z₀ J M G₀ α z
  set T3 := ∑ z ∈ Z_eo, β z.norm.natAbs * F_z z.norm.natAbs
  set T4 := ∑ m ∈ Finset.Icc 1 (X / M), β m * (2 * (rhoCM m : ℝ)) * F_z m
  set T5 := ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
    α d * β m * ((rhoCM (d * m) : ℝ) / C2Const) * (coarseAngleProfile X z₀ J (d * m) / 4)
  set T6 := ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
    if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0
  have htri : |T1 - T6| ≤ |T1 - T2| + |T2 - T3| + |T3 - T4| + |T4 - T5| + |T5 - T6| := by
    have h1 : T1 - T6 = (T1 - T2) + ((T2 - T3) + ((T3 - T4) + ((T4 - T5) + (T5 - T6)))) := by ring
    rw [h1]
    have ha := abs_add_le (T1 - T2) ((T2 - T3) + ((T3 - T4) + ((T4 - T5) + (T5 - T6))))
    have hb := abs_add_le (T2 - T3) ((T3 - T4) + ((T4 - T5) + (T5 - T6)))
    have hc := abs_add_le (T3 - T4) ((T4 - T5) + (T5 - T6))
    have hd := abs_add_le (T4 - T5) (T5 - T6)
    linarith only [ha, hb, hc, hd]
  have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / Lr ^ 6 := by positivity
  linarith only [htri, hS1, hS2, hS3, hS4, hS5, hnn]

end WeightedModelApprox

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
