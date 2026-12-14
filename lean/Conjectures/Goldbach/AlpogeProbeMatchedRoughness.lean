import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace AlpogeMatchedRoughness

open Finset Filter MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer
open scoped BigOperators Classical Topology

noncomputable section

private lemma truncated_singular_ge_four_fifths :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → ∀ n : ℕ, 0 < n → n ≤ P ^ 4 → Even n →
      (4 / 5 : ℝ) ≤ truncatedSingular n P := by
  obtain ⟨C, hC, herr⟩ := truncated_singular_error (by norm_num : (0 : ℝ) < 1 / 16)
  have htop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (5 * C))
  refine ⟨max 2 K, ?_⟩
  intro P hP n hn hsize heven
  obtain ⟨hp, hk⟩ := max_le_iff.mp hP
  have hp0 : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hsp := Real.sqrt_pos.mpr hp0
  have hu : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n : ℝ) ≤ (P : ℝ) ^ 4)
      (by norm_num : 0 ≤ (1 / 16 : ℝ))).trans_eq
    rw [← Real.rpow_natCast (P : ℝ) 4, ← Real.rpow_mul hp0.le]
    norm_num
  have hv : (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (P : ℝ) := by
    rw [← Real.rpow_add hp0, Real.sqrt_eq_rpow]
    norm_num
  have hB : C * (n : ℝ) ^ (1 / 16 : ℝ) / Real.sqrt (P : ℝ) ≤ 1 / 5 := by
    apply (div_le_iff₀ hsp).2
    have hh := hK P hk
    change 5 * C ≤ (P : ℝ) ^ (1 / 4 : ℝ) at hh
    nlinarith only [mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp0.le (1 / 4)), hv]
  have hh := (abs_le.mp ((herr n P hn (by omega)).trans hB)).2
  have hl := singular_product_lower heven P hp
  have hp2 : 2 ≤ (P : ℝ) := by exact_mod_cast hp
  have hg : (1 : ℝ) ≤ (P : ℝ) / ((P : ℝ) - 1) := (le_div_iff₀ (by linarith)).2 (by linarith)
  linarith

private lemma majorArcCoefficient_lower_sharp :
    ∃ P₀ : ℕ, ∀ (P n : ℕ) (X : ℝ), P₀ ≤ P → 0 < X →
      X / 3 ≤ (n : ℝ) → (n : ℝ) ≤ X → n ≤ P ^ 4 → Even n →
      (7 / 10 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) ≤ ‖majorArcCoefficient X P n‖ := by
  obtain ⟨A, hA, hErr⟩ := majorArcCoefficient_error (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨P₁, hPos⟩ := truncated_singular_ge_four_fifths
  have htop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P₂, hP₂⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (180 * A))
  refine ⟨max 2 (max P₁ P₂), ?_⟩
  intro P n X hP hX hthird hnx hsize heven
  have hP1 : P₁ ≤ P := (le_max_left P₁ P₂).trans ((le_max_right 2 _).trans hP)
  have hP2 : P₂ ≤ P := (le_max_right P₁ P₂).trans ((le_max_right 2 _).trans hP)
  have hPpos : 0 < P := by have := (le_max_left 2 _).trans hP; omega
  have hPr : 0 < (P : ℝ) := Nat.cast_pos.mpr hPpos
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  have hts := hPos P hP1 n hn hsize heven
  have h2 := hP₂ P hP2
  change 180 * A ≤ (P : ℝ) ^ (1 / 4 : ℝ) at h2
  have hsmall : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n : ℝ) ≤ (P : ℝ) ^ 4)
      (by norm_num : 0 ≤ (1 / 16 : ℝ))).trans_eq
    rw [← Real.rpow_natCast (P : ℝ) 4, ← Real.rpow_mul hPr.le]
    norm_num
  have hsq : (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (P : ℝ) := by
    rw [← Real.rpow_add hPr, Real.sqrt_eq_rpow]
    norm_num
  have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(n : ℝ) / X) := by
    have hneg1 : (-1 : ℝ) ≤ -(n : ℝ) / X := by
      rw [le_div_iff₀ hX]
      linarith
    have h1 : Real.exp (-1) ≤ Real.exp (-(n : ℝ) / X) := Real.exp_le_exp.mpr hneg1
    have h2e : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
    exact h2e.trans h1
  have hnum : 180 * A * (n : ℝ) ^ (1 / 16 : ℝ) ≤ Real.sqrt (P : ℝ) := by
    calc
      180 * A * (n : ℝ) ^ (1 / 16 : ℝ)
        ≤ (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul h2 hsmall (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
      _ = Real.sqrt (P : ℝ) := hsq
  have herr_le : 2 * X / Real.sqrt (P : ℝ) * (A * (n : ℝ) ^ (1 / 16 : ℝ)) ≤
      (1 / 10 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
    have hsp := Real.sqrt_pos.mpr hPr
    have hstep1 : 2 * X / Real.sqrt (P : ℝ) * (A * (n : ℝ) ^ (1 / 16 : ℝ)) ≤ X / 90 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hsp (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hnum hX.le
      linarith
    have hstep2 : X / 90 ≤ (1 / 10 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
      nlinarith
    exact hstep1.trans hstep2
  have hmain := hErr hX hPpos hn
  have htri := norm_sub_norm_le
    ((truncatedSingular n P * ((n : ℝ) * Real.exp (-(n : ℝ) / X)) : ℝ) : ℂ)
    (majorArcCoefficient X P n)
  rw [norm_sub_rev] at htri
  have hpos_term : 0 ≤ truncatedSingular n P * ((n : ℝ) * Real.exp (-(n : ℝ) / X)) :=
    mul_nonneg (by linarith) (by positivity)
  have hnorm_main :
      ‖((truncatedSingular n P * ((n : ℝ) * Real.exp (-(n : ℝ) / X)) : ℝ) : ℂ)‖ =
      truncatedSingular n P * ((n : ℝ) * Real.exp (-(n : ℝ) / X)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos_term]
  rw [hnorm_main] at htri
  have hts_mul : (4 / 5 : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) / X)) ≤
      truncatedSingular n P * ((n : ℝ) * Real.exp (-(n : ℝ) / X)) :=
    mul_le_mul_of_nonneg_right hts (by positivity)
  linarith

private lemma mangoldtConvolution_split (n : ℕ) (hn : 2 ≤ n) :
    mangoldtConvolution n ≤
      (((Finset.Icc 1 (n - 1)).filter fun x => x.Prime ∧ (n - x).Prime).card : ℝ) *
        (Real.log (n : ℝ)) ^ 2 +
      2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ) := by
  let nonp : ℕ → ℝ := fun k => if k.Prime then 0 else vonMangoldt k
  have hnonp_sum : ∑ k ∈ range (n + 1), nonp k = Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    have hset : range (n + 1) = insert 0 (Ioc 0 n) := by
      ext k; simp only [mem_range, mem_insert, mem_Ioc]; omega
    rw [hset, sum_insert (by simp)]
    simp only [nonp, Nat.not_prime_zero, ite_false, ArithmeticFunction.map_zero, zero_add]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k.Prime <;> simp [h]
  have hlog (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log (n : ℝ) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa only [ArithmeticFunction.map_zero] using Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0)
        (by exact_mod_cast hk))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  unfold mangoldtConvolution
  rw [← Finset.sum_filter_add_sum_filter_not (range (n + 1)) (fun k => k.Prime ∧ (n - k).Prime)]
  have hprime_part :
      ∑ k ∈ (range (n + 1)).filter (fun k => k.Prime ∧ (n - k).Prime),
        vonMangoldt k * vonMangoldt (n - k) ≤
      (((Finset.Icc 1 (n - 1)).filter fun x => x.Prime ∧ (n - x).Prime).card : ℝ) *
        (Real.log (n : ℝ)) ^ 2 := by
    have hset_eq : (range (n + 1)).filter (fun k => k.Prime ∧ (n - k).Prime) =
        (Finset.Icc 1 (n - 1)).filter (fun x => x.Prime ∧ (n - x).Prime) := by
      ext k
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨hk, hkp, hnkp⟩
        have h1 := hkp.two_le
        have h2 := hnkp.two_le
        exact ⟨⟨by omega, by omega⟩, hkp, hnkp⟩
      · rintro ⟨⟨h1, h2⟩, hkp, hnkp⟩
        exact ⟨by omega, hkp, hnkp⟩
    rw [hset_eq]
    calc
      ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun x => x.Prime ∧ (n - x).Prime),
          vonMangoldt k * vonMangoldt (n - k)
        ≤ ∑ _k ∈ (Finset.Icc 1 (n - 1)).filter (fun x => x.Prime ∧ (n - x).Prime),
            (Real.log (n : ℝ)) ^ 2 := by
          refine sum_le_sum fun k hk => ?_
          have hkm := mem_Icc.mp (mem_filter.mp hk).1
          rw [sq]
          exact mul_le_mul (hlog k (by omega)) (hlog (n - k) (by omega))
            vonMangoldt_nonneg hlog_nn
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hnonprime_part :
      ∑ k ∈ (range (n + 1)).filter (fun k => ¬ (k.Prime ∧ (n - k).Prime)),
        vonMangoldt k * vonMangoldt (n - k) ≤
      2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ) := by
    have hpoint : ∀ k ∈ (range (n + 1)).filter (fun k => ¬ (k.Prime ∧ (n - k).Prime)),
        vonMangoldt k * vonMangoldt (n - k) ≤ (nonp k + nonp (n - k)) * Real.log (n : ℝ) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
      have hnot : ¬ (k.Prime ∧ (n - k).Prime) := (mem_filter.mp hk).2
      by_cases hkp : k.Prime
      · have hnkp : ¬ (n - k).Prime := fun h => hnot ⟨hkp, h⟩
        have h1 : nonp (n - k) = vonMangoldt (n - k) := by simp [nonp, hnkp]
        have h0 : 0 ≤ nonp k := by dsimp [nonp]; by_cases h : k.Prime <;> simp [h, vonMangoldt_nonneg]
        calc
          vonMangoldt k * vonMangoldt (n - k)
            ≤ Real.log (n : ℝ) * vonMangoldt (n - k) :=
              mul_le_mul_of_nonneg_right (hlog k hkn) vonMangoldt_nonneg
          _ = nonp (n - k) * Real.log (n : ℝ) := by rw [h1, mul_comm]
          _ ≤ (nonp k + nonp (n - k)) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hlog_nn
      · have h1 : nonp k = vonMangoldt k := by simp [nonp, hkp]
        have h0 : 0 ≤ nonp (n - k) := by dsimp [nonp]; by_cases h : (n - k).Prime <;> simp [h, vonMangoldt_nonneg]
        calc
          vonMangoldt k * vonMangoldt (n - k)
            ≤ vonMangoldt k * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left (hlog (n - k) (by omega)) vonMangoldt_nonneg
          _ = nonp k * Real.log (n : ℝ) := by rw [h1]
          _ ≤ (nonp k + nonp (n - k)) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    have hnonp_nn : ∀ k, 0 ≤ (nonp k + nonp (n - k)) * Real.log (n : ℝ) := fun k => by
      have h1 : 0 ≤ nonp k := by dsimp [nonp]; by_cases h : k.Prime <;> simp [h, vonMangoldt_nonneg]
      have h2 : 0 ≤ nonp (n - k) := by dsimp [nonp]; by_cases h : (n - k).Prime <;> simp [h, vonMangoldt_nonneg]
      exact mul_nonneg (add_nonneg h1 h2) hlog_nn
    calc
      ∑ k ∈ (range (n + 1)).filter (fun k => ¬ (k.Prime ∧ (n - k).Prime)),
          vonMangoldt k * vonMangoldt (n - k)
        ≤ ∑ k ∈ (range (n + 1)).filter (fun k => ¬ (k.Prime ∧ (n - k).Prime)),
            (nonp k + nonp (n - k)) * Real.log (n : ℝ) := sum_le_sum hpoint
      _ ≤ ∑ k ∈ range (n + 1), (nonp k + nonp (n - k)) * Real.log (n : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hnonp_nn k
      _ = (∑ k ∈ range (n + 1), nonp k + ∑ k ∈ range (n + 1), nonp (n - k)) * Real.log (n : ℝ) := by
          rw [← sum_mul, sum_add_distrib]
      _ = 2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ) := by
          have hrefl : ∑ k ∈ range (n + 1), nonp (n - k) = ∑ k ∈ range (n + 1), nonp k := by
            simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect nonp (n + 1)
          rw [hrefl, hnonp_sum]
          ring
  linarith

private lemma nonprime_tail_eventually :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
    (div_pos (by norm_num : (0 : ℝ) < 1 / 10) (mul_pos (by norm_num : (0 : ℝ) < 2) hA))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hL)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 N).trans hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hbd := hN n ((le_max_right 1 N).trans hn)
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hn0 _), ← Real.sqrt_eq_rpow] at hbd
  have hpsi : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤ A * Real.sqrt (n : ℝ) := by
    have h1 := hK (n : ℝ)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))
  calc
    2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ)
      ≤ 2 * (A * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by gcongr
    _ = (2 * A * Real.log (n : ℝ)) * Real.sqrt (n : ℝ) := by ring
    _ ≤ (2 * A * ((1 / 10) / (2 * A) * Real.sqrt (n : ℝ))) * Real.sqrt (n : ℝ) := by
        gcongr
    _ = (1 / 10 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        field_simp [hA.ne']
    _ = (1 / 10 : ℝ) * (n : ℝ) := by rw [Real.mul_self_sqrt hn0]

set_option maxHeartbeats 1500000 in
private lemma mean_square_and_main_term :
    ∃ (A : ℝ) (N_arc : ℕ), 0 < A ∧ ∀ X : ℕ, N_arc ≤ X →
      ∃ Q : ℕ,
        (∀ n : ℕ, (X : ℝ) / 3 ≤ (n : ℝ) → n ≤ X → Even n →
          (7 / 10 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) ≤
            ‖fourierCoeff (fun t => (arcModel (X : ℝ) (Q : ℝ) Q (majorProfile (X : ℝ)) t) ^ 2) (n : ℤ)‖) ∧
        ∑ n ∈ range (X + 1),
          ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) -
            fourierCoeff (fun t => (arcModel (X : ℝ) (Q : ℝ) Q (majorProfile (X : ℝ)) t) ^ 2) (n : ℤ)‖ ^ 2 ≤
          A * (X : ℝ) ^ (11 / 4 : ℝ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have he : (0 : ℝ) < 1 / 4 := by norm_num
  have hη : (0 : ℝ) < (1 / 4 : ℝ) / 3 := by norm_num
  obtain ⟨L, hL, Hloc⟩ := rational_arc_error LFunction_eq_zero_re hη
  obtain ⟨B, hB, Hminor⟩ := minor_profile_bound hη
  obtain ⟨D, hD, Henergy⟩ := combined_arc_energy hη
  obtain ⟨P₀, Hlower⟩ := majorArcCoefficient_lower_sharp
  obtain ⟨X₀, _, Hcut⟩ := exists_arc_cutoffs P₀
  let N_arc := ⌈max 256 X₀⌉₊
  let A := (L + B) ^ 2 * D
  refine ⟨A, N_arc, by positivity, ?_⟩
  intro X hX
  have hx : max 256 X₀ ≤ (X : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hX)
  have h256 : (256 : ℝ) ≤ (X : ℝ) := (le_max_left ..).trans hx
  have h1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hp : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨M, Q, hPQ, hQ, hQM, hMs, hs, hdir, hwidth, hpow, hsize⟩ :=
    Hcut (X : ℝ) ((le_max_right ..).trans hx)
  have hQx : (Q : ℝ) ≤ (X : ℝ) :=
    ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  refine ⟨Q, ?_, ?_⟩
  · intro n hthird hn heven
    rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
    exact Hlower Q n (X : ℝ) hPQ hp hthird (Nat.cast_le.mpr hn)
      (hn.trans (by exact_mod_cast hpow)) heven
  · let F := positiveFrequencySeries (mangoldtWeight (X : ℝ))
    let V := arcModel (X : ℝ) (Q : ℝ) Q (majorProfile (X : ℝ))
    let S := (X : ℝ) ^ (3 / 4 + (1 / 4 : ℝ) / 3)
    have hsup := global_error_of_rational_approximations F (majorProfile (X : ℝ))
      hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
      (show 0 ≤ B * S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
      (A := L * S)
      (fun i hi b hb => by
        obtain ⟨hq, hqM, _, ha⟩ := mem_majorArcIndices.mp hi
        exact Hloc (X : ℝ) i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
      (fun i hi b _ hminor => by
        obtain ⟨hq, hqM, _, _⟩ := mem_majorArcIndices.mp hi
        exact Hminor hp hq hQ
          (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1)))
          hsize hminor)
    have hF : MemLp F 2 haarAddCircle :=
      (series_continuous (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hV := arcModel_memLp (X : ℝ) (Q : ℝ) Q _ (majorProfile_continuous hp) 2
    have hcoeff := finite_coefficient_error (range (X + 1)) F V hF hV
      (Filter.Eventually.of_forall hsup)
    have hco (n : ℕ) : fourierCoeff (fun t => (F t) ^ 2) (n : ℤ) =
        ((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) :=
      mangoldt_series_coefficient h1 n
    simp only [hco] at hcoeff
    apply hcoeff.trans
    calc
      _ ≤ (L * S + B * S) ^ 2 * (D * (X : ℝ) ^ (1 + (1 / 4 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (Henergy (X : ℝ) Q h1 hQ hQx hs) (sq_nonneg _)
      _ = A * ((X : ℝ) ^ (3 / 4 + (1 / 4 : ℝ) / 3) * (X : ℝ) ^ (3 / 4 + (1 / 4 : ℝ) / 3) *
            (X : ℝ) ^ (1 + (1 / 4 : ℝ) / 3)) := by dsimp [A, S]; ring
      _ = A * (X : ℝ) ^ (11 / 4 : ℝ) := by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp]
        congr 2
        norm_num

private lemma even_Icc_card_ge {N : ℕ} (hN : Even N) :
    (N : ℝ) / 2 ≤ (((Finset.Icc N (2 * N)).filter Even).card : ℝ) := by
  obtain ⟨k, hk⟩ := hN
  let f : ℕ → ℕ := fun j => N + 2 * j
  have hinj : (range (k + 1)).card ≤ ((Finset.Icc N (2 * N)).filter Even).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      dsimp only [f]
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k + j, by omega⟩⟩
    · intro j₁ _ j₂ _ heq
      dsimp only [f] at heq
      omega
  rw [Finset.card_range] at hinj
  have h1 : (N : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [hk]
    push_cast
    linarith
  exact h1.trans (by exact_mod_cast hinj)

end

end AlpogeMatchedRoughness

theorem Conjectures.Goldbach.AlpogeProbeMatchedRoughness : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N:ℝ)
    let R : ℕ → ℝ := fun m => ((Finset.Icc 1 (m-1)).filter fun x => x.Prime ∧ (m-x).Prime).card
    let B := (Finset.Icc N (2*N)).filter fun m => Even m
    (N:ℝ)^3 ≤ 10*L^4*∑ m ∈ B, R m*R (m+2)) := by
  classical
  dsimp only
  open AlpogeMatchedRoughness GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer Finset Filter in
  obtain ⟨A, N_arc, hA, hMS⟩ := AlpogeMatchedRoughness.mean_square_and_main_term
  obtain ⟨N₁, hTail⟩ := AlpogeMatchedRoughness.nonprime_tail_eventually
  let C_bad : ℝ := 900 * A * (3 : ℝ) ^ (11 / 4 : ℝ)
  have hCbad_pos : 0 < C_bad := by dsimp [C_bad]; positivity
  have hpow_tend := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hpow_tend.eventually_ge_atTop (200 * C_bad))
  let N₃ : ℕ := ⌈Real.exp (100 * Real.log 3)⌉₊
  let N₀ : ℕ := max (max N_arc N₁) (max (max N₂ N₃) 100)
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  have hN_arc : N_arc ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₁ : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₂_le : N₂ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN₃ : N₃ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN100 : 100 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let L : ℝ := Real.log (N : ℝ)
  have hL_ge : 100 * Real.log 3 ≤ L := by
    have hexp : Real.exp (100 * Real.log 3) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN₃)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hL_pos : 0 < L := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  let R : ℕ → ℝ := fun m => ((Finset.Icc 1 (m - 1)).filter fun x => x.Prime ∧ (m - x).Prime).card
  let B := (Finset.Icc N (2 * N)).filter fun m => Even m
  let X : ℕ := 2 * N + 2
  have hX_arc : N_arc ≤ X := by omega
  obtain ⟨Q, hMain, hMean⟩ := hMS X hX_arc
  let V : ℕ → ℂ := fun n =>
    fourierCoeff (fun t => (arcModel (X : ℝ) (Q : ℝ) Q (majorProfile (X : ℝ)) t) ^ 2) (n : ℤ)
  let Bad := (Finset.Icc N X).filter fun n =>
    Even n ∧ mangoldtConvolution n < (3 / 5 : ℝ) * (n : ℝ)
  have hBad_card : (Bad.card : ℝ) ≤ C_bad * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hsub : Bad ⊆ Finset.range (X + 1) := by
      intro n hn
      have hle : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (by omega)
    have hterm : ∀ n ∈ Bad,
        ((1 / 30 : ℝ) * (N : ℝ)) ^ 2 ≤
          ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ ^ 2 := by
      intro n hn
      obtain ⟨hnI, hnEven, hnLow⟩ := Finset.mem_filter.mp hn
      obtain ⟨hNn, hnX⟩ := Finset.mem_Icc.mp hnI
      have hthird : (X : ℝ) / 3 ≤ (n : ℝ) := by
        have : X ≤ 3 * n := by dsimp [X]; omega
        have hR : (X : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast this
        linarith
      have hV := hMain n hthird hnX hnEven
      have hexp_pos : 0 < Real.exp (-(n : ℝ) / X) := Real.exp_pos _
      have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(n : ℝ) / X) := by
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have hneg1 : (-1 : ℝ) ≤ -(n : ℝ) / X := by
          rw [le_div_iff₀ hXpos]
          have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
          linarith
        have h1 : Real.exp (-1) ≤ Real.exp (-(n : ℝ) / X) := Real.exp_le_exp.mpr hneg1
        have h2e : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
        exact h2e.trans h1
      have hmc_nn : 0 ≤ mangoldtConvolution n :=
        Finset.sum_nonneg fun k _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
      have hnorm_mc : ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ)‖ =
          Real.exp (-(n : ℝ) / X) * mangoldtConvolution n := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp_pos.le hmc_nn)]
      have htri := norm_sub_norm_le (V n) ((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ)
      rw [norm_sub_rev, hnorm_mc] at htri
      have hupper : Real.exp (-(n : ℝ) / X) * mangoldtConvolution n ≤
          (3 / 5 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
        have := mul_le_mul_of_nonneg_left hnLow.le hexp_pos.le
        linarith
      have hdiff_ge : (1 / 30 : ℝ) * (N : ℝ) ≤
          ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ := by
        have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
        have h1 : (1 / 10 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) ≤
            ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ := by linarith
        have h2 : (1 / 30 : ℝ) * (N : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
          nlinarith
        exact h2.trans h1
      exact pow_le_pow_left₀ (by positivity) hdiff_ge 2
    have hsum_ge : (Bad.card : ℝ) * ((1 / 30 : ℝ) * (N : ℝ)) ^ 2 ≤ A * (X : ℝ) ^ (11 / 4 : ℝ) := by
      calc
        (Bad.card : ℝ) * ((1 / 30 : ℝ) * (N : ℝ)) ^ 2
          = ∑ _n ∈ Bad, ((1 / 30 : ℝ) * (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Bad, ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ ^ 2 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.range (X + 1),
              ‖((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ) - V n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ ≤ A * (X : ℝ) ^ (11 / 4 : ℝ) := hMean
    have hX_le : (X : ℝ) ≤ 3 * (N : ℝ) := by
      have : X ≤ 3 * N := by dsimp [X]; omega
      exact_mod_cast this
    have hXpow : (X : ℝ) ^ (11 / 4 : ℝ) ≤ (3 : ℝ) ^ (11 / 4 : ℝ) * (N : ℝ) ^ (11 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hNR_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg X) hX_le (by norm_num)
    have hNpow : (N : ℝ) ^ (11 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNR_pos]
      norm_num
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hNR_pos 2
    have hcomb : (Bad.card : ℝ) * ((1 / 900 : ℝ) * (N : ℝ) ^ 2) ≤
        (A * (3 : ℝ) ^ (11 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) * (N : ℝ) ^ 2 := by
      have h1 : ((1 / 30 : ℝ) * (N : ℝ)) ^ 2 = (1 / 900 : ℝ) * (N : ℝ) ^ 2 := by ring
      rw [← h1]
      calc
        _ ≤ A * (X : ℝ) ^ (11 / 4 : ℝ) := hsum_ge
        _ ≤ A * ((3 : ℝ) ^ (11 / 4 : ℝ) * (N : ℝ) ^ (11 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hXpow hA.le
        _ = (A * (3 : ℝ) ^ (11 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) * (N : ℝ) ^ 2 := by
            rw [hNpow]; ring
    have hcancel : (Bad.card : ℝ) * (1 / 900 : ℝ) ≤ A * (3 : ℝ) ^ (11 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      nlinarith
    dsimp only [C_bad]
    linarith
  let G := B.filter fun m => m ∉ Bad ∧ m + 2 ∉ Bad
  have hG_card : (49 / 100 : ℝ) * (N : ℝ) ≤ (G.card : ℝ) := by
    have hcover : B ⊆ G ∪ (B.filter fun m => m ∈ Bad) ∪ (B.filter fun m => m + 2 ∈ Bad) := by
      intro m hm
      by_cases h1 : m ∈ Bad
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h1⟩))
      · by_cases h2 : m + 2 ∈ Bad
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩))
    have hc1 : (B.filter fun m => m ∈ Bad).card ≤ Bad.card :=
      Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
    have hc2 : (B.filter fun m => m + 2 ∈ Bad).card ≤ Bad.card := by
      refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ ?_
      · intro m hm; exact (Finset.mem_filter.mp hm).2
      · intro m₁ _ m₂ _ heq
        dsimp only at heq
        omega
    have hcard_nat : B.card ≤ G.card + 2 * Bad.card := by
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le (G ∪ B.filter fun m => m ∈ Bad) (B.filter fun m => m + 2 ∈ Bad)
      have h3 := Finset.card_union_le G (B.filter fun m => m ∈ Bad)
      omega
    have hBge : (N : ℝ) / 2 ≤ (B.card : ℝ) := AlpogeMatchedRoughness.even_Icc_card_ge hEven
    have hcard_R : (B.card : ℝ) ≤ (G.card : ℝ) + 2 * (Bad.card : ℝ) := by exact_mod_cast hcard_nat
    have hsmall : 2 * C_bad * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 100 : ℝ) * (N : ℝ) := by
      have hN2 := hN₂ N hN₂_le
      change 200 * C_bad ≤ (N : ℝ) ^ (1 / 4 : ℝ) at hN2
      have hsplit : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNR_pos]
        norm_num
      nlinarith [mul_le_mul_of_nonneg_right hN2 (Real.rpow_nonneg hNR_pos.le (3 / 4 : ℝ)), hsplit]
    linarith
  have hR_good : ∀ m : ℕ, m ∈ Finset.Icc N X → Even m → m ∉ Bad →
      (49 / 100 : ℝ) * (N : ℝ) / L ^ 2 ≤ R m := by
    intro m hmI hmEven hmNotBad
    obtain ⟨hNm, hmX⟩ := Finset.mem_Icc.mp hmI
    have hmc_ge : (3 / 5 : ℝ) * (m : ℝ) ≤ mangoldtConvolution m := by
      by_contra hlt
      exact hmNotBad (Finset.mem_filter.mpr ⟨hmI, hmEven, lt_of_not_ge hlt⟩)
    have hsplit := AlpogeMatchedRoughness.mangoldtConvolution_split m (by omega)
    have htail := hTail m (by omega)
    have hRlog : (1 / 2 : ℝ) * (m : ℝ) ≤ R m * (Real.log (m : ℝ)) ^ 2 := by
      dsimp only [R]
      linarith
    have hlog_le : Real.log (m : ℝ) ≤ (101 / 100 : ℝ) * L := by
      have hm3N : (m : ℝ) ≤ 3 * (N : ℝ) := by
        have : m ≤ 3 * N := by dsimp [X] at hmX; omega
        exact_mod_cast this
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h1 : Real.log (m : ℝ) ≤ Real.log (3 * (N : ℝ)) := Real.log_le_log hmpos hm3N
      rw [Real.log_mul (by norm_num) hNR_pos.ne'] at h1
      linarith
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hlog_sq : (Real.log (m : ℝ)) ^ 2 ≤ ((101 / 100 : ℝ) * L) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hRnn : 0 ≤ R m := by dsimp only [R]; positivity
    have hRm_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ R m * ((101 / 100 : ℝ) * L) ^ 2 := by
      have hNmR : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hNm
      calc
        (1 / 2 : ℝ) * (N : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) := by linarith
        _ ≤ R m * (Real.log (m : ℝ)) ^ 2 := hRlog
        _ ≤ R m * ((101 / 100 : ℝ) * L) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq hRnn
    rw [div_le_iff₀ (pow_pos hL_pos 2)]
    have hcoef : (49 / 100 : ℝ) * (101 / 100 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
    nlinarith [sq_nonneg L]
  have hsum_G : (49 / 100 : ℝ) * (N : ℝ) * ((2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4) ≤
      ∑ m ∈ B, R m * R (m + 2) := by
    have hGsub : G ⊆ B := Finset.filter_subset _ _
    have hterm_G : ∀ m ∈ G, (2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4 ≤ R m * R (m + 2) := by
      intro m hm
      obtain ⟨hmB, h1, h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, hmEven⟩ := Finset.mem_filter.mp hmB
      obtain ⟨hNm, hm2N⟩ := Finset.mem_Icc.mp hmI
      have hmX : m ∈ Finset.Icc N X := Finset.mem_Icc.mpr ⟨hNm, by dsimp [X]; omega⟩
      have hm2X : m + 2 ∈ Finset.Icc N X := Finset.mem_Icc.mpr ⟨by omega, by dsimp [X]; omega⟩
      have hm2Even : Even (m + 2) := hmEven.add ⟨1, rfl⟩
      have hR1 := hR_good m hmX hmEven h1
      have hR2 := hR_good (m + 2) hm2X hm2Even h2
      have hmul := mul_le_mul hR1 hR2 (by positivity) (by dsimp only [R]; positivity)
      calc
        (2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4
          = ((49 / 100 : ℝ) * (N : ℝ) / L ^ 2) * ((49 / 100 : ℝ) * (N : ℝ) / L ^ 2) := by ring
        _ ≤ R m * R (m + 2) := hmul
    calc
      (49 / 100 : ℝ) * (N : ℝ) * ((2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4)
        ≤ (G.card : ℝ) * ((2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4) :=
          mul_le_mul_of_nonneg_right hG_card (by positivity)
      _ = ∑ _m ∈ G, ((2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ G, R m * R (m + 2) := Finset.sum_le_sum hterm_G
      _ ≤ ∑ m ∈ B, R m * R (m + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hGsub fun m _ _ => by dsimp only [R]; positivity
  have hL4_pos : 0 < L ^ 4 := pow_pos hL_pos 4
  have h10 := mul_le_mul_of_nonneg_left hsum_G (show (0 : ℝ) ≤ 10 * L ^ 4 by positivity)
  have hsimp : 10 * L ^ 4 * ((49 / 100 : ℝ) * (N : ℝ) * ((2401 / 10000 : ℝ) * (N : ℝ) ^ 2 / L ^ 4)) =
      (117649 / 100000 : ℝ) * (N : ℝ) ^ 3 := by
    field_simp [hL4_pos.ne']
    ring
  rw [hsimp] at h10
  have hN3_pos : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  linarith
