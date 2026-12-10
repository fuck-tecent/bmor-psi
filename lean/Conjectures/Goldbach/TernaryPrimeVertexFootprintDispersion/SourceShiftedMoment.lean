import Mathlib
import Main
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceShiftedMomentA

namespace KcFirstPrimePlace

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma sq_norm_sub_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v)]

private lemma L2_sub_bound {F J : AddCircle (1 : ℝ) → ℂ} {A B : ℝ}
    (hF : MemLp F 2 haarAddCircle) (hJ : MemLp J 2 haarAddCircle)
    (hFA : ∫ x, ‖F x‖ ^ 2 ∂haarAddCircle ≤ A)
    (hJB : ∫ x, ‖J x‖ ^ 2 ∂haarAddCircle ≤ B) :
    ∫ x, ‖F x - J x‖ ^ 2 ∂haarAddCircle ≤ 2 * A + 2 * B := by
  have hD : MemLp (fun x => F x - J x) 2 haarAddCircle := hF.sub hJ
  have hD2 : Integrable (fun x => ‖F x - J x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  have hintF : Integrable (fun x => ‖F x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hintJ : Integrable (fun x => ‖J x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).mp hJ
  have h1 : ∫ x, ‖F x - J x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x, (2 * ‖F x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle :=
    MeasureTheory.integral_mono hD2 ((hintF.const_mul 2).add (hintJ.const_mul 2))
      (fun x => sq_norm_sub_le (F x) (J x))
  have h2 : ∫ x, (2 * ‖F x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle =
      2 * (∫ x, ‖F x‖ ^ 2 ∂haarAddCircle) + 2 * (∫ x, ‖J x‖ ^ 2 ∂haarAddCircle) := by
    rw [MeasureTheory.integral_add (hintF.const_mul 2) (hintJ.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  exact h1.trans (h2.le.trans (add_le_add (mul_le_mul_of_nonneg_left hFA (by norm_num))
    (mul_le_mul_of_nonneg_left hJB (by norm_num))))

/-- Energy of `E = circleDiscrepancy N` bounded by `(800 + 2 * CJ) * N * log(3N)`. -/
private lemma circleDiscrepancy_L2_le {N CJ : ℝ} (hN : 3 ≤ N)
    (hJ_en : ∫ x : AddCircle (1 : ℝ), ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * N * Real.log (3 * N)) :
    ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ∂haarAddCircle ≤
      (800 + 2 * CJ) * N * Real.log (3 * N) := by
  have hN0 : 0 < N := by linarith
  have hS_cont : Continuous (positiveFrequencySeries (mangoldtWeight N)) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hS2 : MemLp (positiveFrequencySeries (mangoldtWeight N)) 2 haarAddCircle := by
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
      (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
  have hJ2 : MemLp (arcModel N (arcQ N) (arcQ N) (majorProfile N)) 2 haarAddCircle :=
    arcModel_memLp N (arcQ N) (arcQ N) (majorProfile N) (majorProfile_continuous hN0) 2
  have h := L2_sub_bound hS2 hJ2 (mangoldt_series_energy_sharp hN) hJ_en
  have heq : 2 * (400 * N * Real.log (3 * N)) + 2 * (CJ * N * Real.log (3 * N)) =
      (800 + 2 * CJ) * N * Real.log (3 * N) := by ring
  rw [heq] at h
  exact h

/-- Pointwise-in-`y` `2j`-th moment bound for `∫ (S(x+y)S(x) - J1(x+y)J1(x)) * TB(x) dx`. -/
private lemma shifted_circle_pointwise_2j
    {N h C7 CJ y : ℝ} {B' : Finset ℕ} {Q0 n0 n1 k_step m' m j : ℕ}
    (hN : 3 ≤ N) (hj : 1 ≤ j) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ arcQ N)
    (hQ0_ratio : Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ))
    (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m') (hm'_le_m : m' ≤ m)
    (hh_def : h = ((n1 - n0 : ℕ) : ℝ)) (hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h) (hh_le_N : h ≤ N)
    (hC7 : 0 < C7) (hCJ : 0 < CJ)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (arcQ N : ℝ)))
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hJ_en : ∫ x : AddCircle (1 : ℝ), ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * N * Real.log (3 * N))
    (hlem7 : ∀ β : ℝ, ∑ r ∈ Finset.range k_step,
      ∫ t in -(1 / h)..(1 / h),
        ‖circleDiscrepancy N ((β + (r : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      C7 * N * Real.sqrt ((k_step : ℝ) / h) * (Real.log (3 * N)) ^ 2) :
    let K0 : ℝ := 40 * max 1 C7 * (800 + 2 * max 1 CJ) ^ 2
    ‖∫ x : AddCircle (1 : ℝ),
        (positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
            positiveFrequencySeries (mangoldtWeight N) x -
          arcModelLow N Q0 (arcQ N) (x + (y : AddCircle (1 : ℝ))) *
            arcModelLow N Q0 (arcQ N) x) *
          (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      (16 * K0) ^ j * N ^ (2 * j) * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B' := by
  dsimp only
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set Q := arcQ N
  set L := Real.log (3 * N)
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (N / 3) := arcQ_le_sqrt hN
  have h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
    rw [Real.sq_sqrt (by positivity)] at this; linarith
  have hQ_le_N : (Q : ℝ) ≤ N := arcQ_le_N hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let S_fn := positiveFrequencySeries (mangoldtWeight N)
  let J_fn := arcModel N (Q : ℝ) Q (majorProfile N)
  let J1_fn := arcModelLow N Q0 Q
  let J2_fn := arcModelHigh N Q0 Q
  let E_fn := circleDiscrepancy N
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  let CJ' : ℝ := max 1 CJ
  let C7' : ℝ := max 1 C7
  let CE : ℝ := 800 + 2 * CJ'
  let K0 : ℝ := 40 * C7' * CE ^ 2
  have hCJ'1 : 1 ≤ CJ' := le_max_left _ _
  have hC7'1 : 1 ≤ C7' := le_max_left _ _
  have hCE1 : 1 ≤ CE := by dsimp [CE]; linarith
  have hCJ_le_CE : CJ' ≤ CE := by dsimp [CE]; linarith
  have hS_cont : Continuous S_fn := series_continuous (mangoldtWeight_summable hN1)
  have hS2 : MemLp S_fn 2 haarAddCircle := by
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable MS (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
  have hJ2_mem : MemLp J_fn 2 haarAddCircle := arcModel_memLp N (Q : ℝ) Q (majorProfile N) (majorProfile_continuous hN0) 2
  have hE2_mem : MemLp E_fn 2 haarAddCircle := hS2.sub hJ2_mem
  have hJ2H_mem : MemLp J2_fn 2 haarAddCircle := arcModelHigh_memLp hN0 Q0 Q 2
  have hJ_sh : MemLp (fun x => J_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hJ2_mem.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hE_sh : MemLp (fun x => E_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hE2_mem.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hJ2H_sh : MemLp (fun x => J2_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hJ2H_mem.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hTB_cont : Continuous TB := by dsimp only [TB]; fun_prop
  have hTB_bd : ∀ x, ‖TB x‖ ≤ (B'.card : ℝ) := fun x => by
    calc ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
      _ = (B'.card : ℝ) := by simp
  have hint_prod : ∀ (A B : AddCircle (1 : ℝ) → ℂ), MemLp A 2 haarAddCircle → MemLp B 2 haarAddCircle →
      Integrable (fun x => A x * B x * TB x) haarAddCircle := fun A B hA hB => by
    have hp := hA.integrable_mul hB
    refine (hp.norm.mul_const (B'.card : ℝ)).mono' (hp.aestronglyMeasurable.mul hTB_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hTB_bd x) (norm_nonneg _)
  have h1 := hint_prod _ _ hJ2H_sh hJ2H_mem
  have h2 := hint_prod _ _ hJ2_mem hE_sh
  have h3 := hint_prod _ _ hJ_sh hE2_mem
  have h4 := hint_prod _ _ hE_sh hE2_mem
  have hsplit : ∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * TB x ∂haarAddCircle =
      (∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle) +
      (∫ x, J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x ∂haarAddCircle) +
      (∫ x, J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle) +
      (∫ x, E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle) := by
    have hpt : ∀ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * TB x =
        ((J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x +
          J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x) +
          J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x) +
          E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x := fun x => by
      have hs := shifted_circle_product_split hN hQ0 hQ0Q hy x
      dsimp only [S_fn, J1_fn, J2_fn, J_fn, E_fn, Q] at hs ⊢
      linear_combination (TB x) * hs
    have h12 : Integrable (fun x => J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x +
        J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x) haarAddCircle := h1.add h2
    have h123 : Integrable (fun x => J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x +
        J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x +
        J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x) haarAddCircle := h12.add h3
    simp_rw [hpt]
    rw [MeasureTheory.integral_add h123 h4, MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2]
  have hJ_en' : ∫ x, ‖J_fn x‖ ^ 2 ∂haarAddCircle ≤ CJ' * N * L :=
    hJ_en.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 CJ) hN0.le) hL0.le)
  have hE_en' : ∫ x, ‖E_fn x‖ ^ 2 ∂haarAddCircle ≤ CE * N * L := by
    have h := circleDiscrepancy_L2_le hN hJ_en
    have hc : 800 + 2 * CJ ≤ CE := by dsimp [CE, CJ']; linarith [le_max_right (1 : ℝ) CJ]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hN0.le) hL0.le)
  have hJ_en_CE : ∫ x, ‖J_fn x‖ ^ 2 ∂haarAddCircle ≤ CE * N * L :=
    hJ_en'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCJ_le_CE hN0.le) hL0.le)
  have hE_nat_nn : 0 ≤ energyNat j B' := by
    unfold energyNat; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hsqrt_le : Real.sqrt (m' : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm'_le_m)
  set M_rhs := K0 ^ j * N ^ (2 * j) * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B'
  have hM_nn : 0 ≤ M_rhs := mul_nonneg (by positivity) hE_nat_nn
  -- Bound Term 1 (`J2`)
  have ht1 : ‖∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs := by
    have h0 := arcModelHigh_shifted_holder_2j (Q0 := Q0) (Q := Q) (B' := B') hN0 hj y
    have hL2 := (arcModelHigh_L2_le hN0 hQ0 hQ0Q h3Q2).trans hJ_en'
    have hL4 := arcModelHigh_L4_le hN hQ0 hQ0Q h3Q2 hQ_le_N
    have hNQ0 : N ^ 3 / (Q0 : ℝ) ^ 2 ≤ N ^ 2 * Real.sqrt (m : ℝ) := by
      have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
      have hsq : N / Real.sqrt (m : ℝ) ≤ (Q0 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hQ0_ratio 2
        rw [div_pow, Real.sq_sqrt hN0.le, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul hm_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at this
        exact this
      rw [div_le_iff₀ (pow_pos hQ0_pos 2)]
      calc N ^ 3 = N ^ 2 * Real.sqrt (m : ℝ) * (N / Real.sqrt (m : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
        _ ≤ N ^ 2 * Real.sqrt (m : ℝ) * (Q0 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hL4' : ∫ x, ‖J2_fn x‖ ^ 4 ∂haarAddCircle ≤ 32 * N ^ 2 * L ^ 3 * Real.sqrt (m : ℝ) := by
      calc ∫ x, ‖J2_fn x‖ ^ 4 ∂haarAddCircle
          ≤ 32 * N ^ 3 * L ^ 3 / (Q0 : ℝ) ^ 2 := hL4
        _ = 32 * L ^ 3 * (N ^ 3 / (Q0 : ℝ) ^ 2) := by ring
        _ ≤ 32 * L ^ 3 * (N ^ 2 * Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hNQ0 (by positivity)
        _ = 32 * N ^ 2 * L ^ 3 * Real.sqrt (m : ℝ) := by ring
    have hpow2 := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hL2 (2 * j - 2)
    have hcomb := h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul hpow2 hL4'
      (MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 4) (by positivity)) hE_nat_nn)
    have hc_le : CJ' ^ (2 * j - 2) * 32 ≤ K0 ^ j := by
      have h1 : CJ' ^ (2 * j - 2) ≤ (CJ' ^ 2) ^ j := by rw [← pow_mul]; exact pow_le_pow_right₀ hCJ'1 (by omega)
      have h2 : (32 : ℝ) ≤ (40 * C7') ^ j := (by linarith : (32 : ℝ) ≤ 40 * C7').trans
        (by simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 40 * C7') hj)
      have h3 : (CJ' ^ 2) ^ j ≤ (CE ^ 2) ^ j :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hCJ_le_CE 2) j
      calc CJ' ^ (2 * j - 2) * 32 ≤ (CE ^ 2) ^ j * (40 * C7') ^ j :=
            mul_le_mul (h1.trans h3) h2 (by norm_num) (by positivity)
        _ = K0 ^ j := by rw [← mul_pow]; dsimp [K0]; ring
    have hNpow : N ^ (2 * j - 2) * N ^ 2 = N ^ (2 * j) := by rw [← pow_add]; congr 1; omega
    have hLpow : L ^ (2 * j - 2) * L ^ 3 = L ^ (2 * j + 1) := by rw [← pow_add]; congr 1; omega
    refine hcomb.trans ?_
    have heq : (CJ' * N * L) ^ (2 * j - 2) * (32 * N ^ 2 * L ^ 3 * Real.sqrt (m : ℝ)) * energyNat j B' =
        (CJ' ^ (2 * j - 2) * 32) * (N ^ (2 * j - 2) * N ^ 2) * (L ^ (2 * j - 2) * L ^ 3) *
          Real.sqrt (m : ℝ) * energyNat j B' := by rw [mul_pow, mul_pow]; ring
    rw [heq, hNpow, hLpow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity)) (by positivity))
      (Real.sqrt_nonneg _)) hE_nat_nn
  -- Common algebraic helper for the 3 cross terms
  have hcross_gen : ∀ (A D : AddCircle (1 : ℝ) → ℂ),
      MemLp A 2 haarAddCircle → MemLp D 2 haarAddCircle →
      (∫ x, ‖A x‖ ^ 2 ∂haarAddCircle ≤ CE * N * L) →
      (∫ x, ‖D x‖ ^ 2 ∂haarAddCircle ≤ CE * N * L) →
      (∫ x, ‖D x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle ≤
        20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B') →
      ‖∫ x, A x * D x * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs := by
    intro A D hA hD hAe hDe hDs
    have hp := product_holder_2j (B' := B') hj hA hD
    have hAp := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hAe j
    have hDp := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hDe (j - 1)
    have hcomb := hp.trans (mul_le_mul hAp
      (mul_le_mul hDs hDp (pow_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) _) (mul_nonneg (by positivity) hE_nat_nn))
      (mul_nonneg (MeasureTheory.integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
        (pow_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) _))
      (by positivity))
    have hc_le : 20 * (j : ℝ) * C7 * (CE ^ j * CE ^ (j - 1)) ≤ K0 ^ j := by
      have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
      have h20 : (20 : ℝ) ≤ (20 : ℝ) ^ j := by simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 20) hj
      have hC7p : C7 ≤ C7' ^ j := (le_max_right (1 : ℝ) C7).trans (by
        have h1 : C7' ^ 1 ≤ C7' ^ j := pow_le_pow_right₀ hC7'1 hj
        rwa [pow_one] at h1)
      have hCEp : CE ^ j * CE ^ (j - 1) ≤ (CE ^ 2) ^ j := by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hCE1 (by omega)
      calc 20 * (j : ℝ) * C7 * (CE ^ j * CE ^ (j - 1))
          ≤ ((20 : ℝ) ^ j * (2 : ℝ) ^ j * C7' ^ j) * (CE ^ 2) ^ j := by
            have h1 := mul_le_mul h20 hj2 (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul h1 hC7p hC7.le (by positivity)) hCEp (by positivity) (by positivity)
        _ = K0 ^ j := by rw [← mul_pow, ← mul_pow, ← mul_pow]; dsimp [K0]; ring
    have hNpow : N ^ j * N * N ^ (j - 1) = N ^ (2 * j) := by rw [← pow_succ, ← pow_add]; congr 1; omega
    have hLpow : L ^ j * L ^ 2 * L ^ (j - 1) = L ^ (2 * j + 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
    refine hcomb.trans ?_
    have heq : (CE * N * L) ^ j * ((20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B') *
          (CE * N * L) ^ (j - 1)) =
        (20 * (j : ℝ) * C7 * (CE ^ j * CE ^ (j - 1))) * (N ^ j * N * N ^ (j - 1)) *
          (L ^ j * L ^ 2 * L ^ (j - 1)) * Real.sqrt (m' : ℝ) * energyNat j B' := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    rw [heq, hNpow, hLpow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le (by positivity)) (by positivity)) hsqrt_le (Real.sqrt_nonneg _) (by positivity))
      hE_nat_nn
  have hE_sh_en : ∫ x, ‖E_fn (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle ≤ CE * N * L := by
    rw [MeasureTheory.integral_add_right_eq_self (fun x => ‖E_fn x‖ ^ 2) (y : AddCircle (1 : ℝ))]; exact hE_en'
  have hJ_sh_en : ∫ x, ‖J_fn (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle ≤ CE * N * L := by
    rw [MeasureTheory.integral_add_right_eq_self (fun x => ‖J_fn x‖ ^ 2) (y : AddCircle (1 : ℝ))]; exact hJ_en_CE
  have hsob_y := sobolev_grid_energy_pow_shifted y hN hj hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h hh_le_N hC7
    hge_n0 hle_n1 hdvd_step hlem7
  have hsob_0 : ∫ x, ‖E_fn x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle ≤
      20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B' := by
    have h0 := sobolev_grid_energy_pow_shifted 0 hN hj hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h hh_le_N hC7
      hge_n0 hle_n1 hdvd_step hlem7
    simpa [E_fn, TB] using h0
  have ht2 := hcross_gen J_fn (fun x => E_fn (x + (y : AddCircle (1 : ℝ)))) hJ2_mem hE_sh hJ_en_CE hE_sh_en hsob_y
  have ht3 := hcross_gen (fun x => J_fn (x + (y : AddCircle (1 : ℝ)))) E_fn hJ_sh hE2_mem hJ_sh_en hE_en' hsob_0
  have ht4 := hcross_gen (fun x => E_fn (x + (y : AddCircle (1 : ℝ)))) E_fn hE_sh hE2_mem hE_sh_en hE_en' hsob_0
  -- Combine all 4 terms via `max`
  rw [hsplit]
  set a1 := ‖∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle‖
  set a2 := ‖∫ x, J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x ∂haarAddCircle‖
  set a3 := ‖∫ x, J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle‖
  set a4 := ‖∫ x, E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle‖
  let M4 := max (max a1 a2) (max a3 a4)
  have hM4_nn : 0 ≤ M4 := le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have htri : ‖(∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle) +
      (∫ x, J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x ∂haarAddCircle) +
      (∫ x, J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle) +
      (∫ x, E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle)‖ ≤ 4 * M4 := by
    have h123 := norm_add_le
      ((∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle) +
        (∫ x, J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x ∂haarAddCircle) +
        (∫ x, J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle))
      (∫ x, E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle)
    have h12 := norm_add_le
      ((∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle) +
        (∫ x, J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x ∂haarAddCircle))
      (∫ x, J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x * TB x ∂haarAddCircle)
    have h1' := norm_add_le
      (∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * TB x ∂haarAddCircle)
      (∫ x, J_fn x * E_fn (x + (y : AddCircle (1 : ℝ))) * TB x ∂haarAddCircle)
    have ha1 : a1 ≤ M4 := (le_max_left _ _).trans (le_max_left _ _)
    have ha2 : a2 ≤ M4 := (le_max_right _ _).trans (le_max_left _ _)
    have ha3 : a3 ≤ M4 := (le_max_left _ _).trans (le_max_right _ _)
    have ha4 : a4 ≤ M4 := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hM4_pow : M4 ^ (2 * j) ≤ M_rhs := by
    dsimp only [M4]
    rcases le_total (max a1 a2) (max a3 a4) with h | h
    · rw [max_eq_right h]
      rcases le_total a3 a4 with h' | h'
      · rw [max_eq_right h']; exact ht4
      · rw [max_eq_left h']; exact ht3
    · rw [max_eq_left h]
      rcases le_total a1 a2 with h' | h'
      · rw [max_eq_right h']; exact ht2
      · rw [max_eq_left h']; exact ht1
  calc _ ≤ (4 * M4) ^ (2 * j) := pow_le_pow_left₀ (norm_nonneg _) htri (2 * j)
    _ = 16 ^ j * M4 ^ (2 * j) := by rw [mul_pow, pow_mul]; norm_num
    _ ≤ 16 ^ j * M_rhs := mul_le_mul_of_nonneg_left hM4_pow (by positivity)
    _ = (16 * K0) ^ j * N ^ (2 * j) * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B' := by
        dsimp only [M_rhs]; rw [mul_pow 16 K0 j]; ring

/-- Uniform `2j`-th moment inequality for same-sign smoothed-box Goldbach deviations on progressions. -/
theorem shifted_box_moment_bound :
    ∃ N0 C_mom : ℝ, 3000 ≤ N0 ∧ 1 ≤ C_mom ∧
      ∀ (N ϑ sgn a₀ b₀ : ℝ) (a d : ℤ) (m : ℕ) (B : Finset ℤ),
        N0 ≤ N → N ^ (-1 / 10 : ℝ) ≤ ϑ → ϑ ≤ 1 → |sgn| = 1 →
        a₀ ≤ b₀ → b₀ - a₀ ≤ 3 * N → d ≠ 0 →
        (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 < (m : ℝ) →
        2 ≤ B.card →
        (∀ n ∈ B, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
          N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
          (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
            sgn * ((∑ t ∈ Finset.range (n.toNat + 1),
              smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ (t : ℝ) *
                (primeWeight t * primeWeight (n.toNat - t))) -
              (∫ v in (0 : ℝ)..(n.toNat : ℝ),
                smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
                singularSeriesS n.toNat)) →
        ∀ j : ℕ, 1 ≤ j →
          (B.card : ℝ) ^ (2 * j) ≤
            (C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
              Real.sqrt (m : ℝ) * energy j B := by
  have hGRH : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2 :=
    fun q _ ψ _ s h0 h1 hz => LFunction_eq_zero_re q ψ s h0 h1 hz
  obtain ⟨C7, hC7, hlem7⟩ := translated_grid_l2 hGRH
  obtain ⟨CJ, hCJ, hJ_en⟩ := arcModel_energy_sharp
  obtain ⟨C_main, hC_main, hMain⟩ := majorArcLow_shifted_main_term_error
  let K_err : ℝ := max (10 ^ 6) (10 ^ 6 * (C_main + 1))
  let N0 : ℝ := max (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ))
  let K0 : ℝ := 40 * max 1 C7 * (800 + 2 * max 1 CJ) ^ 2
  let C_mom : ℝ := (16 * Real.exp 2 * 64) ^ 2 * (16 * K0)
  have hN0_ge : 3000 ≤ N0 := le_trans (by norm_num) (le_max_left _ _)
  have hK0_ge1 : 1 ≤ K0 := by
    dsimp [K0]
    have h1 : (1 : ℝ) ≤ max 1 C7 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (800 + 2 * max 1 CJ) ^ 2 := by nlinarith [le_max_left (1 : ℝ) CJ]
    nlinarith
  have hCmom1 : 1 ≤ C_mom := by
    dsimp [C_mom]; have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num); nlinarith
  refine ⟨N0, C_mom, hN0_ge, hCmom1, ?_⟩
  intro N ϑ sgn a₀ b₀ a d m B hN_ge hϑ0 hϑ1 hsgn_abs hab hba hd hm_big hBcard2 hBprop j hj
  have hN3000 : 3000 ≤ N := hN0_ge.trans hN_ge
  have hN3 : 3 ≤ N := by linarith
  have hN0_pos : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0_pos _) hϑ0
  set Q := arcQ N
  set R := Real.sqrt (2 * Real.log (64 / ϑ))
  set σ := ϑ * N / (64 * R)
  set Q0 := max (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
  set η1 := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))
  obtain ⟨hR_pos, hσ_pos, hσ_le_N, hQ0_ge16, hQ0_le_Q, hQ0_N14, hQ0_ratio, h2N_Q06, hση_sqrtL, hση_ge1⟩ :=
    q0_params_ok (le_max_left _ _) hN_ge hϑ0 hϑ1 hm_big
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (N / 3) := arcQ_le_sqrt hN3
  have hQ_ge : Real.sqrt (N / 3) / 2 ≤ (Q : ℝ) := sqrt_div_two_le_arcQ hN3
  have h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2; rw [Real.sq_sqrt (by positivity)] at this; linarith
  have hη1_pos : 0 < η1 := by
    have hQ0p : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
    have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast arcQ_ge_one hN3
    dsimp [η1]; positivity
  -- Convert `B : Finset ℤ` to `B' : Finset ℕ` and extract progression geometry
  have hB_nonneg : ∀ z ∈ B, 0 ≤ z := fun z hz => by
    obtain ⟨_, _, _, hlo, _, _, _⟩ := hBprop z hz
    exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by linarith)
  obtain ⟨hcard_eq, henergy_eq⟩ := energyNat_eq_energy_of_nonneg j B hB_nonneg
  let B' : Finset ℕ := B.image Int.toNat
  have hB'_card2 : 2 ≤ B'.card := by rw [hcard_eq]; exact hBcard2
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'_mem : ∀ n ∈ B', (n : ℤ) ∈ B := fun n hn => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn; rwa [Int.toNat_of_nonneg (hB_nonneg z hz)]
  have hB'_props : ∀ n ∈ B', N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n <
        sgn * ((∑ t ∈ Finset.range (n + 1), smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n) := by
    intro n hn
    obtain ⟨_, _, _, hlo, hhi, hev, hsgn⟩ := hBprop (n : ℤ) (hB'_mem n hn)
    refine ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, ?_, by simpa [Int.toNat_natCast, Int.cast_natCast] using hsgn⟩
    obtain ⟨r, hr⟩ := hev; exact ⟨r.toNat, by omega⟩
  let n0 := B'.min' hB'_ne
  let n1 := B'.max' hB'_ne
  have hge_n0 : ∀ n ∈ B', n0 ≤ n := fun n hn => Finset.min'_le B' n hn
  have hle_n1 : ∀ n ∈ B', n ≤ n1 := fun n hn => Finset.le_max' B' n hn
  have hn0_lt_n1 : n0 < n1 := by
    by_contra hle
    have hsub : B' ⊆ {n0} := fun n hn => Finset.mem_singleton.mpr (by have := hge_n0 n hn; have := hle_n1 n hn; omega)
    have := (Finset.card_le_card hsub).trans (by simp : ({n0} : Finset ℕ).card ≤ 1); omega
  let k_step := d.natAbs
  have hk_step_pos : 1 ≤ k_step := Int.natAbs_pos.mpr hd
  have hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0) := fun n hn => by
    obtain ⟨kn, _, hkn, _, _, _, _⟩ := hBprop (n : ℤ) (hB'_mem n hn)
    obtain ⟨k0, _, hk0, _, _, _, _⟩ := hBprop (n0 : ℤ) (hB'_mem n0 (Finset.min'_mem B' hB'_ne))
    have hdiff : ((n - n0 : ℕ) : ℤ) = d * ((kn : ℤ) - (k0 : ℤ)) := by rw [Nat.cast_sub (hge_n0 n hn), hkn, hk0]; ring
    exact ⟨((kn : ℤ) - (k0 : ℤ)).natAbs, by simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hdiff⟩
  have hspan_le_m : n1 - n0 ≤ k_step * (m - 1) := by
    obtain ⟨k1, hk1_r, hk1, _, _, _, _⟩ := hBprop (n1 : ℤ) (hB'_mem n1 (Finset.max'_mem B' hB'_ne))
    obtain ⟨k0, hk0_r, hk0, _, _, _, _⟩ := hBprop (n0 : ℤ) (hB'_mem n0 (Finset.min'_mem B' hB'_ne))
    have hk1_lt := Finset.mem_range.mp hk1_r; have hk0_lt := Finset.mem_range.mp hk0_r
    have hdiff : ((n1 - n0 : ℕ) : ℤ) = d * ((k1 : ℤ) - (k0 : ℤ)) := by rw [Nat.cast_sub hn0_lt_n1.le, hk1, hk0]; ring
    have habs : n1 - n0 = k_step * ((k1 : ℤ) - (k0 : ℤ)).natAbs := by
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hdiff
    rw [habs]; exact Nat.mul_le_mul_left k_step (by omega)
  let q_span := (n1 - n0) / k_step
  have hq_span_eq : q_span * k_step = n1 - n0 := Nat.div_mul_cancel (hdvd_step n1 (Finset.max'_mem B' hB'_ne))
  have hq_span_pos : 1 ≤ q_span := by
    by_contra h0
    have hq0 : q_span = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hq0, zero_mul] at hq_span_eq; omega
  let m' := q_span + 1
  have hm'_ge2 : 2 ≤ m' := by omega
  have hm'_le_m : m' ≤ m := by
    have hmul : k_step * q_span ≤ k_step * (m - 1) := by
      rw [mul_comm]; exact hq_span_eq.le.trans hspan_le_m
    have hqm : q_span ≤ m - 1 := Nat.le_of_mul_le_mul_left hmul hk_step_pos
    omega
  set h : ℝ := ((n1 - n0 : ℕ) : ℝ)
  have hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ) := by
    dsimp only [h, m']; simp only [Nat.add_sub_cancel]; exact_mod_cast hq_span_eq.symm
  have hk_le_h : (k_step : ℝ) ≤ h := by
    rw [hh_eq]
    have h1 : (1 : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m' - 1 by omega)
    have hks : (0 : ℝ) ≤ (k_step : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, hks]
  have hh_le_N : h ≤ N := by
    have h0 := (hB'_props n0 (Finset.min'_mem B' hB'_ne)).1
    have h1 := (hB'_props n1 (Finset.max'_mem B' hB'_ne)).2.1
    dsimp only [h]; rw [Nat.cast_sub hn0_lt_n1.le]; linarith
  -- Lower bound `‖∑ n ∈ B', diff_n n‖`
  let S_fn := positiveFrequencySeries (mangoldtWeight N)
  let J1_fn := arcModelLow N Q0 Q
  let diff_n : ℕ → ℂ := fun n =>
    (sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
      (∫ x : AddCircle (1 : ℝ),
        (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle)
  have hdiff_lb : ∀ n ∈ B', (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N ≤ (diff_n n).re := by
    intro n hn
    obtain ⟨hn_lo, hn_hi, hn_ev, hn_sg⟩ := hB'_props n hn
    have hn_ge2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
    have hn_Q06 : n ≤ Q0 ^ 6 := by
      exact_mod_cast (hn_hi.trans h2N_Q06 : (n : ℝ) ≤ (Q0 : ℝ) ^ 6)
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / N) :=
      Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hN0_pos]; linarith)
    have hbase : (1 / 8 : ℝ) * Real.exp (-2) * ϑ * N ≤
        sgn * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          Real.exp (-(n : ℝ) / N) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n) := by
      have h1 : (1 / 8 : ℝ) * ϑ * N ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
        have hS1 := singularSeriesS_ge_one n
        have hA : N ≤ (n : ℝ) * singularSeriesS n := by nlinarith only [hn_lo, hS1, hN0_pos]
        have hB : 0 ≤ (1 / 8 : ℝ) * ϑ := by positivity
        nlinarith only [hA, hB]
      have h2 := mul_le_mul hexp_ge (h1.trans hn_sg.le) (by positivity) (Real.exp_nonneg _)
      linarith [show Real.exp (-(n : ℝ) / N) * (sgn * ((∑ t ∈ Finset.range (n + 1),
          smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n)) =
        sgn * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          Real.exp (-(n : ℝ) / N) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n) by ring]
    have hpp := smoothBox_prime_sub_mangoldt_le hN3 hσ_pos hab hn_ge2
    have hyt := shifted_mangoldt_y_tail_le hN3 hσ_pos hab hη1_pos hση_ge1 n
    have hmt := hMain hN3000 hσ_pos hab hba hQ0_ge16 hQ0_le_Q h3Q2 hQ_ge hn_lo hn_hi hn_ev hn_Q06 hση_ge1
    have herr := per_element_err_le hC_main hN_ge hϑ0 hQ0_le_Q hQ_ge hQ_le hQ0_N14 hση_sqrtL hn_lo hn_hi
    have hI_S_ii := intervalIntegrable_shifted_S (σ := σ) (a := a₀) (b := b₀) (η := η1) hN3 n
    have hI_J1_ii := intervalIntegrable_shifted_J1 (σ := σ) (a := a₀) (b := b₀) (n := n) hN3000 (by omega) hQ0_le_Q h3Q2
    let I_S_full : ℂ := ∫ y : ℝ, smoothBoxHat σ a₀ b₀ y *
      (∫ x, S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)
    let I_S_cut : ℂ := ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
      (∫ x, S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)
    let I_J1_cut : ℂ := ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
      (∫ x, J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)
    let M_val : ℂ := Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v : ℝ) : ℂ) * (singularSeriesS n : ℂ)
    have hM_re : M_val.re = Real.exp (-(n : ℝ) / N) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n := by
      dsimp only [M_val]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdiff_re : (diff_n n).re = sgn * (I_S_cut.re - I_J1_cut.re) := by
      have hsp : diff_n n = (sgn : ℂ) * (I_S_cut - I_J1_cut) := by
        dsimp only [diff_n, I_S_cut, I_J1_cut]
        rw [← intervalIntegral.integral_sub hI_S_ii hI_J1_ii]
        congr 1; refine intervalIntegral.integral_congr fun y _ => by rw [← mul_sub, ← integral_shifted_sub_fourier hN3 y]
      rw [hsp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    have hgap0 : |Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re| ≤
        2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have hIS_eq : I_S_full = ∑ t ∈ Finset.range (n + 1),
          ((smoothBox σ a₀ b₀ (t : ℝ) : ℝ) : ℂ) * mangoldtWeight N t * mangoldtWeight N (n - t) :=
        (smoothBox_mangoldt_eq_integral_circle hN3 hσ_pos hab n).symm
      rw [hIS_eq]; exact hpp
    have hgap1 : |I_S_full.re - I_S_cut.re| ≤ 400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) :=
      (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (I_S_full - I_S_cut) : |I_S_full.re - I_S_cut.re| ≤ ‖I_S_full - I_S_cut‖).trans hyt
    have hgap2 : |I_J1_cut.re - M_val.re| ≤ C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
        N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) :=
      (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (I_J1_cut - M_val) : |I_J1_cut.re - M_val.re| ≤ ‖I_J1_cut - M_val‖).trans hmt
    have htot : |sgn * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - M_val.re) - (diff_n n).re| ≤
        (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by
      rw [hdiff_re, ← mul_sub, abs_mul, hsgn_abs, one_mul]
      have hd' : (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - M_val.re) - (I_S_cut.re - I_J1_cut.re) =
          (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re) +
          (I_S_full.re - I_S_cut.re) + (I_J1_cut.re - M_val.re) := by ring
      rw [hd']
      have := abs_add_le ((Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
        smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re) +
        (I_S_full.re - I_S_cut.re)) (I_J1_cut.re - M_val.re)
      have := abs_add_le (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
        smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re) (I_S_full.re - I_S_cut.re)
      linarith
    rw [← hM_re] at hbase
    linarith [le_abs_self (sgn * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
      smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n - t))) - M_val.re) - (diff_n n).re)]
  have hsum_lb : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤ ‖∑ n ∈ B', diff_n n‖ := by
    have h1 : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤ (∑ n ∈ B', diff_n n).re := by
      rw [Complex.re_sum]
      calc (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ)
          = ∑ _n ∈ B', ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ B', (diff_n n).re := Finset.sum_le_sum hdiff_lb
    exact h1.trans (Complex.re_le_norm _)
  -- Rewrite `∑ n ∈ B', diff_n n` as `∫ y in -η1..η1, F_int y` and bound uniformly by `R_bd^(1/(2j))`
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  let F_int : ℝ → ℂ := fun y =>
    (sgn : ℂ) * smoothBoxHat σ a₀ b₀ y *
      ∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * TB x ∂haarAddCircle
  have hterm_ii : ∀ n ∈ B', IntervalIntegrable (fun y : ℝ =>
      (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
        ∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle)) volume (-η1) η1 :=
    fun n _ => intervalIntegrable_shifted_diff_term hN3000 (by omega) hQ0_le_Q h3Q2
  have hF_eq_sum : ∀ y : ℝ, F_int y = ∑ n ∈ B', (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
      ∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
        fourier (-(n : ℤ)) x ∂haarAddCircle) := fun y => by
    have hS_cont : Continuous S_fn := series_continuous (mangoldtWeight_summable (by linarith))
    have hS2 : MemLp S_fn 2 haarAddCircle := by
      obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
      exact MemLp.of_bound hS_cont.aestronglyMeasurable MS (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
    have hJ1_2 : MemLp J1_fn 2 haarAddCircle := arcModelLow_memLp hN0_pos Q0 Q 2
    have hdiff_int : Integrable (fun x => S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
        J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) haarAddCircle :=
      ((hS2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)).integrable_mul hS2).sub
        ((hJ1_2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)).integrable_mul hJ1_2)
    have hint_n : ∀ n ∈ B', Integrable (fun x => (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
        J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * fourier (-(n : ℤ)) x) haarAddCircle := fun n _ => by
      refine hdiff_int.norm.mono' (hdiff_int.aestronglyMeasurable.mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one])
    dsimp only [F_int, TB]
    have hmul : (fun x => (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
        J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * ∑ n ∈ B', fourier (-(n : ℤ)) x) =
        fun x => ∑ n ∈ B', (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
          J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * fourier (-(n : ℤ)) x := by ext x; rw [Finset.mul_sum]
    rw [hmul, integral_finsetSum _ hint_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsum_eq_int : ∑ n ∈ B', diff_n n = ∫ y in -η1..η1, F_int y := by
    have hpull : ∑ n ∈ B', diff_n n = ∫ y in -η1..η1, ∑ n ∈ B', (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
        ∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle) := by
      rw [intervalIntegral.integral_finsetSum hterm_ii]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [diff_n]; rw [intervalIntegral.integral_const_mul]
    rw [hpull]; exact intervalIntegral.integral_congr fun y _ => (hF_eq_sum y).symm
  have hF_norm_ii : IntervalIntegrable (fun y => ‖F_int y‖) volume (-η1) η1 :=
    ((IntervalIntegrable.sum B' hterm_ii).congr fun y _ => by rw [Finset.sum_apply]; exact (hF_eq_sum y).symm).norm
  have hL_nn : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
  set R_bd : ℝ := (16 * K0) ^ j * N ^ (2 * j) * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B'
  have hE_nat_nn : 0 ≤ energyNat j B' := by
    unfold energyNat; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hR_bd_nn : 0 ≤ R_bd := mul_nonneg (by positivity) hE_nat_nn
  set A_fac : ℝ := R_bd ^ (1 / (2 * j : ℝ))
  have hA_nn : 0 ≤ A_fac := Real.rpow_nonneg hR_bd_nn _
  have hF_pt : ∀ y ∈ Set.Icc (-η1) η1, ‖F_int y‖ ≤ (2 * rhoWeight N σ y) * A_fac := fun y hy => by
    have hy_abs : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) := abs_le.mpr hy
    have h2j := shifted_circle_pointwise_2j (Q0 := Q0) (B' := B') (m := m) hN3 hj (by omega) hQ0_le_Q hQ0_ratio
      hk_step_pos hm'_ge2 hm'_le_m rfl hh_eq hk_le_h hh_le_N hC7 hCJ hy_abs hge_n0 hle_n1 hdvd_step
      (hJ_en N hN3) (fun β => hlem7 N k_step h β hN3 hk_step_pos hk_le_h hh_le_N)
    have hI_le : ‖∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
        J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * TB x ∂haarAddCircle‖ ≤ A_fac := by
      have h2j_pos : (0 : ℝ) < (2 * j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
      have h1 : ‖∫ x, (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
          J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * TB x ∂haarAddCircle‖ ^ (2 * j : ℝ) ≤ R_bd := by
        rwa [show (2 * j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * j : ℝ))
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2j_pos.ne', Real.rpow_one] at h2
    dsimp only [F_int]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul]
    have hbox_hat := norm_smoothBoxHat_le_two_rhoWeight (σ := σ) hN0_pos hab hba y
    exact mul_le_mul hbox_hat hI_le (norm_nonneg _) (le_trans (norm_nonneg _) hbox_hat)
  have hrho_int : ∫ y in -η1..η1, rhoWeight N σ y ≤ 32 * Real.log (2 / ϑ) := by
    have h1 := integral_rhoWeight_le hN3 hσ_pos hσ_le_N hη1_pos
    have hNdivσ : N / σ = 64 * R / ϑ := by dsimp only [σ]; field_simp [hN0_pos.ne', hϑ_pos.ne', hR_pos.ne']
    rw [hNdivσ] at h1; exact h1.trans (rhoWeight_log_bound hϑ_pos hϑ1)
  have hsum_ub : ‖∑ n ∈ B', diff_n n‖ ≤ 64 * Real.log (2 / ϑ) * A_fac := by
    rw [hsum_eq_int]
    calc ‖∫ y in -η1..η1, F_int y‖
        ≤ ∫ y in -η1..η1, ‖F_int y‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ y in -η1..η1, (2 * rhoWeight N σ y) * A_fac :=
          intervalIntegral.integral_mono_on (by linarith) hF_norm_ii
            (((rhoWeight_intervalIntegrable (σ := σ) (η := η1) hN0_pos).const_mul 2).mul_const A_fac) hF_pt
      _ = (2 * ∫ y in -η1..η1, rhoWeight N σ y) * A_fac := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ ≤ (2 * (32 * Real.log (2 / ϑ))) * A_fac := mul_le_mul_of_nonneg_right (by linarith) hA_nn
      _ = 64 * Real.log (2 / ϑ) * A_fac := by ring
  -- Raise to the `2 * j`-th power and divide out `((1/16) * exp(-2) * ϑ * N)^(2*j)`
  have hpow := pow_le_pow_left₀ (by positivity) (hsum_lb.trans hsum_ub) (2 * j)
  have hA_pow : A_fac ^ (2 * j) = R_bd := by
    dsimp only [A_fac]
    have h2j_pos : (0 : ℝ) < (2 * j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
    rw [← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul hR_bd_nn,
      show (1 / (2 * j : ℝ)) * ((2 * j : ℕ) : ℝ) = 1 by push_cast; field_simp [h2j_pos.ne'], Real.rpow_one]
  rw [mul_pow (64 * Real.log (2 / ϑ)) A_fac (2 * j), mul_pow 64 (Real.log (2 / ϑ)) (2 * j), hA_pow] at hpow
  dsimp only [R_bd] at hpow
  rw [hcard_eq, henergy_eq] at hpow
  have hden_pos : 0 < ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) := by positivity
  have hfinal : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) * (B.card : ℝ) ^ (2 * j) ≤
      ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) *
      ((C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
        Real.sqrt (m : ℝ) * energy j B) := by
    have hL_eq : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B.card : ℝ)) ^ (2 * j) =
        ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) * (B.card : ℝ) ^ (2 * j) := mul_pow _ _ _
    have hR_eq : (64 : ℝ) ^ (2 * j) * (Real.log (2 / ϑ)) ^ (2 * j) *
          ((16 * K0) ^ j * N ^ (2 * j) * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B) =
        ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) *
        ((C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
          Real.sqrt (m : ℝ) * energy j B) := by
      have hexp : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
      have hbase : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ 2 * (C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) =
          64 ^ 2 * (Real.log (2 / ϑ)) ^ 2 * ((16 * K0) * N ^ 2) := by
        dsimp only [C_mom]
        have hϑ2 : ϑ ^ 2 ≠ 0 := (pow_pos hϑ_pos 2).ne'
        have hexp2 : Real.exp (-2) ^ 2 * Real.exp 2 ^ 2 = 1 := by rw [← mul_pow, hexp, one_pow]
        calc ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ 2 *
              (((16 * Real.exp 2 * 64) ^ 2 * (16 * K0)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2)
            = (Real.exp (-2) ^ 2 * Real.exp 2 ^ 2) * (ϑ ^ 2 / ϑ ^ 2) *
                (64 ^ 2 * (Real.log (2 / ϑ)) ^ 2 * ((16 * K0) * N ^ 2)) := by ring
          _ = 1 * 1 * (64 ^ 2 * (Real.log (2 / ϑ)) ^ 2 * ((16 * K0) * N ^ 2)) := by
              rw [hexp2, div_self hϑ2]
          _ = 64 ^ 2 * (Real.log (2 / ϑ)) ^ 2 * ((16 * K0) * N ^ 2) := by ring
      have hpow_fac : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) *
            (C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j =
          64 ^ (2 * j) * (Real.log (2 / ϑ)) ^ (2 * j) * ((16 * K0) ^ j * N ^ (2 * j)) := by
        rw [pow_mul _ 2 j, ← mul_pow, hbase, mul_pow, mul_pow, mul_pow, ← pow_mul 64 2 j,
          ← pow_mul (Real.log (2 / ϑ)) 2 j, ← pow_mul N 2 j]
      calc _ = (64 ^ (2 * j) * (Real.log (2 / ϑ)) ^ (2 * j) * ((16 * K0) ^ j * N ^ (2 * j))) *
            ((Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B) := by ring
        _ = (((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) ^ (2 * j) * (C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j) *
            ((Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B) := by rw [← hpow_fac]
        _ = _ := by ring
    linarith [hpow, hL_eq, hR_eq]
  exact le_of_mul_le_mul_left hfinal hden_pos

/-- `energy 1 B = B.card`. -/
lemma energy_one_eq_card (B : Finset ℤ) : energy 1 B = (B.card : ℝ) := by
  unfold energy
  let T := Fintype.piFinset (fun _ : Fin 1 => B)
  have hsum : ∀ f ∈ T, (∑ g ∈ T, if (∑ i : Fin 1, f i) = (∑ i : Fin 1, g i) then (1 : ℝ) else 0) = 1 := by
    intro f hf
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hgf
      have hne : f 0 ≠ g 0 := fun h0 => hgf (funext fun i => by fin_cases i; exact h0.symm)
      simp [hne]
    · intro hnot; exact absurd hf hnot
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : T.card = B.card := by
    dsimp only [T]; rw [Fintype.card_piFinset]; simp
  exact_mod_cast hcard

/-- Direct `j = 1` line-intersection bound for a fixed smoothed box (no extra community imports!). -/
theorem shifted_box_line_bound
    {N0 C_mom N ϑ sgn a₀ b₀ : ℝ} {B : Finset ℤ}
    (hN0 : 3000 ≤ N0) (_hCmom : 1 ≤ C_mom)
    (hN_ge : N0 ≤ N) (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ) (hϑ1 : ϑ ≤ 1) (_hsgn_abs : |sgn| = 1)
    (_hab : a₀ ≤ b₀) (_hba : b₀ - a₀ ≤ 3 * N)
    (hB : ∀ n ∈ B, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
        sgn * ((∑ t ∈ Finset.range (n.toNat + 1),
          smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ (t : ℝ) *
            (primeWeight t * primeWeight (n.toNat - t))) -
          (∫ v in (0 : ℝ)..(n.toNat : ℝ),
            smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
            singularSeriesS n.toNat))
    (hmom_at : ∀ (x h : ℤ) (t : ℕ) (B₁ : Finset ℤ), h ≠ 0 →
      (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 < (t : ℝ) →
      2 ≤ B₁.card →
      (∀ n ∈ B₁, ∃ k ∈ Finset.range t, n = x + h * (k : ℤ) ∧
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
        (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
          sgn * ((∑ t' ∈ Finset.range (n.toNat + 1),
            smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ (t' : ℝ) *
              (primeWeight t' * primeWeight (n.toNat - t'))) -
            (∫ v in (0 : ℝ)..(n.toNat : ℝ),
              smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
              singularSeriesS n.toNat)) →
      (B₁.card : ℝ) ^ (2 * 1) ≤
        (C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ 1 * (Real.log (3 * N)) ^ (2 * 1 + 1) *
          Real.sqrt (t : ℝ) * energy 1 B₁) :
    ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 2 ≤ t →
      ((B ∩ ((Finset.range t).image (fun k : ℕ => x + (k : ℤ) * h))).card : ℝ) ≤
        max (10 ^ 8 : ℝ) C_mom * Real.sqrt (t : ℝ) *
          (Real.log (3 * N) * (4 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2)) ^ 3 := by
  intro x h t hh ht
  have hN0_pos : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0_pos _) hϑ0
  have hL1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  let F_scale : ℝ := 4 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2
  have hF1 : 1 ≤ F_scale := by
    dsimp [F_scale]; rw [one_le_div (pow_pos hϑ_pos 2)]; nlinarith [hLϑ, hϑ1, hϑ_pos]
  have hF_le3 : (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤ F_scale ^ 3 := by
    have h1 : (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤ F_scale := by
      dsimp [F_scale]; rw [div_le_div_iff_of_pos_right (pow_pos hϑ_pos 2)]; nlinarith
    exact h1.trans (by simpa [pow_one] using pow_le_pow_right₀ hF1 (by decide : 1 ≤ 3))
  let B₁ := B ∩ ((Finset.range t).image (fun k : ℕ => x + (k : ℤ) * h))
  change (B₁.card : ℝ) ≤ max (10 ^ 8 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N) * F_scale) ^ 3
  have hRHS_ge_base : max (10 ^ 8 : ℝ) C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 ≤
      max (10 ^ 8 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N) * F_scale) ^ 3 := by
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left hF_le3 (by positivity : (0 : ℝ) ≤ max (10 ^ 8 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3)
    linarith
  by_cases ht_small : (t : ℝ) ≤ (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6
  · have hcard_le : (B₁.card : ℝ) ≤ (t : ℝ) := by
      have h1 : B₁.card ≤ ((Finset.range t).image (fun k : ℕ => x + (k : ℤ) * h)).card :=
        Finset.card_le_card Finset.inter_subset_right
      exact_mod_cast h1.trans (Finset.card_image_le.trans (by simp))
    have hsqrt_le : Real.sqrt (t : ℝ) ≤ 10 ^ 8 * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * (Real.log (3 * N)) ^ 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (t : ℝ) ≤ (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := ht_small
        _ = (10 ^ 8 * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * (Real.log (3 * N)) ^ 3) ^ 2 := by ring
    have hstep : (B₁.card : ℝ) ≤ max (10 ^ 8 : ℝ) C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) *
        Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
      calc (B₁.card : ℝ) ≤ (t : ℝ) := hcard_le
        _ = Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg t)).symm
        _ ≤ (10 ^ 8 * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * (Real.log (3 * N)) ^ 3) * Real.sqrt (t : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
        _ = 10 ^ 8 * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
        _ ≤ max (10 ^ 8 : ℝ) C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
            gcongr; exact le_max_left _ _
    exact hstep.trans hRHS_ge_base
  push Not at ht_small
  by_cases hB1_small : B₁.card < 2
  · have h1 : (B₁.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hB1_small
    have ht1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ t by omega))
    have hLF1 : 1 ≤ (Real.log (3 * N) * F_scale) ^ 3 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL1 hF1)
    have hC1 : (1 : ℝ) ≤ max (10 ^ 8 : ℝ) C_mom := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [mul_le_mul hC1 ht1 zero_le_one (by positivity), hLF1]
  push Not at hB1_small
  have hB1_prop : ∀ n ∈ B₁, ∃ k ∈ Finset.range t, n = x + h * (k : ℤ) ∧
      N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
        sgn * ((∑ t' ∈ Finset.range (n.toNat + 1),
          smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ (t' : ℝ) *
            (primeWeight t' * primeWeight (n.toNat - t'))) -
          (∫ v in (0 : ℝ)..(n.toNat : ℝ),
            smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
            singularSeriesS n.toNat) := by
    intro n hn
    obtain ⟨hnB, hnL⟩ := Finset.mem_inter.mp hn
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hnL
    exact ⟨k, hk, by linarith [hkx, mul_comm (k : ℤ) h], hB n hnB⟩
  have hm1 := hmom_at x h t B₁ hh ht_small hB1_small hB1_prop
  rw [energy_one_eq_card, pow_one] at hm1
  have hB1_pos : (0 : ℝ) < (B₁.card : ℝ) := by exact_mod_cast (show 0 < B₁.card by omega)
  have hle1 : (B₁.card : ℝ) ≤ C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
    have hsq : (B₁.card : ℝ) * (B₁.card : ℝ) ≤
        (B₁.card : ℝ) * (C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3) := by
      have h21 : 2 * 1 = 2 := rfl
      have h3 : 2 * 1 + 1 = 3 := rfl
      rw [h21, h3, sq] at hm1
      have heq : C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 * (Real.log (3 * N)) ^ 3 * Real.sqrt (t : ℝ) * (B₁.card : ℝ) =
          (B₁.card : ℝ) * (C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3) := by ring
      linarith
    exact le_of_mul_le_mul_left hsq hB1_pos
  have hle2 : C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 ≤
      max (10 ^ 8 : ℝ) C_mom * ((Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
    gcongr; exact le_max_right _ _
  exact (hle1.trans hle2).trans hRHS_ge_base


/-- Public stable alias for the existing first-energy identity. -/
lemma footprint_energy_one_eq_card (B : Finset ℤ) : energy 1 B = (B.card : ℝ) :=
  energy_one_eq_card B


end

end KcFirstPrimePlace
