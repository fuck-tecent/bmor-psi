import Conjectures.Goldbach.B22SeparatedInteriorOffsetsRecovery.Part6

section

open Finset Filter
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private theorem prime_divisors_card {r : ℕ} (hr : r.Prime) : r.divisors.card = 2 := by
  simpa only [pow_one, card_map, card_range] using congrArg Finset.card (Nat.divisors_prime_pow hr 1)

private theorem good_marks_harmonic {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ b22GoodPrimeMarks n, (r : ℝ)⁻¹) ≤ logBudget n :=
  (sum_le_sum_of_subset_of_nonneg (b22GoodPrimeMarks_subset n) (fun r _ _ => by positivity)).trans
    (harmonic_bound_logBudget n hn)

private theorem b22_sumCrossDivisorWeights_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ D ∈ Icc 1 n, b22CrossDivisorWeights n D) ≤ 10 * logBudget n ^ 3 := by
  let I := b22GoodPrimeMarks n
  let J := Icc 1 n
  let L := logBudget n
  let F (r : ℕ) := (r : ℝ)⁻¹
  let A (D r : ℕ) := (D.lcm r : ℝ)⁻¹
  let G (D r s : ℕ) := if s = r then A D r else A D (r * s)
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hL0 := zero_le_one.trans hL1
  have hInv : (∑ r ∈ I, F r) ≤ L := good_marks_harmonic hn
  have hLcm (d : ℕ) (hd : 0 < d) :
      (∑ D ∈ J, A D d) ≤ (d.divisors.card : ℝ) * F d * L :=
    (sum_inverse_lcm_le_harmonic n hd).trans (mul_le_mul_of_nonneg_left (harmonic_bound_logBudget n hn)
      (by positivity))
  have hPrime (r : ℕ) (hr : r ∈ I) : r.Prime := (mem_filter.mp hr).2.1
  have hOne (r : ℕ) (hr : r ∈ I) : (∑ D ∈ J, A D r) ≤ (2 * L) * F r := by
    calc
      _ ≤ (r.divisors.card : ℝ) * F r * L := hLcm r (hPrime r hr).pos
      _ = _ := by rw [prime_divisors_card (hPrime r hr)]; push_cast; ring
  have hSumOne : (∑ D ∈ J, ∑ r ∈ I, A D r) ≤ (2 * L) * L := by
    rw [sum_comm]
    calc
      _ ≤ ∑ r ∈ I, (2 * L) * F r := sum_le_sum hOne
      _ = (2 * L) * ∑ r ∈ I, F r := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)
  have hTwo (r s : ℕ) (hr : r ∈ I) (hs : s ∈ I) :
      (∑ D ∈ J, G D r s) ≤ (if s = r then (2 * L) * F r else 0) + (4 * L * F r) * F s := by
    by_cases hEq : s = r
    · subst s
      simp only [G, ite_eq_left rfl]
      exact (hOne r hr).trans (le_add_of_nonneg_right (by positivity))
    · simp only [G, ite_eq_right hEq, zero_add]
      have hR := hPrime r hr
      have hS := hPrime s hs
      have hCo := (Nat.coprime_primes hR hS).2 (Ne.symm hEq)
      calc
        _ ≤ ((r * s).divisors.card : ℝ) * F (r * s) * L :=
          hLcm (r * s) (Nat.mul_pos hR.pos hS.pos)
        _ = _ := by
          rw [hCo.card_divisors_mul, prime_divisors_card hR, prime_divisors_card hS]
          dsimp only [F]
          push_cast
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hR.ne_zero
          have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hS.ne_zero
          field_simp [hr0, hs0]
  have hRow (r : ℕ) (hr : r ∈ I) :
      (∑ s ∈ I, ∑ D ∈ J, G D r s) ≤ (2 * L + 4 * L ^ 2) * F r := by
    calc
      _ ≤ ∑ s ∈ I, ((if s = r then (2 * L) * F r else 0) + (4 * L * F r) * F s) :=
        sum_le_sum fun s hs => hTwo r s hr hs
      _ = (2 * L) * F r + (4 * L * F r) * ∑ s ∈ I, F s := by
        rw [sum_add_distrib, mul_sum]
        simp [hr]
      _ ≤ (2 * L) * F r + (4 * L * F r) * L :=
        (add_le_add) le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))
      _ = _ := by ring
  have hSumTwo : (∑ D ∈ J, ∑ r ∈ I, ∑ s ∈ I, G D r s) ≤ (2 * L + 4 * L ^ 2) * L := by
    rw [sum_comm (s := J) (t := I)]
    calc
      _ = ∑ r ∈ I, ∑ s ∈ I, ∑ D ∈ J, G D r s := sum_congr rfl fun r _ => sum_comm
      _ ≤ ∑ r ∈ I, (2 * L + 4 * L ^ 2) * F r := sum_le_sum hRow
      _ = (2 * L + 4 * L ^ 2) * ∑ r ∈ I, F r := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)
  unfold b22CrossDivisorWeights
  change (∑ D ∈ J, ((2 * (∑ r ∈ I, A D r)) + (∑ r ∈ I, ∑ s ∈ I, G D r s))) ≤ 10 * L ^ 3
  rw [sum_add_distrib, ← mul_sum]
  calc
    _ ≤ 2 * ((2 * L) * L) + (2 * L + 4 * L ^ 2) * L :=
      (add_le_add) (mul_le_mul_of_nonneg_left hSumOne (by norm_num)) hSumTwo
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL1)]

private theorem b22CrossLargeDivisorError_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ d ≤ n, (d.divisors.card : ℝ) ≤ T)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22CrossLargeDivisorError n‖ ≤
      (10 * (41 * 16388)) * T ^ 9 * logBudget n ^ 8 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  let Z := b22CommonDivisorCutoff n
  let I := Icc 1 n
  let B := b22CommonPhysicalBudget n T
  have hT0 := zero_le_one.trans hT
  have hB := b22CommonPhysicalBudget_nonneg n T
  calc
    _ ≤ ∑ D ∈ I, ‖b22CommonDivisorCoefficient Z D * b22CrossErrorOnDivisor n D‖ := norm_sum_le _ _
    _ ≤ ∑ D ∈ I, (T * B) * b22CrossDivisorWeights n D := by
      refine sum_le_sum fun D hD => ?_
      rw [norm_mul, mul_assoc]
      have hC := (norm_b22CommonDivisorCoefficient_le Z D).trans (hDiv D (mem_Icc.mp hD).2)
      exact mul_le_mul hC (b22CrossErrorOnDivisor_norm_le hn (mem_Icc.mp hD).1 hT hDiv hDisjoint)
        (norm_nonneg _) hT0
    _ = (T * B) * ∑ D ∈ I, b22CrossDivisorWeights n D := (mul_sum _ _ _).symm
    _ ≤ (T * B) * (10 * logBudget n ^ 3) :=
      mul_le_mul_of_nonneg_left (b22_sumCrossDivisorWeights_le hn) (mul_nonneg hT0 hB)
    _ = _ := by dsimp only [B, b22CommonPhysicalBudget]; ring

theorem b22CrossLargeDivisorError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22CrossLargeDivisorError n‖ ≤ C * (n : ℝ) ^ (15 / 16 + ε) :=
  b22_pointwise_power_of_divisor_log_bound (j := 9) (k := 8) (by norm_num) (by decide)
    (eventually_b22WideArc_cover_disjoint.mono fun _ hW hn _ hT hDiv =>
      b22CrossLargeDivisorError_finite_bound hn hT hDiv hW) hε

theorem b22CrossLargeDivisorError_saving : Saving b22CrossLargeDivisorError :=
  b22_saving_of_pointwise_power (by norm_num : (15 / 16 : ℝ) < 1)
    (fun _ => b22CrossLargeDivisorError_power_bound)

theorem b22NoCrossLargeDivisorError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22NoCrossLargeDivisorError n‖ ≤ C * (n : ℝ) ^ (47 / 48 + ε) := by
  obtain ⟨C, hC, hGood⟩ := b22GoodPhysicalLargeDivisorError_power_bound hε
  obtain ⟨B, hB, hCross⟩ := b22CrossLargeDivisorError_power_bound hε
  refine ⟨C + B, add_pos hC hB, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGood, hCross] with n hn hG hX
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPow : (n : ℝ) ^ (15 / 16 + ε) ≤ (n : ℝ) ^ (47 / 48 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  rw [b22NoCrossLargeDivisorError_eq hn, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hG (hX.trans (mul_le_mul_of_nonneg_left hPow hB.le)))

theorem b22NoCrossLargeDivisorError_saving : Saving b22NoCrossLargeDivisorError :=
  b22_saving_of_pointwise_power (by norm_num : (47 / 48 : ℝ) < 1)
    (fun _ => b22NoCrossLargeDivisorError_power_bound)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Control on the same sparse even targets, with exact original weights,
uncrossed prime marks, and a small gcd of the two physical addends. -/
def B22SmallCommonDivisorExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22NoCrossSmallDivisorValue n‖ ≤ e * (n : ℝ)

theorem b22Separated_iff_smallCommonDivisor_exceptional :
    B22Separated ↔ B22SmallCommonDivisorExceptional := by
  rw [b22Separated_iff_primeSupport_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossLargeDivisorError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22BilateralNoCross_commonDivisor_partition n)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossLargeDivisorError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22BilateralNoCross_commonDivisor_partition n]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_smallCommonDivisor_exceptional (hBalanced : B22Balanced)
    (hRest : B22SmallCommonDivisorExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_smallCommonDivisor_exceptional.mpr hRest)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory Set
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

def b22RamanujanPhase (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * (a : ℝ) / q)

private theorem integral_mode_translate (h : ℤ) (a b c : ℝ) :
    (∫ t in (a + c)..(b + c), mode h t) =
      phase ((h : ℝ) * c) * (∫ t in a..b, mode h t) := by
  rw [← intervalIntegral.integral_comp_add_right]
  simp_rw [show ∀ x : ℝ, mode h (x + c) = phase ((h : ℝ) * c) * mode h x from fun x => by
    unfold mode
    rw [phase_add]
    congr 1
    ring]
  exact intervalIntegral.integral_const_mul _ _

private theorem kernel_inter_unitInterval (S : Set ℝ) (h : ℤ) :
    kernel S h = kernel (S ∩ Icc 0 1) h := by
  unfold kernel
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using hx
  simp [indicator_apply, hx']

private theorem kernel_eq_integral_of_closedInterval {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h : ℤ) :
    kernel (Icc a b) h = ∫ t in a..b, mode h t := by
  unfold kernel
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hAlmost : Icc a b =ᵐ[volume] Ioc a b :=
    (Ioc_ae_eq_Icc' (measure_singleton a)).symm
  have hSub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  have hRef : Ioc (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1 := by rfl
  exact (setIntegral_congr_set (ae_eq_set_inter hAlmost hRef)).trans
    (by rw [inter_eq_left.mpr hSub])

private theorem rationalArcWindow_eq_Icc {q a : ℕ} {w : ℝ} (hq : 0 < q) :
    rationalArcWindow q a w =
      Icc ((a : ℝ) / q - w / q) ((a : ℝ) / q + w / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  ext x
  change (q : ℝ) * |x - (a : ℝ) / q| ≤ w ↔ _
  rw [← le_div_iff₀' hqr, abs_le, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem kernel_arcWindow_interior {q a : ℕ} {w : ℝ} (hw : 0 ≤ w) (hwOne : w < 1)
    (hq : 1 < q) (ha : a ≤ q) (hc : a.Coprime q) (h : ℤ) :
    kernel (rationalArcWindow q a w) h =
      phase ((h : ℝ) * (a : ℝ) / q) * ∫ t in (-(w / q))..(w / q), mode h t := by
  have hq0 := zero_lt_one.trans hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have ha0 : 1 ≤ a := by
    by_contra! ha0
    have : a = 0 := by omega
    subst a
    simp at hc
    omega
  have haq : a + 1 ≤ q := by
    by_contra! hh
    have : a = q := by omega
    subst a
    simp at hc
    omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haqR : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
  have hwl : 0 ≤ w / (q : ℝ) := div_nonneg hw hqr.le
  have hLow : 0 ≤ (a : ℝ) / q - w / q := by
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (hwOne.le.trans haR)) hqr.le
  have hHigh : (a : ℝ) / q + w / q ≤ 1 := by
    rw [← add_div, div_le_one hqr]
    linarith only [haqR, hwOne]
  rw [rationalArcWindow_eq_Icc hq0, kernel_eq_integral_of_closedInterval hLow (by linarith) hHigh]
  have hs := integral_mode_translate h (-(w / (q : ℝ))) (w / (q : ℝ)) ((a : ℝ) / q)
  rw [show -(w / (q : ℝ)) + (a : ℝ) / q = (a : ℝ) / q - w / q by ring,
    (add_comm) (w / (q : ℝ)) ((a : ℝ) / q), ← mul_div_assoc] at hs
  exact hs

private theorem kernel_arcWindow_endpoints {w : ℝ} (hw : 0 ≤ w) (hwOne : w ≤ 1) (h : ℤ) :
    kernel (rationalArcWindow 1 0 w) h + kernel (rationalArcWindow 1 1 w) h =
      ∫ t in (-w)..w, mode h t := by
  have h0 : kernel (rationalArcWindow 1 0 w) h = ∫ t in (0 : ℝ)..w, mode h t := by
    rw [rationalArcWindow_eq_Icc (by decide), kernel_inter_unitInterval]
    simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_sub, zero_add]
    have hSet : Icc (-w) w ∩ Icc 0 1 = Icc 0 w := by
      ext x
      simp only [mem_inter_iff, Set.mem_Icc]
      constructor
      · exact fun hx => ⟨hx.2.1, hx.1.2⟩
      · exact fun hx => ⟨⟨(neg_nonpos.mpr hw).trans hx.1, hx.2⟩, hx.1, hx.2.trans hwOne⟩
    rw [hSet]
    exact kernel_eq_integral_of_closedInterval le_rfl hw hwOne h
  have h1 : kernel (rationalArcWindow 1 1 w) h = ∫ t in (-w)..(0 : ℝ), mode h t := by
    rw [rationalArcWindow_eq_Icc (by decide), kernel_inter_unitInterval]
    simp only [Nat.cast_one, div_one]
    have hSet : Icc (1 - w) (1 + w) ∩ Icc 0 1 = Icc (1 - w) 1 := by
      ext x
      simp only [mem_inter_iff, Set.mem_Icc]
      constructor
      · exact fun hx => ⟨hx.1.1, hx.2.2⟩
      · exact fun hx => ⟨⟨hx.1, hx.2.trans (le_add_of_nonneg_right hw)⟩, (sub_nonneg.mpr hwOne).trans hx.1, hx.2⟩
    rw [hSet, kernel_eq_integral_of_closedInterval (sub_nonneg.mpr hwOne) (sub_le_self _ hw) le_rfl]
    have hs := integral_mode_translate h (-w) 0 1
    simpa only [show -w + 1 = 1 - w by ring, zero_add, mul_one, phase_intCast, one_mul] using hs
  rw [h0, h1, add_comm]
  have hCont : Continuous (mode h) := by unfold mode phase; fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable _ _) (hCont.intervalIntegrable _ _)

private theorem kernel_arcWindow_sum_numerators {q : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hwOne : w < 1) (hq : 0 < q) (h : ℤ) :
    (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), kernel (rationalArcWindow q a w) h) =
      b22RamanujanPhase q h * ∫ t in (-(w / q))..(w / q), mode h t := by
  by_cases hq1 : q = 1
  · subst q
    simpa [sum_filter, sum_range_succ, b22RamanujanPhase, phase] using kernel_arcWindow_endpoints hw hwOne.le h
  · have hq2 : 1 < q := by omega
    have hFilter : (range (q + 1)).filter (fun a => a.Coprime q) =
        (range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨ha, hc⟩
        refine ⟨lt_of_le_of_ne (Nat.le_of_lt_succ ha) ?_, hc⟩
        intro hh
        subst a
        simp at hc
        omega
      · exact fun ha => ⟨ha.1.trans (Nat.lt_succ_self q), ha.2⟩
    rw [hFilter, b22RamanujanPhase, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    exact kernel_arcWindow_interior hw hwOne hq2 (mem_range.mp (mem_filter.mp ha).1).le (mem_filter.mp ha).2 h

private theorem kernel_cover_eq_sum_centers {Q : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hwQ : 2 * w * Q < 1) (h : ℤ) :
    kernel (rationalArcCover Q w) h =
      ∑ c ∈ reducedArcCenters Q, kernel (rationalArcWindow c.1 c.2 w) h := by
  let S := reducedArcCenters Q
  have hFun (x : ℝ) : (rationalArcCover Q w).indicator (mode h) x =
      ∑ c ∈ S, (rationalArcWindow c.1 c.2 w).indicator (mode h) x := by
    by_cases hx : x ∈ rationalArcCover Q w
    · obtain ⟨q, a, hC, hW⟩ := hx
      have hmem : (q, a) ∈ S := mem_reducedArcCenters.mpr hC
      rw [sum_eq_single_of_mem (q, a) hmem]
      · rw [indicator_of_mem (show x ∈ rationalArcCover Q w from ⟨q,a,hC,hW⟩), indicator_of_mem hW]
      · intro c hc hneq
        obtain ⟨r, b⟩ := c
        have hn := mem_reducedArcCenters.mp hc
        apply indicator_of_notMem
        intro hne
        exact (Set.disjoint_left.mp
          (rationalArcWindow_disjoint hw hwQ hn.1 hC.1 hn.2.1 hC.2.1 hn.2.2.2 hC.2.2.2 hneq)) hne hW
    · rw [indicator_of_notMem hx]
      symm
      refine sum_eq_zero fun c hc => indicator_of_notMem (fun hh => hx ?_) _
      exact ⟨c.1, c.2, mem_reducedArcCenters.mp hc, hh⟩
  unfold kernel
  simp_rw [hFun]
  exact intervalIntegral.integral_finsetSum fun c _ =>
    kernel_integrable _ (measurableSet_rationalArcWindow c.1 c.2 w) h

/-- Fourier decomposition of the actual wide arc cover. The two half
windows at the ends of the period contribute one full window. -/
theorem b22Kernel_rationalArcCover_eq_ramanujan {Q : ℕ} {w : ℝ} (hQ : 0 < Q)
    (hw : 0 ≤ w) (hwQ : 2 * w * Q < 1) (h : ℤ) :
    kernel (rationalArcCover Q w) h =
      ∑ q ∈ Icc 1 Q, b22RamanujanPhase q h * ∫ t in (-(w / q))..(w / q), mode h t := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hwOne : w < 1 := by nlinarith only [hwQ, mul_le_mul_of_nonneg_left hQ' hw, hw]
  rw [kernel_cover_eq_sum_centers hw hwQ, reducedArcCenters, sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [← kernel_arcWindow_sum_numerators hw hwOne (mem_Icc.mp hq).1 h, sum_filter]
  refine sum_subset (range_mono (Nat.succ_le_succ (mem_Icc.mp hq).2)) ?_ |>.symm.trans ?_
  · intro a _ ha
    rw [ite_eq_right]
    exact fun hC => ha (mem_range.mpr (Nat.lt_succ_of_le hC.1))
  · exact sum_congr rfl fun a ha => by
      simp only [and_iff_right (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private def modeFrequency (h : ℤ) : ℂ := ((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I

private theorem norm_modeFrequency (h : ℤ) :
    ‖modeFrequency h‖ = 2 * Real.pi * (h.natAbs : ℝ) := by
  unfold modeFrequency
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.pi by positivity), ← Int.cast_abs, ← Nat.cast_natAbs]

private theorem integral_mode_endpoints (h : ℤ) (hh : h ≠ 0) (a b : ℝ) :
    (∫ t in a..b, mode h t) = (mode h b - mode h a) / modeFrequency h := by
  have hz : modeFrequency h ≠ 0 := by
    intro h0
    have hh0 : h.natAbs ≠ 0 := by simpa using hh
    have habs : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh0
    have hp : 0 < ‖modeFrequency h‖ := by rw [norm_modeFrequency]; positivity
    simp [h0] at hp
  have hMode (t : ℝ) : mode h t = Complex.exp (modeFrequency h * (t : ℂ)) := by
    unfold mode modeFrequency phase
    congr 1
    push_cast
    ring
  simpa only [hMode] using integral_exp_mul_complex (a := a) (b := b) hz

private theorem norm_mode_integral_le_inv_natAbs (h : ℤ) (hh : h ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, mode h t‖ ≤ (h.natAbs : ℝ)⁻¹ := by
  have hh0 : h.natAbs ≠ 0 := by simpa using hh
  have habs : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh0
  have hPi : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hNum : ‖mode h b - mode h a‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by norm_num [mode, norm_circle_phase])
  rw [integral_mode_endpoints h hh, norm_div, norm_modeFrequency, inv_eq_one_div]
  calc
    _ ≤ 2 / (2 * Real.pi * (h.natAbs : ℝ)) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ 2 / (2 * (h.natAbs : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hPi habs.le]
    _ = _ := by field_simp [habs.ne']

private theorem kernel_compl_eq_neg_of_ne_zero {S : Set ℝ} (hS : MeasurableSet S) {h : ℤ} (hh : h ≠ 0) :
    kernel Sᶜ h = -kernel S h := by
  have hFull : (∫ t in (0 : ℝ)..1, mode h t) = 0 := by
    have hOne : mode h 1 = 1 := by simpa only [mode, mul_one] using phase_intCast h
    have hZero : mode h 0 = 1 := by simp [mode, phase]
    rw [integral_mode_endpoints h hh, hOne, hZero, sub_self, zero_div]
  have hSum : kernel Sᶜ h + kernel S h = ∫ t in (0 : ℝ)..1, mode h t := by
    unfold kernel
    rw [← intervalIntegral.integral_add (kernel_integrable _ hS.compl h) (kernel_integrable _ hS h)]
    exact intervalIntegral.integral_congr fun t _ => by
      by_cases ht : t ∈ S <;> simp [ht]
  exact eq_neg_iff_add_eq_zero.mpr (hSum.trans hFull)

private theorem norm_kernel_le_one {S : Set ℝ} (hS : MeasurableSet S) (h : ℤ) :
    ‖kernel S h‖ ≤ 1 := by
  have hi := (kernel_integrable S hS h).norm
  have hj : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖S.indicator (mode h) t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one hi hj
      intro t _
      by_cases ht : t ∈ S <;> simp [ht, mode, norm_circle_phase]
    _ = _ := by simp

private theorem b22RamanujanPhase_norm_neg (q : ℕ) (h : ℤ) :
    ‖b22RamanujanPhase q (-h)‖ = ‖b22RamanujanPhase q h‖ := by
  have hConj (x : ℝ) : starRingEnd ℂ (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have hS : starRingEnd ℂ (b22RamanujanPhase q h) = b22RamanujanPhase q (-h) := by
    unfold b22RamanujanPhase
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hConj, Int.cast_neg]
    congr 1
    ring
  rw [← hS]
  exact norm_star _

/-- The exact-gcd lift over a complete period bounds each Ramanujan phase sum
by its divisor envelope. This uses the same phase convention as the arc kernel. -/
theorem b22RamanujanPhase_norm_le_divisorSum {q : ℕ} (hq : 0 < q) (h : ℤ) :
    ‖b22RamanujanPhase q h‖ ≤ ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 := by
  have hNeg (m : ℕ) : ‖b22RamanujanPhase q (-(m : ℤ))‖ ≤
      ∑ d ∈ q.divisors, if d ∣ m then (d : ℝ) else 0 := by
    have hC (j : ℕ) : q.gcd (0 + j * 1) = 1 ↔ j.Coprime q := by simp [Nat.Coprime, Nat.gcd_comm]
    have hBound := norm_gcd_row_phase_sum_le (D := q) (g := 1) (n := m) (b := 0) (v := 1)
      hq Nat.one_pos (one_dvd q) (by simp)
    simp only [hC, Nat.div_one, one_mul] at hBound
    unfold b22RamanujanPhase
    rw [sum_filter]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact hBound.trans_eq (Nat.sum_div_divisors q (fun d => if d ∣ m then (d : ℝ) else 0))
  cases h with
  | ofNat m =>
      change ‖b22RamanujanPhase q (m : ℤ)‖ ≤ ∑ d ∈ q.divisors, if d ∣ m then (d : ℝ) else 0
      rw [← b22RamanujanPhase_norm_neg]
      exact hNeg m
  | negSucc m =>
      change ‖b22RamanujanPhase q (Int.negSucc m)‖ ≤ ∑ d ∈ q.divisors, if d ∣ m + 1 then (d : ℝ) else 0
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega]
      exact hNeg (m + 1)

def b22DivisorKernelMajorant (Q k : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / k else 0

theorem b22DivisorKernelMajorant_nonneg (Q k : ℕ) : 0 ≤ b22DivisorKernelMajorant Q k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

private theorem b22Kernel_deep_norm_le_majorant {Q : ℕ} {w : ℝ} (hQ : 0 < Q) (hw : 0 ≤ w)
    (hwQ : 2 * w * Q < 1) {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (rationalArcCover Q w)ᶜ h‖ ≤ b22DivisorKernelMajorant Q h.natAbs := by
  rw [kernel_compl_eq_neg_of_ne_zero (measurableSet_rationalArcCover Q w) hh, norm_neg,
    b22Kernel_rationalArcCover_eq_ramanujan hQ hw hwQ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  rw [norm_mul]
  calc
    _ ≤ (∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0) * (h.natAbs : ℝ)⁻¹ :=
      mul_le_mul (b22RamanujanPhase_norm_le_divisorSum (mem_Icc.mp hq).1 h)
        (norm_mode_integral_le_inv_natAbs h hh _ _) (norm_nonneg _)
        (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun d _ => by split_ifs <;> simp [div_eq_mul_inv]

private theorem divisor_card_sum_le_harmonic (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)) ≤
      (Q : ℝ) * ∑ d ∈ Icc 1 Q, (d : ℝ)⁻¹ := by
  have hD (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (q.divisors.card : ℝ) = ∑ e ∈ Icc 1 Q, if e ∣ q then (1 : ℝ) else 0 := by
    have hpos := (mem_Icc.mp hq).1
    have hFilter : (Icc 1 Q).filter (fun e => e ∣ q) = q.divisors := by
      ext e
      constructor
      · exact fun he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, Nat.ne_of_gt hpos⟩
      · intro he
        have heD := (Nat.mem_divisors.mp he).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos heD hpos,
          (Nat.le_of_dvd hpos heD).trans (mem_Icc.mp hq).2⟩, heD⟩
    rw [← sum_filter, hFilter]
    simp
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if e ∣ q then (1 : ℝ) else 0 := sum_congr rfl hD
    _ = ∑ e ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q, if e ∣ q then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ e ∈ Icc 1 Q, (Q : ℝ) / e := by
      refine sum_le_sum fun e he => ?_
      rw [← sum_filter]
      simpa using card_multiples_in_Icc_le_div (n := Q) (mem_Icc.mp he).1
    _ = _ := by simp only [div_eq_mul_inv, mul_sum]

private theorem b22DivisorKernelMajorant_sum_le {n Q : ℕ} (hn : 1 ≤ n) (hQn : Q ≤ n) :
    (∑ k ∈ Icc 1 n, b22DivisorKernelMajorant Q k) ≤ (Q : ℝ) * logBudget n ^ 2 := by
  let L := logBudget n
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hH := harmonic_bound_logBudget n hn
  have hHQ : (∑ e ∈ Icc 1 Q, (e : ℝ)⁻¹) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQn)
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans hH
  have hQsum : (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)) ≤ (Q : ℝ) * L :=
    (divisor_card_sum_le_harmonic Q).trans (mul_le_mul_of_nonneg_left hHQ (Nat.cast_nonneg _))
  unfold b22DivisorKernelMajorant
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) * L := by
      refine sum_le_sum fun q hq => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ q.divisors, L := by
          refine sum_le_sum fun e he => ?_
          rw [← sum_filter]
          exact (sum_divisor_fractions_le_harmonic n
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (mem_Icc.mp hq).1)).trans hH
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    _ = (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)) * L := (sum_mul _ _ _).symm
    _ ≤ ((Q : ℝ) * L) * L := mul_le_mul_of_nonneg_right hQsum hL
    _ = _ := by simp [L, pow_two, mul_assoc]

/-- A finite absolute sum for the Fourier coefficients of the complement of
the disjoint rational arcs of half-width `w / q`. The additive parameter
`n` only sets the range of signed offsets. -/
theorem rationalArcKernelAbsoluteMass_le {n Q : ℕ} {w : ℝ} (hn : 1 ≤ n)
    (hQ : 0 < Q) (hQn : Q ≤ n) (hw : 0 ≤ w) (hSmall : 2 * w * (Q : ℝ) < 1) :
    (∑ m ∈ Icc 0 (2 * n), ‖kernel (rationalArcCover Q w)ᶜ ((m : ℤ) - n)‖) ≤
      3 * (Q : ℝ) * logBudget n ^ 2 := by
  let L := logBudget n
  let S := Icc 0 (2 * n)
  let F := b22DivisorKernelMajorant Q
  have hMass := b22DivisorKernelMajorant_sum_le hn hQn
  have hPiece (U : Finset ℕ) (f : ℕ → ℕ)
      (hMap : ∀ m ∈ U, f m ∈ Icc 1 n) (hInj : Set.InjOn f (U : Set ℕ)) :
      (∑ m ∈ U, F (f m)) ≤ (Q : ℝ) * L ^ 2 := by
    calc
      _ = ∑ k ∈ U.image f, F k := by rw [sum_image hInj]
      _ ≤ ∑ k ∈ Icc 1 n, F k :=
        sum_le_sum_of_subset_of_nonneg (by simpa only [image_subset_iff] using hMap)
          (fun k _ _ => b22DivisorKernelMajorant_nonneg Q k)
      _ ≤ _ := hMass
  have hLeft : (∑ m ∈ S, if m < n then F (n - m) else 0) ≤ (Q : ℝ) * L^2 := by
    rw [← sum_filter]
    apply hPiece
    · intro m hm
      have hlt := (mem_filter.mp hm).2
      exact mem_Icc.mpr ⟨by omega, Nat.sub_le n m⟩
    · intro m hm k hk heq
      have hlt := (mem_filter.mp (show m ∈ S.filter (· < n) from hm)).2
      have hlt' := (mem_filter.mp (show k ∈ S.filter (· < n) from hk)).2
      change n - m = n - k at heq
      omega
  have hRight : (∑ m ∈ S, if n < m then F (m - n) else 0) ≤ (Q : ℝ) * L^2 := by
    rw [← sum_filter]
    apply hPiece
    · intro m hm
      obtain ⟨hmS, hlt⟩ := mem_filter.mp hm
      have hmax : m ≤ 2 * n := (mem_Icc.mp hmS).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm k hk heq
      have hlt := (mem_filter.mp (show m ∈ S.filter (n < ·) from hm)).2
      have hlt' := (mem_filter.mp (show k ∈ S.filter (n < ·) from hk)).2
      change m - n = k - n at heq
      omega
  have hCenter : (∑ m ∈ S, if m = n then (1 : ℝ) else 0) = 1 := by
    have hnS : n ∈ S := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    simp [hnS]
  have hPoint (m : ℕ) : ‖kernel (rationalArcCover Q w)ᶜ ((m : ℤ) - n)‖ ≤
      (if m = n then (1 : ℝ) else 0) + (if m < n then F (n - m) else 0) +
        (if n < m then F (m - n) else 0) := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have hh : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      have hAbs : ((m : ℤ) - (n : ℤ)).natAbs = n - m := by omega
      rw [ite_eq_right hlt.ne, ite_eq_left hlt, ite_eq_right hlt.not_gt, zero_add, add_zero, ← hAbs]
      exact b22Kernel_deep_norm_le_majorant hQ hw hSmall hh
    · subst m
      simpa using
        norm_kernel_le_one (measurableSet_rationalArcCover Q w).compl (0 : ℤ)
    · have hh : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      have hAbs : ((m : ℤ) - (n : ℤ)).natAbs = m - n := by omega
      rw [ite_eq_right hgt.ne', ite_eq_right hgt.not_gt, ite_eq_left hgt, zero_add, zero_add, ← hAbs]
      exact b22Kernel_deep_norm_le_majorant hQ hw hSmall hh
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hUnit : 1 ≤ (Q : ℝ) * L ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le hQ1 (one_le_pow₀ hL1)
  calc
    _ ≤ ∑ m ∈ S, ((if m = n then (1 : ℝ) else 0) + (if m < n then F (n - m) else 0) +
          (if n < m then F (m - n) else 0)) := sum_le_sum fun m _ => hPoint m
    _ ≤ 1 + (Q : ℝ) * L ^ 2 + (Q : ℝ) * L ^ 2 := by
      simp only [sum_add_distrib, hCenter]
      exact add_le_add (add_le_add le_rfl hLeft) hRight
    _ ≤ _ := by nlinarith only [hUnit]

/-- The same absolute sum for the original B22 wide arcs. -/
theorem b22KernelAbsoluteMass_le {n : ℕ} (hn : 1 ≤ n)
    (hSmall : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    (∑ m ∈ Icc 0 (2 * n), ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) ≤
      3 * (edgeTwo n : ℝ) * logBudget n ^ 2 := by
  rw [← rationalArcCover_eq_wideArcs]
  exact rationalArcKernelAbsoluteMass_le hn (b22EdgeTwo_pos hn) (b22EdgeTwo_le_self hn)
    (by unfold b22NormalizedArcWidth; positivity) hSmall

/-- Each rational denominator contributes at most its total arc length,
uniformly in the Fourier mode. -/
theorem norm_kernel_rationalArcCover_le_width {Q : ℕ} {w : ℝ}
    (hQ : 0 < Q) (hw : 0 ≤ w) (hDisjoint : 2 * w * (Q : ℝ) < 1) (h : ℤ) :
    ‖kernel (rationalArcCover Q w) h‖ ≤ 2 * w * (Q : ℝ) := by
  have hTerm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ‖b22RamanujanPhase q h * ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ ≤ 2 * w := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hwq : 0 ≤ w / (q : ℝ) := div_nonneg hw hq0.le
    have hRam : ‖b22RamanujanPhase q h‖ ≤ (q : ℝ) := by
      unfold b22RamanujanPhase
      calc
        _ ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖phase ((h : ℝ) * (a : ℝ) / q)‖ :=
          norm_sum_le _ _
        _ = (((range q).filter (fun a => a.Coprime q)).card : ℝ) := by simp [norm_circle_phase]
        _ ≤ _ := by exact_mod_cast (card_filter_le (range q) (fun a => a.Coprime q)).trans_eq (card_range q)
    have hInt : ‖∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ ≤ 2 * w / (q : ℝ) := by
      have hEnds : -(w / (q : ℝ)) ≤ w / (q : ℝ) := by linarith only [hwq]
      calc
        _ ≤ ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), ‖mode h t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hEnds
        _ = _ := by simp [mode, norm_circle_phase, two_mul, add_div]
    rw [norm_mul]
    exact (mul_le_mul hRam hInt (norm_nonneg _) hq0.le).trans_eq
      (by field_simp [hq0.ne'])
  rw [b22Kernel_rationalArcCover_eq_ramanujan hQ hw hDisjoint]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ‖b22RamanujanPhase q h * ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ Icc 1 Q, 2 * w := sum_le_sum hTerm
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

/-- A nonzero wide-arc-complement mode is bounded by the total arc length. -/
theorem b22Kernel_norm_le_width_of_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (wideArcs n)ᶜ h‖ ≤ 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) := by
  rw [kernel_compl_eq_neg_of_ne_zero (wideArcs_measurable n) hh, norm_neg,
    ← rationalArcCover_eq_wideArcs]
  exact norm_kernel_rationalArcCover_le_width (b22EdgeTwo_pos hn)
    (by unfold b22NormalizedArcWidth; positivity) hDisjoint h

/-- For one nonzero mode, interchange the common divisors of the mode
with the rational denominators. -/
theorem b22DivisorKernelMajorant_le_divisorTail {Q k : ℕ} (hk : 0 < k) :
    b22DivisorKernelMajorant Q k ≤ (Q : ℝ) * (k.divisors.card : ℝ) / (k : ℝ) := by
  let I := Icc 1 Q
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hRow (q : ℕ) (hq : q ∈ I) :
      (∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / (k : ℝ) else 0) =
        ∑ d ∈ k.divisors, if d ∣ q then (d : ℝ) / (k : ℝ) else 0 := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (mem_Icc.mp hq).1).ne'
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hk.ne'⟩, h.1.1⟩, fun h => ⟨⟨h.2, hq0⟩, h.1.1⟩⟩
  calc
    _ = ∑ q ∈ I, ∑ d ∈ k.divisors, if d ∣ q then (d : ℝ) / (k : ℝ) else 0 :=
      sum_congr rfl hRow
    _ = ∑ d ∈ k.divisors, ∑ q ∈ I, if d ∣ q then (d : ℝ) / (k : ℝ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ k.divisors, (Q : ℝ) / (k : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc
        _ ≤ (Q : ℝ) / (d : ℝ) * ((d : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_multiples_in_Icc_le_div (n := Q) hd0) (by positivity)
        _ = _ := by field_simp [hdR.ne', hk0.ne']
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem b22Kernel_norm_le_divisorTail {n : ℕ} (hn : 1 ≤ n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (wideArcs n)ᶜ h‖ ≤
      (edgeTwo n : ℝ) * (h.natAbs.divisors.card : ℝ) / (h.natAbs : ℝ) := by
  rw [← rationalArcCover_eq_wideArcs]
  exact (b22Kernel_deep_norm_le_majorant (b22EdgeTwo_pos hn)
    (by unfold b22NormalizedArcWidth; positivity) hDisjoint hh).trans
    (b22DivisorKernelMajorant_le_divisorTail (Nat.pos_of_ne_zero (by simpa using hh)))

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Pairs of positive physical frequencies with prescribed divisors and total. -/
def b22MultiplePairs (n r s m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ Icc 1 n).filter fun p => r ∣ p.1 ∧ s ∣ p.2 ∧ p.1 + p.2 = m

/-- At a fixed total only one eligible physical pair occurs in each interval
of length the least common multiple of the two markers. -/
theorem b22MultiplePairs_card_le_lcm {n r s m : ℕ}
    (hr : 0 < r) (hs : 0 < s) :
    (b22MultiplePairs n r s m).card ≤ n / (r.lcm s) + 1 := by
  let S := b22MultiplePairs n r s m
  let f (p : ℕ × ℕ) := p.1 / (r.lcm s)
  have hrs := Nat.lcm_pos hr hs
  have hMap (p : ℕ × ℕ) (hp : p ∈ S) : f p ∈ range (n / (r.lcm s) + 1) := by
    have hpn := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpn))
  have hOrdered (p q : ℕ × ℕ) (hp : p ∈ S) (hq : q ∈ S)
      (hpq : p.1 ≤ q.1) (heq : f p = f q) : p = q := by
    obtain ⟨hpR, hpS, hpM⟩ := (mem_filter.mp hp).2
    obtain ⟨hqR, hqS, hqM⟩ := (mem_filter.mp hq).2
    have hSecond : p.2 = q.2 + (q.1 - p.1) := by omega
    have hS : s ∣ q.1 - p.1 :=
      (Nat.dvd_add_iff_right hqS).mpr (by rwa [← hSecond])
    have hD : r.lcm s ∣ q.1 - p.1 := Nat.lcm_dvd (Nat.dvd_sub hqR hpR) hS
    have hpLow : f p * (r.lcm s) ≤ p.1 := Nat.div_mul_le_self _ _
    have hqHigh : q.1 < (f q + 1) * (r.lcm s) :=
      (Nat.div_lt_iff_lt_mul hrs).1 (Nat.lt_succ_self _)
    rw [← heq, Nat.add_mul, one_mul] at hqHigh
    have hFirst : p.1 = q.1 := by
      by_contra hne
      have hDiff : 0 < q.1 - p.1 := by omega
      have hAtLeast := Nat.le_of_dvd hDiff hD
      omega
    exact Prod.ext hFirst (by omega)
  have hInj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rcases le_total p.1 q.1 with h | h
    · exact hOrdered p q hp hq h heq
    · exact (hOrdered q p hq hp h heq.symm).symm
  simpa only [card_range] using card_le_card_of_injOn f hMap hInj

theorem b22MultiplePairs_card_le {n r s m : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s) :
    (b22MultiplePairs n r s m).card ≤ n / (r * s) + 1 := by
  simpa only [hC.lcm_eq_mul] using b22MultiplePairs_card_le_lcm (n := n) (m := m) hr hs

private def b22AtomPairsOnMultiples (n r s : ℕ) : Finset (Atom × Atom) :=
  (atoms n .second ×ˢ atoms n .second).filter fun p => r ∣ p.1.physical ∧ s ∣ p.2.physical

private theorem b22AtomPairsOnMultiples_fiber_card_le {n r s m : ℕ} {T : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s)
    (hDiv : ∀ a ≤ n, (a.divisors.card : ℝ) ≤ T) :
    (((b22AtomPairsOnMultiples n r s).filter (fun p => p.1.physical + p.2.physical = m)).card : ℝ)
      ≤ T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) := by
  let A := atoms n .second
  let F := (b22AtomPairsOnMultiples n r s).filter (fun p => p.1.physical + p.2.physical = m)
  let G := b22MultiplePairs n r s m
  let fiber (z : ℕ × ℕ) := (A.filter (fun a => a.physical = z.1)) ×ˢ (A.filter (fun a => a.physical = z.2))
  have hCover : F ⊆ G.biUnion fiber := by
    intro p hp
    obtain ⟨hpF, hpM⟩ := mem_filter.mp hp
    obtain ⟨hpA, hpR, hpS⟩ := mem_filter.mp hpF
    obtain ⟨hp1, hp2⟩ := mem_product.mp hpA
    exact mem_biUnion.mpr ⟨(p.1.physical, p.2.physical),
      mem_filter.mpr ⟨mem_product.mpr ⟨b22Atom_physical_mem_Icc hp1, b22Atom_physical_mem_Icc hp2⟩,
        hpR, hpS, hpM⟩, mem_product.mpr ⟨mem_filter.mpr ⟨hp1,rfl⟩, mem_filter.mpr ⟨hp2,rfl⟩⟩⟩
  have hF (a : ℕ) (ha : a ≤ n) : ((A.filter (fun u => u.physical = a)).card : ℝ) ≤ T ^ 2 := by
    have hC := b22AtomPhysicalFiber_card_le n a
    have hCR : ((A.filter (fun u => u.physical = a)).card : ℝ) ≤ (a.divisors.card : ℝ)^2 := by
      exact_mod_cast hC
    exact hCR.trans (pow_le_pow_left₀ (by positivity) (hDiv a ha) 2)
  have hFiber (z : ℕ × ℕ) (hz : z ∈ G) : ((fiber z).card : ℝ) ≤ T ^ 4 := by
    obtain ⟨hz1, hz2⟩ := mem_product.mp (mem_filter.mp hz).1
    simp only [fiber, card_product, Nat.cast_mul]
    exact (mul_le_mul (hF z.1 (mem_Icc.mp hz1).2) (hF z.2 (mem_Icc.mp hz2).2)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hrs := Nat.mul_pos hr hs
  have hrsR : (0 : ℝ) < (r : ℝ) * s := by positivity
  have hnD : ((n / (r * s) : ℕ) : ℝ) ≤ (n : ℝ) / ((r : ℝ) * s) :=
    (le_div_iff₀ hrsR).2 (by exact_mod_cast Nat.div_mul_le_self n (r * s))
  have hG : (G.card : ℝ) ≤ 1 + (n : ℝ) / ((r : ℝ) * s) := by
    have hGN : (G.card : ℝ) ≤ ((n / (r * s) : ℕ) : ℝ) + 1 := by
      exact_mod_cast b22MultiplePairs_card_le (n := n) (m := m) hr hs hC
    linarith only [hGN, hnD]
  calc
    (F.card : ℝ) ≤ ∑ z ∈ G, ((fiber z).card : ℝ) := by
      exact_mod_cast (card_le_card hCover).trans card_biUnion_le
    _ ≤ ∑ _ ∈ G, T ^ 4 := sum_le_sum hFiber
    _ = (G.card : ℝ) * T ^ 4 := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hG (by positivity)).trans_eq (mul_comm _ _)

/-- A common weighted offset bound for two differently marked physical supports.
The atom cut may include the frozen scale condition and any additional restrictions. -/
theorem b22SeparatedWeightedPhysicalCut_norm_le_offsetMass
    {n r s : ℕ} {T W : ℝ} (u v : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s) (hW : 0 ≤ W)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖a.weight (u a.short)‖ ≤ W)
    (hv : ∀ a ∈ atoms n .second, ‖a.weight (v a.short)‖ ≤ W)
    (hU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r ∣ a.physical)
    (hV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → s ∣ a.physical) :
    ‖b22SeparatedWeightedPhysicalCut n u v P‖ ≤
      W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) *
        (∑ m ∈ Icc 0 (2 * n), ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) := by
  let A := atoms n .second
  let S := b22AtomPairsOnMultiples n r s
  let M := Icc 0 (2 * n)
  let t (p : Atom × Atom) := p.1.physical + p.2.physical
  let K (m : ℕ) := ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖
  have hMaps (p : Atom × Atom) (hp : p ∈ S) : t p ∈ M := by
    have hA := mem_product.mp (mem_filter.mp hp).1
    have h1 := (mem_Icc.mp (b22Atom_physical_mem_Icc hA.1)).2
    have h2 := (mem_Icc.mp (b22Atom_physical_mem_Icc hA.2)).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, by dsimp only [t]; omega⟩
  have hCore : ‖b22SeparatedWeightedPhysicalCut n u v P‖ ≤
      ∑ p ∈ S, W ^ 2 * K (t p) := by
    unfold b22SeparatedWeightedPhysicalCut
    have hE : (∑ p ∈ S, W ^ 2 * K (t p)) =
        ∑ a ∈ A, ∑ b ∈ A, if r ∣ a.physical ∧ s ∣ b.physical then
          W ^ 2 * K (a.physical + b.physical) else 0 := by
      rw [show S = (A ×ˢ A).filter (fun p => r ∣ p.1.physical ∧ s ∣ p.2.physical) from rfl, sum_filter, sum_product]
    rw [hE]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
    by_cases hD : r ∣ a.physical ∧ s ∣ b.physical
    · rw [ite_eq_left hD]
      by_cases hP : P a.physical b.physical ∧ ¬balancedShorts n a b
      · rw [ite_eq_left hP, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        change ‖a.weight (u a.short)‖ * ‖b.weight (v b.short)‖ *
          ‖kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)‖ ≤ W ^ 2 * K (a.physical + b.physical)
        dsimp only [K]
        rw [Nat.cast_add, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hu a ha) (hv b hb) (norm_nonneg _) hW) (norm_nonneg _)
      · rw [ite_eq_right hP, norm_zero]
        exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
    · rw [ite_eq_right hD]
      have hin : u a.short a.long = 0 ∨ v b.short b.long = 0 := by
        by_contra! hn
        exact hD ⟨hU a ha hn.1, hV b hb hn.2⟩
      rcases hin with hu0 | hv0
      · simp [Atom.weight, hu0]
      · simp [Atom.weight, hv0]
  have hGroup (m : ℕ) (hm : m ∈ M) :
      (∑ p ∈ S.filter (fun p => t p = m), W ^ 2 * K (t p)) ≤
        (W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s))) * K m := by
    let F := S.filter (fun p => t p = m)
    have hCard := b22AtomPairsOnMultiples_fiber_card_le (m := m) hr hs hC hDiv
    calc
      _ = ∑ _ ∈ F, W ^ 2 * K m := by
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      _ = (F.card : ℝ) * (W ^ 2 * K m) := by simp
      _ ≤ (T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s))) * (W ^ 2 * K m) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  refine hCore.trans ?_
  rw [← sum_fiberwise_of_maps_to hMaps]
  exact (sum_le_sum hGroup).trans_eq (mul_sum _ _ _).symm

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private theorem half_le_natFloor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hOne : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hx
  have hlt := Nat.lt_floor_add_one x
  linarith only [hOne, hlt]

private theorem b22VerifiedStepCap_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (127 / 256 : ℝ) / 4 ≤ (verifiedStepCap n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hA : 1 ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hB : 1 ≤ (n : ℝ) ^ (111 / 256 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  calc
    _ = ((n : ℝ) ^ (1 / 16 : ℝ) / 2) * ((n : ℝ) ^ (111 / 256 : ℝ) / 2) := by
      rw [div_mul_div_comm, ← Real.rpow_add hn0]
      norm_num
    _ ≤ (cutoff n : ℝ) * (⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℝ) :=
      mul_le_mul (half_le_natFloor hA) (half_le_natFloor hB) (by positivity) (Nat.cast_nonneg _)
    _ = _ := by unfold verifiedStepCap; push_cast; rfl

/-- A nonzero marker has to leave room for the short label and a second
large divisor in its actual physical addend. -/
theorem b22GoodVaughanMark_le_power {n r : ℕ} {a : Atom} (hn : 1 ≤ n) (ha : a ∈ atoms n .second)
    (hMark : b22GoodVaughanMark n r a.short a.long ≠ 0) :
    (r : ℝ) ≤ 2 * (n : ℝ) ^ (321 / 512 : ℝ) := by
  let V := b22SecondaryCutoff n a.short
  have hM : b22VaughanMarkedRest n r a.short a.long ≠ 0 := by
    intro hZ
    exact hMark (by simp [b22GoodVaughanMark, b22RestrictPhysical, hZ])
  have hMem : r ∈ a.long.divisors := by
    by_contra he
    exact hM (by simp [b22VaughanMarkedRest, he])
  have hDiv := (Nat.mem_divisors.mp hMem).1
  have hMu : b22VaughanMuFactor V (a.long / r) ≠ 0 := by
    intro hZ
    change b22VaughanMuFactor (b22SecondaryCutoff n a.short) (a.long / r) = 0 at hZ
    exact hM (by simp [b22VaughanMarkedRest, hMem, hZ])
  have hd : ∃ d ∈ (a.long / r).divisors, V < d := by
    by_contra! h
    apply hMu
    rw [b22VaughanMuFactor_apply]
    exact sum_eq_zero fun d hd => ite_eq_right (not_lt_of_ge (h d hd))
  obtain ⟨d, hd, hdV⟩ := hd
  obtain ⟨j, hj⟩ := (Nat.mem_divisors.mp hd).1
  have hRD : r * d ∣ a.long := by
    refine ⟨j, ?_⟩
    rw [← Nat.div_mul_cancel hDiv, hj]
    ring
  have hPhys := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
  have hadr : a.short * d * r ≤ n := by
    have hDvd : (a.short * d * r) ∣ a.physical := by
      rw [b22Atom_physical_eq_mul ha, mul_assoc, mul_comm d r]
      exact Nat.mul_dvd_mul_left _ hRD
    exact (Nat.le_of_dvd hPhys.1 hDvd).trans hPhys.2
  have ha0 := b22Atom_short_pos ha
  have hStep : verifiedStepCap n < a.short * d * d := b22Secondary_step_gt ha0 hdV hdV
  have haLow : edgeOne n < a.short := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have haR : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (a.short : ℝ) :=
    ((Nat.floor_lt (by positivity)).1 haLow).le
  have hStepR : (n : ℝ) ^ (127 / 256 : ℝ) / 4 ≤ (a.short : ℝ) * (d : ℝ) * d :=
    (b22VerifiedStepCap_lower hn).trans (by exact_mod_cast hStep.le)
  have hsquare : ((n : ℝ) ^ (191 / 512 : ℝ) / 2)^2 ≤ ((a.short : ℝ) * (d : ℝ))^2 := by
    calc
      _ = ((n : ℝ) ^ (1 / 4 : ℝ)) * ((n : ℝ) ^ (127 / 256 : ℝ) / 4) := by
        have hSq : ((n : ℝ) ^ (191 / 512 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (191 / 256 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          norm_num
        rw [div_pow, hSq, show (2 : ℝ)^2 = 4 by norm_num, ← mul_div_assoc, ← Real.rpow_add hn0]
        norm_num
      _ ≤ (a.short : ℝ) * ((a.short : ℝ) * (d : ℝ) * d) :=
        mul_le_mul haR hStepR (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hLow := (sq_le_sq₀ (by positivity : 0 ≤ (n : ℝ) ^ (191 / 512 : ℝ) / 2)
    (by positivity : 0 ≤ (a.short : ℝ) * (d : ℝ))).1 hsquare
  have hDen : 0 < (n : ℝ) ^ (191 / 512 : ℝ) / 2 := by positivity
  have hNum : ((n : ℝ) ^ (191 / 512 : ℝ) / 2) * (r : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hLow (Nat.cast_nonneg _)).trans (by exact_mod_cast hadr)
  calc
    _ ≤ (n : ℝ) / ((n : ℝ) ^ (191 / 512 : ℝ) / 2) :=
      (le_div_iff₀' hDen).2 hNum
    _ = 2 * (n : ℝ) ^ (321 / 512 : ℝ) := by
      have hQuot : (n : ℝ) / (n : ℝ) ^ (191 / 512 : ℝ) = (n : ℝ) ^ (321 / 512 : ℝ) := by
        calc
          _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (191 / 512 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
      rw [div_div_eq_mul_div, mul_comm (n : ℝ) 2, mul_div_assoc, hQuot]

def b22NearMarkLower (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊

def b22NearMarkRadius (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊

def b22NearMarkCap (n : ℕ) : ℕ := ⌊2 * (n : ℝ) ^ (321 / 512 : ℝ)⌋₊

def b22NearMarks (n r s : ℕ) : Prop :=
  b22NearMarkLower n ≤ r ∧ b22NearMarkLower n ≤ s ∧ r ≠ s ∧
    r ≤ s + b22NearMarkRadius n ∧ s ≤ r + b22NearMarkRadius n

theorem b22GoodVaughanMark_le_nearMarkCap {n r : ℕ} {a : Atom} (hn : 1 ≤ n) (ha : a ∈ atoms n .second)
    (hMark : b22GoodVaughanMark n r a.short a.long ≠ 0) :
    r ≤ b22NearMarkCap n := Nat.le_floor (b22GoodVaughanMark_le_power hn ha hMark)

theorem b22NearMarkLower_pos {n : ℕ} (hn : 1 ≤ n) : 0 < b22NearMarkLower n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := (Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 3 / 8)).trans
    (Nat.le_ceil ((n : ℝ) ^ (3 / 8 : ℝ)))
  unfold b22NearMarkLower
  exact_mod_cast h

theorem eventually_b22NearMarkRadius_le_half_lower :
    ∀ᶠ n : ℕ in atTop, 2 * b22NearMarkRadius n ≤ b22NearMarkLower n := by
  have ht := ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 - 1 / 32 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with n hLarge hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hLarge' : 2 * (n : ℝ) ^ (1 / 32 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
    change 2 ≤ (n : ℝ) ^ (3 / 8 - 1 / 32 : ℝ) at hLarge
    have hS := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hn0.le (1 / 32 : ℝ))
    rw [← Real.rpow_add hn0] at hS
    norm_num at hS ⊢
    exact hS
  have hRadius : (b22NearMarkRadius n : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := Nat.floor_le (by positivity)
  have hLower : (n : ℝ) ^ (3 / 8 : ℝ) ≤ b22NearMarkLower n := Nat.le_ceil _
  exact_mod_cast (show (2 : ℝ) * (b22NearMarkRadius n : ℝ) ≤ b22NearMarkLower n by
    linarith only [hLarge', hRadius, hLower])

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private def smallDivisorMarkedPair (n r s : ℕ) : ℂ :=
  b22SeparatedWeightedPhysicalCut n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
    (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n)

def b22NoCrossNearMarkValue (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    if b22NearMarks n r s then smallDivisorMarkedPair n r s else 0

def b22NoCrossOtherMarkValue (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    if b22NearMarks n r s then 0 else smallDivisorMarkedPair n r s

theorem b22NoCrossSmallDivisor_nearMarks_partition (n : ℕ) :
    b22NoCrossOtherMarkValue n + b22NoCrossNearMarkValue n = b22NoCrossSmallDivisorValue n := by
  unfold b22NoCrossOtherMarkValue b22NoCrossNearMarkValue b22NoCrossSmallDivisorValue
  simp only [← sum_add_distrib]
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
  by_cases hrs : b22NearMarks n r s <;> simp [hrs, smallDivisorMarkedPair]

private theorem b22MarkOffMultiples_nonzero {n r s a m : ℕ}
    (h : b22MarkOffMultiples n r s a m ≠ 0) : b22GoodVaughanMark n r a m ≠ 0 := by
  intro hz
  exact h (by simp [b22MarkOffMultiples, b22RestrictPhysical, hz])

private theorem smallDivisorMarkedPair_eq_zero_of_gt {n r s : ℕ} (hn : 1 ≤ n)
    (hr : b22NearMarkCap n < r) : smallDivisorMarkedPair n r s = 0 := by
  unfold smallDivisorMarkedPair b22SeparatedWeightedPhysicalCut
  refine sum_eq_zero (fun a ha => sum_eq_zero (fun b _ => ?_))
  have hz : b22MarkOffMultiples n r s a.short a.long = 0 := by
    by_contra h
    exact hr.not_ge (b22GoodVaughanMark_le_nearMarkCap hn ha (b22MarkOffMultiples_nonzero h))
  split_ifs <;> simp [Atom.weight, hz]

private theorem smallDivisorMarkedPair_norm_le {n r s : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hW : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hr : r ∈ b22GoodPrimeMarks n) (hs : s ∈ b22GoodPrimeMarks n) (hrs : r ≠ s) :
    ‖smallDivisorMarkedPair n r s‖ ≤
      (3 * T ^ 6 * (edgeTwo n : ℝ) * logBudget n ^ 4) * (1 + (n : ℝ) / ((r : ℝ) * s)) := by
  let W := T * logBudget n
  have hW0 : 0 ≤ W := mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans (one_le_logBudget n))
  have hrP : r.Prime := (mem_filter.mp hr).2.1
  have hsP : s.Prime := (mem_filter.mp hs).2.1
  have hC : r.Coprime s := (Nat.coprime_primes hrP hsP).2 hrs
  have hWeight (r s : ℕ) : ∀ a ∈ atoms n .second, ‖b22MarkOffMultiples n r s a.short a.long‖ ≤ W := by
    intro a ha
    exact norm_b22RestrictPhysical_le hW0
      (norm_b22RestrictPhysical_le hW0 (norm_b22VaughanMarkedRest_le (b22Atom_long_le ha) hT hDiv))
  have hAtom (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
      ‖a.weight (b22MarkOffMultiples n r s a.short)‖ ≤ W := by
    simpa only [b22AtomPhaseWeight, mul_one, Complex.norm_real] using
      norm_b22AtomPhaseWeight_le (z := fun _ => 1) ha hW0 (hWeight r s) (by simp)
  have hSupport (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second)
      (h : b22MarkOffMultiples n r s a.short a.long ≠ 0) : r ∣ a.physical :=
    (b22GoodVaughanMark_support hn ha (b22MarkOffMultiples_nonzero h)).2.1
  have hPair := b22SeparatedWeightedPhysicalCut_norm_le_offsetMass
    (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
    (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n) hrP.pos hsP.pos hC hW0 hDiv
    (hAtom r s) (hAtom s r) (hSupport r s) (hSupport s r)
  have hRatio : 0 ≤ (1 + (n : ℝ) / ((r : ℝ) * s)) := by positivity
  calc
    _ ≤ _ := hPair
    _ ≤ W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) *
          (3 * (edgeTwo n : ℝ) * logBudget n ^ 2) :=
      mul_le_mul_of_nonneg_left (b22KernelAbsoluteMass_le hn hW)
        (mul_nonneg (by positivity) hRatio)
    _ = _ := by dsimp only [W]; ring

private theorem nearMarkSum_bound {n R U : ℕ} (hR : 0 < R) :
    (∑ r ∈ Icc R U, (1 + 2 * (n : ℝ) / (r : ℝ)^2)) ≤ (U : ℝ) + 4 * (n : ℝ) / R := by
  by_cases hRU : R ≤ U
  · have hSplit : insert R (Ico (R + 1) (U + 1)) = Icc R U := by
      ext r
      simp only [mem_insert, mem_Ico, mem_Icc]
      omega
    have hNot : R ∉ Ico (R + 1) (U + 1) := by simp
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hR0 : (0 : ℝ) < R := zero_lt_one.trans_le hR'
    have hRInv : ((R : ℝ)^2)⁻¹ ≤ (R : ℝ)⁻¹ := by
      apply inv_anti₀ hR0
      nlinarith only [mul_le_mul_of_nonneg_right hR' hR0.le]
    have hTail :
        (∑ r ∈ Icc R U, ((r : ℝ)^2)⁻¹) ≤ 2 * (R : ℝ)⁻¹ := by
      rw [← hSplit, sum_insert hNot, two_mul]
      exact add_le_add hRInv (reciprocal_square_tail_le hR hRU)
    have hCard : ((Icc R U).card : ℝ) ≤ U := by
      exact_mod_cast (show (Icc R U).card ≤ U by rw [Nat.card_Icc]; omega)
    simp only [sum_add_distrib, div_eq_mul_inv, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ (U : ℝ) + 2 * (n : ℝ) * (2 * (R : ℝ)⁻¹) :=
        (add_le_add) hCard (mul_le_mul_of_nonneg_left hTail (by positivity))
      _ = _ := by ring
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hRU), sum_empty]
    positivity

theorem b22NoCrossNearMarkValue_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hW : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hRadius : 2 * b22NearMarkRadius n ≤ b22NearMarkLower n) :
    ‖b22NoCrossNearMarkValue n‖ ≤ 54 * T ^ 6 * logBudget n ^ 4 * (n : ℝ) ^ (1523 / 1536 : ℝ) := by
  let G := b22GoodPrimeMarks n
  let R := b22NearMarkLower n
  let U := b22NearMarkCap n
  let J := b22NearMarkRadius n
  let A := G.filter fun r => r ∈ Icc R U
  let S (r : ℕ) := G.filter (b22NearMarks n r)
  let C := 3 * T ^ 6 * (edgeTwo n : ℝ) * logBudget n ^ 4
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR := b22NearMarkLower_pos hn
  have hRestrict : b22NoCrossNearMarkValue n = ∑ r ∈ A, ∑ s ∈ S r, smallDivisorMarkedPair n r s := by
    unfold b22NoCrossNearMarkValue
    rw [show A = G.filter (· ∈ Icc R U) from rfl, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ Icc R U
    · rw [ite_eq_left hr, show S r = G.filter (b22NearMarks n r) from rfl, sum_filter]
    · rw [ite_eq_right hr]
      refine sum_eq_zero fun s _ => ?_
      by_cases hNear : b22NearMarks n r s
      · rw [ite_eq_left hNear]
        have hAbove : U < r := by
          have hL : R ≤ r := hNear.1
          exact lt_of_not_ge (fun h => hr (mem_Icc.mpr ⟨hL, h⟩))
        exact smallDivisorMarkedPair_eq_zero_of_gt hn hAbove
      · exact ite_eq_right hNear
  have hNeighbor (r : ℕ) : (S r).card ≤ 2 * J + 1 := by
    have hSub : S r ⊆ Icc (r - J) (r + J) := by
      intro s hs
      obtain ⟨_, _, _, hL, hU⟩ := (mem_filter.mp hs).2
      change r ≤ s + J at hL
      exact mem_Icc.mpr ⟨by omega, hU⟩
    exact (card_le_card hSub).trans (by rw [Nat.card_Icc]; omega)
  have hRatio (r s : ℕ) (hNear : b22NearMarks n r s) :
      (n : ℝ) / ((r : ℝ) * s) ≤ 2 * (n : ℝ) / (r : ℝ)^2 := by
    obtain ⟨hr, hs, _, hLow, _⟩ := hNear
    change 2 * J ≤ R at hRadius
    change R ≤ r at hr
    change R ≤ s at hs
    change r ≤ s + J at hLow
    have hrs : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show r ≤ 2*s by omega)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hR.trans_le hr
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hR.trans_le hs
    apply (div_le_div_iff₀ (mul_pos hr0 hs0) (sq_pos_of_pos hr0)).2
    calc
      _ = ((n : ℝ) * r) * r := by ring
      _ ≤ ((n : ℝ) * r) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = _ := by ring
  have hRow (r : ℕ) (hr : r ∈ A) :
      (∑ s ∈ S r, ‖smallDivisorMarkedPair n r s‖) ≤
        (C * (2 * (J : ℝ) + 1)) * (1 + 2 * (n : ℝ) / (r : ℝ)^2) := by
    let f := 1 + 2 * (n : ℝ) / (r : ℝ)^2
    have hF : 0 ≤ f := by dsimp only [f]; positivity
    have hN : ((S r).card : ℝ) ≤ 2 * (J : ℝ) + 1 := by exact_mod_cast hNeighbor r
    calc
      _ ≤ ∑ _ ∈ S r, C * f := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨hsG, hNear⟩ := mem_filter.mp hs
        exact (smallDivisorMarkedPair_norm_le hn hT hDiv hW (mem_filter.mp hr).1 hsG hNear.2.2.1).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hRatio r s hNear)) hC)
      _ = ((S r).card : ℝ) * (C * f) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (J : ℝ) + 1) * (C * f) := mul_le_mul_of_nonneg_right hN (mul_nonneg hC hF)
      _ = _ := by dsimp only [f]; ring
  have hSum :
      ‖b22NoCrossNearMarkValue n‖ ≤ C * (2 * (J : ℝ) + 1) * ((U : ℝ) + 4 * (n : ℝ) / R) := by
    rw [hRestrict]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ r ∈ A, (C * (2 * (J : ℝ) + 1)) * (1 + 2 * (n : ℝ) / (r : ℝ)^2) := sum_le_sum hRow
      _ = _ * (∑ r ∈ A, (1 + 2 * (n : ℝ) / (r : ℝ)^2)) := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (fun r hr => (mem_filter.mp hr).2)
          (fun _ _ _ => by positivity)).trans (nearMarkSum_bound (n := n) (U := U) hR)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hQ : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hJ : 2 * (J : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (1 / 32 : ℝ) := by
    have hFloor : (J : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := Nat.floor_le (by positivity)
    linarith only [hFloor, Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have hU : (U : ℝ) ≤ 2 * (n : ℝ) ^ (321 / 512 : ℝ) := Nat.floor_le (by positivity)
  have hNR : (n : ℝ) / R ≤ (n : ℝ) ^ (321 / 512 : ℝ) := by
    have hCeil : (n : ℝ) ^ (3 / 8 : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
    calc
      _ ≤ (n : ℝ) / (n : ℝ) ^ (3 / 8 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hCeil
      _ = (n : ℝ) ^ (5 / 8 : ℝ) := by
        calc
          _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (3 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hU' : (U : ℝ) + 4 * (n : ℝ) / R ≤ 6 * (n : ℝ) ^ (321 / 512 : ℝ) := by
    calc
      _ = (U : ℝ) + 4 * ((n : ℝ) / R) := by ring
      _ ≤ (2 * (n : ℝ) ^ (321 / 512 : ℝ)) + 4 * (n : ℝ) ^ (321 / 512 : ℝ) :=
        (add_le_add) hU (mul_le_mul_of_nonneg_left hNR (by norm_num))
      _ = _ := by ring
  have hC' : C ≤ 3 * T ^ 6 * (n : ℝ) ^ (1 / 3 : ℝ) * logBudget n ^ 4 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)
  calc
    _ ≤ _ := hSum
    _ ≤ (3 * T ^ 6 * (n : ℝ) ^ (1 / 3 : ℝ) * logBudget n ^ 4) *
          (3 * (n : ℝ) ^ (1 / 32 : ℝ)) * (6 * (n : ℝ) ^ (321 / 512 : ℝ)) :=
      mul_le_mul (mul_le_mul hC' hJ (by positivity) (by positivity)) hU' (by positivity) (by positivity)
    _ = _ := by
      calc
        _ = (54 * T ^ 6 * logBudget n ^ 4) *
              (((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 32 : ℝ)) * (n : ℝ) ^ (321 / 512 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num

theorem b22NoCrossNearMarkValue_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22NoCrossNearMarkValue n‖ ≤ C * (n : ℝ) ^ (1523 / 1536 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 54) (j := 6) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint, eventually_b22NearMarkRadius_le_half_lower]
    with n hW hR
  exact fun hn _ hT hDiv => b22NoCrossNearMarkValue_finite_bound hn hT hDiv hW hR

theorem b22NoCrossNearMarkValue_saving : Saving b22NoCrossNearMarkValue :=
  b22_saving_of_pointwise_power (by norm_num : (1523 / 1536 : ℝ) < 1)
    (fun _ => b22NoCrossNearMarkValue_power_bound)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Control of the remaining mark pairs on the same sparse even targets,
with the original weights and the physical common-divisor cut. -/
def B22OtherMarksExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22NoCrossOtherMarkValue n‖ ≤ e * (n : ℝ)

theorem b22Separated_iff_otherMarks_exceptional :
    B22Separated ↔ B22OtherMarksExceptional := by
  rw [b22Separated_iff_smallCommonDivisor_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossNearMarkValue_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22NoCrossSmallDivisor_nearMarks_partition n)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossNearMarkValue_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22NoCrossSmallDivisor_nearMarks_partition n]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_otherMarks_exceptional (hBalanced : B22Balanced)
    (hRest : B22OtherMarksExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_otherMarks_exceptional.mpr hRest)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- Both original atomic weights, with the mark restrictions and the physical
common-divisor cut retained before multiplication by the arc kernel. -/
def b22OtherMarkPairWeight (n : ℕ) (a b : Atom) : ℂ :=
  if a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b then
    ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
      if b22NearMarks n r s then 0 else
        (a.weight (b22MarkOffMultiples n r s a.short) : ℂ) *
          (b.weight (b22MarkOffMultiples n s r b.short) : ℂ)
  else 0

/-- The signed coefficient for prescribed physical addends, after grouping
all original atoms and prime marks. -/
def b22OtherMarkPhysicalCoefficient (n x y : ℕ) : ℂ :=
  ∑ a ∈ (atoms n .second).filter (fun a => a.physical = x),
    ∑ b ∈ (atoms n .second).filter (fun b => b.physical = y), b22OtherMarkPairWeight n a b

def b22OtherMarkPhysicalValue (n : ℕ) (P : ℕ → ℕ → Prop) : ℂ :=
  ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
    if P x y then b22OtherMarkPhysicalCoefficient n x y *
      kernel (wideArcs n)ᶜ ((x : ℤ) + y - n) else 0

private theorem norm_b22MarkOffMultiples_weight_le (n r s : ℕ) (a : Atom) :
    ‖a.weight (b22MarkOffMultiples n r s a.short)‖ ≤
      ‖a.weight (b22GoodVaughanMark n r a.short)‖ := by
  by_cases h : s ∣ a.short * a.long
  · simp [Atom.weight, b22MarkOffMultiples, b22RestrictPhysical, h]
    positivity
  · simp [Atom.weight, b22MarkOffMultiples, b22RestrictPhysical, h]

private def b22AbsoluteMarkWeight (n : ℕ) (a : Atom) : ℝ :=
  ∑ r ∈ b22GoodPrimeMarks n, ‖a.weight (b22GoodVaughanMark n r a.short)‖

private theorem b22AbsoluteMarkWeight_nonneg (n : ℕ) (a : Atom) : 0 ≤ b22AbsoluteMarkWeight n a :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem b22AbsoluteMarkWeight_le {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) {a : Atom} (ha : a ∈ atoms n .second) :
    b22AbsoluteMarkWeight n a ≤ T ^ 2 * logBudget n := by
  let L := logBudget n
  let G := b22GoodPrimeMarks n
  let R := G.filter (fun r => r ∣ a.physical)
  let f (r : ℕ) := ‖a.weight (b22GoodVaughanMark n r a.short)‖
  have hW0 : 0 ≤ T * L := mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans (one_le_logBudget n))
  have hWeight (r : ℕ) : f r ≤ T * L := by
    have hAtom (b : Atom) (hb : b ∈ atoms n .second) :
        ‖b22GoodVaughanMark n r b.short b.long‖ ≤ T * L :=
      norm_b22RestrictPhysical_le hW0 (norm_b22VaughanMarkedRest_le (b22Atom_long_le hb) hT hDiv)
    simpa only [f, b22AtomPhaseWeight, mul_one, Complex.norm_real] using
      norm_b22AtomPhaseWeight_le (z := fun _ => 1) ha hW0 hAtom (by simp)
  have hPhys := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
  have hSub : R ⊆ a.physical.divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, (zero_lt_one.trans_le hPhys.1).ne'⟩
  have hCard : (R.card : ℝ) ≤ T :=
    (show (R.card : ℝ) ≤ a.physical.divisors.card by exact_mod_cast Finset.card_le_card hSub).trans
      (hDiv _ hPhys.2)
  calc
    b22AbsoluteMarkWeight n a = ∑ r ∈ R, f r := by
      rw [show R = G.filter (fun r => r ∣ a.physical) from rfl, sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ∣ a.physical
      · simp [hr, f]
      · have hz : b22GoodVaughanMark n r a.short a.long = 0 := by
          by_contra h
          exact hr (b22GoodVaughanMark_support hn ha h).2.1
        simp [hr, f, Atom.weight, hz]
    _ ≤ ∑ _ ∈ R, T * L := sum_le_sum fun r _ => hWeight r
    _ = (R.card : ℝ) * (T * L) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ T * (T * L) := mul_le_mul_of_nonneg_right hCard hW0
    _ = _ := by dsimp only [L]; ring

private theorem norm_b22OtherMarkPairWeight_le (n : ℕ) (a b : Atom) :
    ‖b22OtherMarkPairWeight n a b‖ ≤ b22AbsoluteMarkWeight n a * b22AbsoluteMarkWeight n b := by
  by_cases h : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b
  · unfold b22OtherMarkPairWeight b22AbsoluteMarkWeight
    rw [ite_eq_left h, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    by_cases hNear : b22NearMarks n r s
    · rw [ite_eq_left hNear, norm_zero]
      positivity
    · rw [ite_eq_right hNear, norm_mul, Complex.norm_real, Complex.norm_real]
      exact mul_le_mul (norm_b22MarkOffMultiples_weight_le n r s a)
        (norm_b22MarkOffMultiples_weight_le n s r b) (norm_nonneg _) (norm_nonneg _)
  · rw [b22OtherMarkPairWeight, ite_eq_right h, norm_zero]
    exact mul_nonneg (b22AbsoluteMarkWeight_nonneg n a) (b22AbsoluteMarkWeight_nonneg n b)

theorem norm_b22OtherMarkPhysicalCoefficient_le {n x y : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) (hx : x ≤ n) (hy : y ≤ n) :
    ‖b22OtherMarkPhysicalCoefficient n x y‖ ≤ T ^ 8 * logBudget n ^ 2 := by
  let A (m : ℕ) := (atoms n .second).filter (fun a => a.physical = m)
  let B := T ^ 2 * logBudget n
  have hB0 : 0 ≤ B := mul_nonneg (sq_nonneg T) (zero_le_one.trans (one_le_logBudget n))
  have hFiberCard (m : ℕ) (hm : m ≤ n) : ((A m).card : ℝ) ≤ T ^ 2 :=
    (show ((A m).card : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 by
      exact_mod_cast b22AtomPhysicalFiber_card_le n m).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv m hm) 2)
  have hPair (a b : Atom) (ha : a ∈ A x) (hb : b ∈ A y) : ‖b22OtherMarkPairWeight n a b‖ ≤ B ^ 2 := by
    rw [pow_two]
    exact (norm_b22OtherMarkPairWeight_le n a b).trans
      (mul_le_mul (b22AbsoluteMarkWeight_le hn hT hDiv (mem_filter.mp ha).1)
        (b22AbsoluteMarkWeight_le hn hT hDiv (mem_filter.mp hb).1)
        (b22AbsoluteMarkWeight_nonneg n b) hB0)
  unfold b22OtherMarkPhysicalCoefficient
  calc
    _ ≤ ∑ a ∈ A x, ∑ b ∈ A y, ‖b22OtherMarkPairWeight n a b‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ ∈ A x, ∑ _ ∈ A y, B ^ 2 := sum_le_sum fun a ha => sum_le_sum fun b hb => hPair a b ha hb
    _ = (((A x).card : ℝ) * ((A y).card : ℝ)) * B ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (T ^ 2 * T ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (hFiberCard x hx) (hFiberCard y hy) (Nat.cast_nonneg _) (sq_nonneg T)) (sq_nonneg _)
    _ = _ := by dsimp only [B]; ring

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

theorem b22OtherMarkPhysicalValue_true (n : ℕ) :
    b22OtherMarkPhysicalValue n (fun _ _ => True) = b22NoCrossOtherMarkValue n := by
  let I := Icc 1 n
  let A := atoms n .second
  let G := b22GoodPrimeMarks n
  let f (p : Atom × Atom) := (p.1.physical, p.2.physical)
  let K (p : ℕ × ℕ) := kernel (wideArcs n)ᶜ ((p.1 : ℤ) + p.2 - n)
  let term (r s : ℕ) (a b : Atom) :=
    if a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b then
      if b22NearMarks n r s then 0 else
        (a.weight (b22MarkOffMultiples n r s a.short) : ℂ) *
          (b.weight (b22MarkOffMultiples n s r b.short) : ℂ) * K (a.physical, b.physical)
    else 0
  have hMaps (p : Atom × Atom) (hp : p ∈ A ×ˢ A) : f p ∈ I ×ˢ I := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨b22Atom_physical_mem_Icc ha, b22Atom_physical_mem_Icc hb⟩
  have hFiber (xy : ℕ × ℕ) :
      (A ×ˢ A).filter (fun p => f p = xy) =
        (A.filter (fun a => a.physical = xy.1)) ×ˢ (A.filter (fun b => b.physical = xy.2)) := by
    ext p
    simp only [mem_filter, mem_product, f, Prod.ext_iff]
    tauto
  have hPhysical (xy : ℕ × ℕ) :
      b22OtherMarkPhysicalCoefficient n xy.1 xy.2 * K xy =
        ∑ p ∈ (A ×ˢ A).filter (fun p => f p = xy), b22OtherMarkPairWeight n p.1 p.2 * K (f p) := by
    rw [hFiber, sum_product, b22OtherMarkPhysicalCoefficient, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    have hx : a.physical = xy.1 := (mem_filter.mp ha).2
    have hy : b.physical = xy.2 := (mem_filter.mp hb).2
    rw [show f (a, b) = xy from Prod.ext hx hy]
  have hAtomic (p : Atom × Atom) :
      b22OtherMarkPairWeight n p.1 p.2 * K (f p) =
        ∑ rs ∈ G ×ˢ G, term rs.1 rs.2 p.1 p.2 := by
    rw [sum_product]
    by_cases h : p.1.physical.gcd p.2.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n p.1 p.2
    · rw [b22OtherMarkPairWeight, ite_eq_left h, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      by_cases hNear : b22NearMarks n r s <;> simp [term, h, hNear, f]
    · simp [b22OtherMarkPairWeight, h, term]
  calc
    _ = ∑ xy ∈ I ×ˢ I, b22OtherMarkPhysicalCoefficient n xy.1 xy.2 * K xy := by
      simp only [b22OtherMarkPhysicalValue, sum_product, ite_true, I, K]
    _ = ∑ xy ∈ I ×ˢ I, ∑ p ∈ (A ×ˢ A).filter (fun p => f p = xy),
          b22OtherMarkPairWeight n p.1 p.2 * K (f p) := sum_congr rfl fun xy _ => hPhysical xy
    _ = ∑ p ∈ A ×ˢ A, b22OtherMarkPairWeight n p.1 p.2 * K (f p) :=
      sum_fiberwise_of_maps_to hMaps _
    _ = ∑ p ∈ A ×ˢ A, ∑ rs ∈ G ×ˢ G, term rs.1 rs.2 p.1 p.2 := sum_congr rfl fun p _ => hAtomic p
    _ = ∑ rs ∈ G ×ˢ G, ∑ p ∈ A ×ˢ A, term rs.1 rs.2 p.1 p.2 := sum_comm
    _ = _ := by
      rw [b22NoCrossOtherMarkValue, sum_product]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      by_cases hNear : b22NearMarks n r s
      · simp [term, hNear]
      · rw [ite_eq_right hNear, sum_product]
        change (∑ a ∈ A, ∑ b ∈ A, term r s a b) = b22SeparatedWeightedPhysicalCut n
          (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
          (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n)
        unfold b22SeparatedWeightedPhysicalCut
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        by_cases hCut : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b
        · simp [term, hNear, K, hCut]
        · simp [term, hCut]

theorem b22OtherMarkPhysicalValue_partition (n : ℕ) (P : ℕ → ℕ → Prop) :
    b22OtherMarkPhysicalValue n (fun x y => ¬P x y) + b22OtherMarkPhysicalValue n P =
      b22NoCrossOtherMarkValue n := by
  rw [← b22OtherMarkPhysicalValue_true]
  unfold b22OtherMarkPhysicalValue
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hp : P x y <;> simp [hp]

def b22PhysicalPairsAtTotal (n m : ℕ) (P : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  (((Icc 1 n) ×ˢ Icc 1 n).filter (fun p => P p.1 p.2)).filter (fun p => p.1 + p.2 = m)

theorem b22PhysicalPairsAtTotal_card_le_first {n m : ℕ} {P : ℕ → ℕ → Prop} {I : Finset ℕ}
    (h : ∀ p ∈ b22PhysicalPairsAtTotal n m P, p.1 ∈ I) :
    (b22PhysicalPairsAtTotal n m P).card ≤ I.card := by
  refine card_le_card_of_injOn Prod.fst h ?_
  intro p hp q hq he
  have hp' : p ∈ b22PhysicalPairsAtTotal n m P := hp
  have hq' : q ∈ b22PhysicalPairsAtTotal n m P := hq
  have ht := (mem_filter.mp hp').2
  have hu := (mem_filter.mp hq').2
  exact Prod.ext he (by omega)

theorem b22PhysicalPairsAtTotal_card_le_second {n m : ℕ} {P : ℕ → ℕ → Prop} {I : Finset ℕ}
    (h : ∀ p ∈ b22PhysicalPairsAtTotal n m P, p.2 ∈ I) :
    (b22PhysicalPairsAtTotal n m P).card ≤ I.card := by
  refine card_le_card_of_injOn Prod.snd h ?_
  intro p hp q hq he
  have hp' : p ∈ b22PhysicalPairsAtTotal n m P := hp
  have hq' : q ∈ b22PhysicalPairsAtTotal n m P := hq
  have ht := (mem_filter.mp hp').2
  have hu := (mem_filter.mp hq').2
  exact Prod.ext (by omega) he

theorem b22PhysicalPairsAtTotal_card_le (n m : ℕ) (P : ℕ → ℕ → Prop) :
    (b22PhysicalPairsAtTotal n m P).card ≤ n := by
  simpa [Nat.card_Icc] using b22PhysicalPairsAtTotal_card_le_first (I := Icc 1 n)
    (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)

theorem b22OtherMarkPhysicalValue_eq_sum_totals {n : ℕ} (P : ℕ → ℕ → Prop) (M : Finset ℕ)
    (hM : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, P x y → x + y ∈ M) :
    b22OtherMarkPhysicalValue n P =
      ∑ m ∈ M, (∑ p ∈ b22PhysicalPairsAtTotal n m P, b22OtherMarkPhysicalCoefficient n p.1 p.2) *
        kernel (wideArcs n)ᶜ ((m : ℤ) - n) := by
  let S := ((Icc 1 n) ×ˢ Icc 1 n).filter (fun p : ℕ × ℕ => P p.1 p.2)
  let t (p : ℕ × ℕ) := p.1 + p.2
  let F (p : ℕ × ℕ) := b22OtherMarkPhysicalCoefficient n p.1 p.2 *
    kernel (wideArcs n)ᶜ (((t p : ℕ) : ℤ) - n)
  have hMaps (p : ℕ × ℕ) (hp : p ∈ S) : t p ∈ M := by
    obtain ⟨hxy, hp⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    exact hM p.1 hx p.2 hy hp
  calc
    _ = ∑ p ∈ S, F p := by
      simp only [S, sum_filter, sum_product, F, t, Nat.cast_add, b22OtherMarkPhysicalValue]
    _ = ∑ m ∈ M, ∑ p ∈ S.filter (fun p => t p = m), F p :=
      (sum_fiberwise_of_maps_to hMaps F).symm
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      have h : t p = m := (mem_filter.mp hp).2
      simp only [F, h]

/-- Uniform counting of physical pairs at each total controls any fixed
collection of original offsets. -/
theorem b22OtherMarkPhysicalValue_norm_le_by_total {n B : ℕ} {T : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (P : ℕ → ℕ → Prop) (M : Finset ℕ)
    (hM : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, P x y → x + y ∈ M)
    (hCount : ∀ m ∈ M, (b22PhysicalPairsAtTotal n m P).card ≤ B) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤ (B : ℝ) * (T ^ 8 * logBudget n ^ 2) *
      ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ := by
  rw [b22OtherMarkPhysicalValue_eq_sum_totals P M hM, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∑ p ∈ b22PhysicalPairsAtTotal n m P, ‖b22OtherMarkPhysicalCoefficient n p.1 p.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ b22PhysicalPairsAtTotal n m P, T ^ 8 * logBudget n ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact norm_b22OtherMarkPhysicalCoefficient_le hn hT hDiv (mem_Icc.mp hp1).2 (mem_Icc.mp hp2).2
    _ = ((b22PhysicalPairsAtTotal n m P).card : ℝ) * (T ^ 8 * logBudget n ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount m hm) (by positivity)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22CloseNonzeroTotal (n J m : ℕ) : Prop :=
  m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J

private theorem b22Height_mul_edgeTwo_le {n : ℕ} (hn : 1 ≤ n) :
    (height n : ℝ) * (edgeTwo n : ℝ) ≤
      1024 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  let Q := edgeTwo n
  let L := logBudget n
  let k := Nat.log 2 (n + 2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hQ : (Q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hQ2 : (Q : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hk : (k : ℝ) ≤ 2 * L := by
    have h := log2_nat_le_two_log (show 0 < n + 2 by omega)
    push_cast at h
    dsimp only [k, L, logBudget]
    linarith only [h]
  calc
    _ = 256 * ((Q : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
      unfold height
      dsimp only [Q, k]
      push_cast
      ring
    _ ≤ 256 * ((n : ℝ) ^ (2 / 3 : ℝ) * (2 * L) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hQ2 (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2) (sq_nonneg _)
          (by positivity)) (by norm_num)
    _ = _ := by dsimp only [L]; ring

/-- The close nonzero offsets allow a pointwise bound even when all prime
marks, signed atomic weights and the separation cut are kept. -/
theorem b22OtherMark_closeOffset_finite {n J : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22CloseNonzeroTotal n J (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4096 * (J : ℝ) * (T ^ 8 * logBudget n ^ 4) * (n : ℝ) ^ (2 / 3 : ℝ) := by
  let M := (Icc (n - J) (n + J)).erase n
  let W := T ^ 8 * logBudget n ^ 2
  let Q := edgeTwo n
  let w := b22NormalizedArcWidth n
  have hM (x : ℕ) (_hx : x ∈ Icc 1 n) (y : ℕ) (_hy : y ∈ Icc 1 n) (h : P x y) : x + y ∈ M := by
    obtain ⟨hne, habs⟩ := hP x y h
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hCard : (M.card : ℝ) ≤ 2 * (J : ℝ) := by
    have hCenter : n ∈ Icc (n - J) (n + J) := mem_Icc.mpr ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
    have h : M.card ≤ 2 * J := by
      rw [show M = (Icc (n - J) (n + J)).erase n from rfl, card_erase_of_mem hCenter, Nat.card_Icc]
      omega
    exact_mod_cast h
  have hKernel : (∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) ≤ (2 * (J : ℝ)) * (2 * w * (Q : ℝ)) := by
    have hW : 0 ≤ w := by unfold w b22NormalizedArcWidth; positivity
    calc
      _ ≤ ∑ _ ∈ M, 2 * w * (Q : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hne := (mem_erase.mp hm).1
        exact b22Kernel_norm_le_width_of_ne_zero hn hArc (by omega)
      _ = (M.card : ℝ) * (2 * w * (Q : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  calc
    _ ≤ (n : ℝ) * W * ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM
        (fun m _ => b22PhysicalPairsAtTotal_card_le n m P)
    _ ≤ (n : ℝ) * W * (2 * (J : ℝ) * (2 * w * (Q : ℝ))) :=
      mul_le_mul_of_nonneg_left hKernel (by dsimp only [W]; positivity)
    _ = (4 * (J : ℝ) * W) * ((height n : ℝ) * (Q : ℝ)) := by
      dsimp only [w, b22NormalizedArcWidth]
      field_simp [hn0.ne']
      ring
    _ ≤ (4 * (J : ℝ) * W) * (1024 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (b22Height_mul_edgeTwo_le hn) (by dsimp only [W]; positivity)
    _ = _ := by dsimp only [W]; ring

theorem b22OtherMark_closeOffset_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (2 / 3 + θ + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 4096) (j := 8) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hCut : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ ≤ _ := b22OtherMark_closeOffset_finite hn hT hDiv hArc (hP n)
    _ ≤ 4096 * (n : ℝ) ^ θ * (T ^ 8 * logBudget n ^ 4) * (n : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut (by norm_num)) (by positivity))
        (by positivity)
    _ = _ := by
      have hPow : (n : ℝ) ^ (2 / 3 + θ) = (n : ℝ) ^ θ * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_add hn0, mul_comm]
      rw [hPow]
      ring

theorem b22OtherMark_closeOffset_saving {θ : ℝ} (hθ : θ < 1 / 3) {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y)) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (2 / 3 + θ : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_closeOffset_power hP)

private theorem b22PhysicalPairsAtTotal_card_le_low {n m Y : ℕ} {P : ℕ → ℕ → Prop}
    (hP : ∀ x y, P x y → x ≤ Y ∨ y ≤ Y) :
    (b22PhysicalPairsAtTotal n m P).card ≤ 2 * Y := by
  let F := b22PhysicalPairsAtTotal n m P
  let L := F.filter (fun p => p.1 ≤ Y)
  let R := F.filter (fun p => p.2 ≤ Y)
  have hCover : F ⊆ L ∪ R := by
    intro p hp
    have hp' : P p.1 p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    rcases hP _ _ hp' with h | h
    · exact mem_union_left R (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right L (mem_filter.mpr ⟨hp,h⟩)
  have hL : L.card ≤ Y := by
    have hBound : L.card ≤ (Icc 1 Y).card := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        obtain ⟨hpF, hpY⟩ := mem_filter.mp hp
        have hx := (mem_product.mp (mem_filter.mp (mem_filter.mp hpF).1).1).1
        exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1, hpY⟩
      · intro p hp q hq he
        have ht := (mem_filter.mp (mem_filter.mp (show p ∈ L from hp)).1).2
        have hu := (mem_filter.mp (mem_filter.mp (show q ∈ L from hq)).1).2
        exact Prod.ext he (by omega)
    simpa [Nat.card_Icc] using hBound
  have hR : R.card ≤ Y := by
    have hBound : R.card ≤ (Icc 1 Y).card := by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hpF, hpY⟩ := mem_filter.mp hp
        have hy := (mem_product.mp (mem_filter.mp (mem_filter.mp hpF).1).1).2
        exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1, hpY⟩
      · intro p hp q hq he
        have ht := (mem_filter.mp (mem_filter.mp (show p ∈ R from hp)).1).2
        have hu := (mem_filter.mp (mem_filter.mp (show q ∈ R from hq)).1).2
        exact Prod.ext (by omega) he
    simpa [Nat.card_Icc] using hBound
  exact ((card_le_card hCover).trans (card_union_le L R)).trans (by omega)

theorem b22OtherMark_lowPhysical_finite {n Y : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → x ≤ Y ∨ y ≤ Y) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      6 * (Y : ℝ) * (edgeTwo n : ℝ) * (T ^ 8 * logBudget n ^ 4) := by
  let M := Icc 0 (2 * n)
  have hM (x : ℕ) (hx : x ∈ Icc 1 n) (y : ℕ) (hy : y ∈ Icc 1 n) (_ : P x y) : x + y ∈ M :=
    mem_Icc.mpr ⟨Nat.zero_le _, (Nat.add_le_add (mem_Icc.mp hx).2 (mem_Icc.mp hy).2).trans_eq (by omega)⟩
  calc
    _ ≤ ((2 * Y : ℕ) : ℝ) * (T ^ 8 * logBudget n ^ 2) *
        ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM
        (fun _ _ => b22PhysicalPairsAtTotal_card_le_low hP)
    _ ≤ ((2 * Y : ℕ) : ℝ) * (T ^ 8 * logBudget n ^ 2) * (3 * (edgeTwo n : ℝ) * logBudget n ^ 2) :=
      mul_le_mul_of_nonneg_left (b22KernelAbsoluteMass_le hn hArc) (by positivity)
    _ = _ := by push_cast; ring

theorem b22OtherMark_lowPhysical_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → x ≤ ⌊(n : ℝ) ^ θ⌋₊ ∨ y ≤ ⌊(n : ℝ) ^ θ⌋₊)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (1 / 3 + θ + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 6) (j := 8) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hCut : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hQ : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ _ := b22OtherMark_lowPhysical_finite hn hT hDiv hArc (hP n)
    _ ≤ 6 * (n : ℝ) ^ θ * (n : ℝ) ^ (1 / 3 : ℝ) * (T ^ 8 * logBudget n ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hCut (by norm_num)) hQ (by positivity) (by positivity))
        (by positivity)
    _ = _ := by
      have hPow : (n : ℝ) ^ (1 / 3 + θ) = (n : ℝ) ^ θ * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_add hn0, mul_comm]
      rw [hPow]
      ring

theorem b22OtherMark_lowPhysical_saving {θ : ℝ} (hθ : θ < 2 / 3) {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → x ≤ ⌊(n : ℝ) ^ θ⌋₊ ∨ y ≤ ⌊(n : ℝ) ^ θ⌋₊) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (1 / 3 + θ : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_lowPhysical_power hP)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget)

def b22EndpointTotal (n Y m : ℕ) : Prop := m ≤ Y ∨ 2 * n - Y ≤ m

/-- In an endpoint window there are at most Y+1 physical pairs per total,
and the nonzero offset is comparable to the target. -/
theorem b22OtherMark_endpointTotal_finite {n Y : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hY : 2 * Y ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22EndpointTotal n Y (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4 * ((Y : ℝ) + 1) ^ 2 * (T ^ 9 * logBudget n ^ 2) * ((edgeTwo n : ℝ) / n) := by
  let M := Icc 0 Y ∪ Icc (2 * n - Y) (2 * n)
  let K (m : ℕ) := ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖
  let k (m : ℕ) := ((m : ℤ) - (n : ℤ)).natAbs
  let W := T ^ 8 * logBudget n ^ 2
  let C := 2 * (edgeTwo n : ℝ) * T / n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hT0 := zero_le_one.trans hT
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM (x : ℕ) (hx : x ∈ Icc 1 n) (y : ℕ) (hy : y ∈ Icc 1 n) (h : P x y) : x + y ∈ M := by
    have hxy := Nat.add_le_add (mem_Icc.mp hx).2 (mem_Icc.mp hy).2
    rcases hP x y h with h | h
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.zero_le _, h⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨h, by omega⟩)
  have hCount (m : ℕ) (hm : m ∈ M) : (b22PhysicalPairsAtTotal n m P).card ≤ Y + 1 := by
    rcases mem_union.mp hm with h | h
    · have hMax := (mem_Icc.mp h).2
      refine (b22PhysicalPairsAtTotal_card_le_first (I := Icc 0 Y) (fun p hp => ?_)).trans ?_
      · have hEq := (mem_filter.mp hp).2
        exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      · simp [Nat.card_Icc]
    · have hMin := (mem_Icc.mp h).1
      refine (b22PhysicalPairsAtTotal_card_le_first (I := Icc (n - Y) n) (fun p hp => ?_)).trans ?_
      · have hEq := (mem_filter.mp hp).2
        obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
        have hy' := (mem_Icc.mp hy).2
        exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp hx).2⟩
      · rw [Nat.card_Icc]
        omega
  have hCard : (M.card : ℝ) ≤ 2 * ((Y : ℝ) + 1) := by
    have hNat : M.card ≤ 2 * (Y + 1) := by
      refine (card_union_le (Icc 0 Y) (Icc (2 * n - Y) (2 * n))).trans ?_
      rw [Nat.card_Icc, Nat.card_Icc]
      omega
    exact_mod_cast hNat
  have hOff (m : ℕ) (hm : m ∈ M) : m ≠ n ∧ n ≤ 2 * k m ∧ k m ≤ n := by
    dsimp only [k]
    rcases mem_union.mp hm with h | h
    · have hMax := (mem_Icc.mp h).2
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨hMin, hMax⟩ := mem_Icc.mp h
      exact ⟨by omega, by omega, by omega⟩
  have hEach (m : ℕ) (hm : m ∈ M) : K m ≤ C := by
    obtain ⟨hne, hLo, hHi⟩ := hOff m hm
    have hkR : (0 : ℝ) < k m := by exact_mod_cast (show 0 < k m by omega)
    have hLoR : (n : ℝ) ≤ 2 * (k m : ℝ) := by exact_mod_cast hLo
    have hQ0 : 0 ≤ (edgeTwo n : ℝ) := Nat.cast_nonneg _
    have hStep : (edgeTwo n : ℝ) * T / (k m : ℝ) ≤ C := by
      dsimp only [C]
      apply (div_le_div_iff₀ hkR hn0).2
      calc
        _ ≤ ((edgeTwo n : ℝ) * T) * (2 * (k m : ℝ)) :=
          mul_le_mul_of_nonneg_left hLoR (mul_nonneg hQ0 hT0)
        _ = _ := by ring
    calc
      _ ≤ (edgeTwo n : ℝ) * ((k m).divisors.card : ℝ) / (k m : ℝ) :=
        b22Kernel_norm_le_divisorTail hn hArc (by omega)
      _ ≤ (edgeTwo n : ℝ) * T / (k m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hDiv (k m) hHi) hQ0) hkR.le
      _ ≤ _ := hStep
  have hMass : (∑ m ∈ M, K m) ≤ 2 * ((Y : ℝ) + 1) * C := by
    calc
      _ ≤ ∑ _ ∈ M, C := sum_le_sum hEach
      _ = (M.card : ℝ) * C := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hC
  calc
    _ ≤ ((Y + 1 : ℕ) : ℝ) * W * ∑ m ∈ M, K m :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM hCount
    _ ≤ ((Y + 1 : ℕ) : ℝ) * W * (2 * ((Y : ℝ) + 1) * C) :=
      mul_le_mul_of_nonneg_left hMass (by dsimp only [W]; positivity)
    _ = _ := by dsimp only [W, C]; push_cast; ring

private theorem eventually_twice_floor_rpow_le_self {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ n : ℕ in atTop, 2 * ⌊(n : ℝ) ^ θ⌋₊ ≤ n := by
  have hLarge := ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge] with n hn hLarge
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  change 2 ≤ (n : ℝ) ^ (1 - θ) at hLarge
  have hReal := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hn0.le θ)
  rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one] at hReal
  have hFloor : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  exact_mod_cast (show (2 : ℝ) * (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) by linarith only [hFloor, hReal])

theorem b22OtherMark_endpointTotal_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hP : ∀ n x y, P n x y → b22EndpointTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y))
    (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (2 * θ - 2 / 3 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 16) (j := 9) (k := 2)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint, eventually_twice_floor_rpow_le_self hθ]
    with n hArc hY hn T hT hDiv
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  let Y := ⌊(n : ℝ) ^ θ⌋₊
  have hCut : (Y : ℝ) + 1 ≤ 2 * (n : ℝ) ^ θ := by
    have hFloor : (Y : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
    linarith only [hFloor, Real.one_le_rpow hnR hθ0]
  have hQ : (edgeTwo n : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    have hQ' : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hQ' hn0.le
      _ = (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
  calc
    _ ≤ _ := b22OtherMark_endpointTotal_finite hn hY hT hDiv hArc (hP n)
    _ ≤ 4 * (2 * (n : ℝ) ^ θ) ^ 2 * (T ^ 9 * logBudget n ^ 2) * (n : ℝ) ^ (-(2 / 3) : ℝ) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCut 2)
          (by norm_num)) (by positivity))
        hQ (by positivity) (by positivity)
    _ = _ := by
      have hPow : ((n : ℝ) ^ θ) ^ (2 : ℕ) * (n : ℝ) ^ (-(2 / 3) : ℝ) =
          (n : ℝ) ^ (2 * θ - 2 / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        norm_num
        congr 1
        ring
      rw [← hPow]
      ring

theorem b22OtherMark_endpointTotal_saving {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 5 / 6)
    {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22EndpointTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y)) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (2 * θ - 2 / 3 : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_endpointTotal_power hθ0 (by linarith only [hθ]) hP)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

def b22ClosePhysicalOffsetWindow (n x y : ℕ) : Prop :=
  b22CloseNonzeroTotal n ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ (x + y)

def b22LowPhysicalWindow (n x y : ℕ) : Prop :=
  x ≤ ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ ∨ y ≤ ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊

def b22EndpointPhysicalWindow (n x y : ℕ) : Prop :=
  b22EndpointTotal n ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ (x + y)

def b22OtherMarkInteriorValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (fun x y =>
    ¬b22ClosePhysicalOffsetWindow n x y ∧ ¬b22LowPhysicalWindow n x y ∧ ¬b22EndpointPhysicalWindow n x y)

def b22OtherMarkPhysicalWindowError (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (b22ClosePhysicalOffsetWindow n) +
    b22OtherMarkPhysicalValue n (fun x y => ¬b22ClosePhysicalOffsetWindow n x y ∧ b22LowPhysicalWindow n x y) +
    b22OtherMarkPhysicalValue n (fun x y =>
      ¬b22ClosePhysicalOffsetWindow n x y ∧ ¬b22LowPhysicalWindow n x y ∧ b22EndpointPhysicalWindow n x y)

theorem b22OtherMarkPhysicalWindow_partition (n : ℕ) :
    b22OtherMarkInteriorValue n + b22OtherMarkPhysicalWindowError n = b22NoCrossOtherMarkValue n := by
  rw [← b22OtherMarkPhysicalValue_true]
  unfold b22OtherMarkInteriorValue b22OtherMarkPhysicalWindowError b22OtherMarkPhysicalValue
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hC : b22ClosePhysicalOffsetWindow n x y <;>
    by_cases hL : b22LowPhysicalWindow n x y <;>
    by_cases hE : b22EndpointPhysicalWindow n x y <;> simp [hC, hL, hE]

theorem b22OtherMarkPhysicalWindowError_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22OtherMarkPhysicalWindowError n‖ ≤ C * (n : ℝ) ^ (23 / 24 + ε) := by
  obtain ⟨A, hA, hClose⟩ := b22OtherMark_closeOffset_power (θ := 1 / 4) (P := b22ClosePhysicalOffsetWindow)
    (fun _ _ _ h => h) hε
  obtain ⟨B, hB, hLow⟩ := b22OtherMark_lowPhysical_power (θ := 5 / 8)
    (P := fun n x y => ¬b22ClosePhysicalOffsetWindow n x y ∧ b22LowPhysicalWindow n x y)
    (fun _ _ _ h => h.2) hε
  obtain ⟨D, hD, hEdge⟩ := b22OtherMark_endpointTotal_power (θ := 4 / 5)
    (P := fun n x y => ¬b22ClosePhysicalOffsetWindow n x y ∧ ¬b22LowPhysicalWindow n x y ∧
      b22EndpointPhysicalWindow n x y) (by norm_num) (by norm_num) (fun _ _ _ h => h.2.2) hε
  refine ⟨A + B + D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hClose, hLow, hEdge] with n hn hC hL hE
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let S := (n : ℝ) ^ (23 / 24 + ε)
  have hC' := hC.trans (mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ (2 / 3 + 1 / 4 + ε) ≤ S from
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [])) hA.le)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ (1 / 3 + 5 / 8 + ε) ≤ S from
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [])) hB.le)
  have hE' := hE.trans (mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ (2 * (4 / 5) - 2 / 3 + ε) ≤ S from
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [])) hD.le)
  unfold b22OtherMarkPhysicalWindowError
  calc
    _ ≤ A * S + B * S + D * S :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hC' hL')) hE')
    _ = _ := by rw [add_mul, add_mul]

theorem b22OtherMarkPhysicalWindowError_saving : Saving b22OtherMarkPhysicalWindowError :=
  b22_saving_of_pointwise_power (by norm_num : (23 / 24 : ℝ) < 1)
    (fun _ => b22OtherMarkPhysicalWindowError_power)

/-- The same sparse targets, with the three pointwise physical windows
removed from the exact original signed bilateral remainder. -/
def B22InteriorOffsetsExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22OtherMarkInteriorValue n‖ ≤ e * (n : ℝ)

theorem b22Separated_iff_interiorOffsets_exceptional :
    B22Separated ↔ B22InteriorOffsetsExceptional := by
  rw [b22Separated_iff_otherMarks_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22OtherMarkPhysicalWindowError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22OtherMarkPhysicalWindow_partition n)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22OtherMarkPhysicalWindowError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22OtherMarkPhysicalWindow_partition n]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_interiorOffsets_exceptional (hBalanced : B22Balanced)
    (hRest : B22InteriorOffsetsExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_interiorOffsets_exceptional.mpr hRest)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end
