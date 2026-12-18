import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Range
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- 来源单元：RS12.Weights
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

namespace RS12Factorial


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factorialWeights : List (ℕ × ℤ) := [
  (1, 1000000),
  (2, -1000000),
  (3, -1000000),
  (5, -1000000),
  (6, 1000000),
  (7, -1000000),
  (10, 1000000),
  (11, -1000000),
  (13, -1000000),
  (14, 1000000),
  (15, 1000000),
  (18, -1000000),
  (20, -1000000),
  (21, 1000000),
  (22, 1000000),
  (24, -1000000),
  (26, 1000000),
  (30, -2000000),
  (35, 1000000),
  (36, 1000000),
  (39, 205578),
  (40, 794422),
  (42, -2000000),
  (44, -1000000),
  (55, 1000000),
  (63, -1000000),
  (65, 1000000),
  (70, -2000000),
  (78, -205578),
  (84, -277734),
  (88, 483312),
  (90, 1000000),
  (91, 2000000),
  (99, 1000000),
  (104, -794422),
  (105, -2205578),
  (110, -2402378),
  (117, 311110),
  (120, 1091269),
  (126, 3000000),
  (130, -2000000),
  (140, 386522),
  (143, 1613478),
  (154, -219841),
  (156, -574581),
  (165, -1000000),
  (168, 1277734),
  (180, -483312),
  (182, -2000000),
  (195, -394321),
  (198, -1811257),
  (210, 5205578),
  (220, 3402378),
  (231, -2000000),
  (234, -196800),
  (252, -2722266),
  (260, 1000000),
  (264, 516688),
  (273, -2205578),
  (280, 193009),
  (286, -987431),
  (308, 219841),
  (312, 1369003),
  (315, 1205578),
  (330, 2607957),
  (360, -1402378),
  (385, -718645),
  (390, 732601),
  (396, 191622),
  (420, -108788),
  (429, -819056),
  (440, -3277734),
  (455, -2000000),
  (462, 2588360),
  (468, 1000000),
  (495, -75412),
  (504, 487053),
  (520, 1000000),
  (546, 4234004),
  (572, 373953),
  (585, 155368),
  (616, -1466477),
  (630, -4296847),
  (660, -2519652),
  (693, 1000000),
  (728, 1794422),
  (770, 1066094),
  (780, 1236301),
  (792, 619635),
  (819, 894468),
  (840, -2562012),
  (910, 1101056),
  (924, 264640),
  (1001, -3172687),
  (1092, -1939152),
  (1155, 633527),
  (1260, 1502425),
  (1287, 1063371),
  (1320, 929259),
  (1365, 1805477),
  (1386, 45745),
  (1430, 848487),
  (1540, -2707420),
  (1560, -1955096),
  (1638, -523470),
  (1980, 73427),
  (2002, 3207271),
  (2145, -701158),
  (2310, -597013),
  (2520, 218627),
  (2574, 91909),
  (2730, -3063059),
  (2772, -43821),
  (3080, 1167780),
  (3465, 427269),
  (3640, -2616536),
  (3960, -1589734),
  (4095, -298593),
  (4290, -1006349),
  (6006, -1836980),
  (6435, -234346),
  (6552, -434282),
  (8008, 177542),
  (10920, 2466174),
  (12870, -428428),
  (18018, -870478),
  (20020, -587950),
  (27720, -1220010),
  (40040, -1327486),
  (45045, -1373945),
  (72072, -1595971),
  (120120, -1522774),
  (180180, -1088091),
  (360360, -3387801)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def floorNumerator (cs : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (cs.map (fun dw => dw.2 * ((n / dw.1 : ℕ) : ℤ))).sum

end RS12Factorial

end
end

-- 来源单元：RS12.Chebyshev
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section








set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Finset.Ioc_eq_Icc (M N : ℕ) : Finset.Ioc N M = Finset.Icc (N + 1) M := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

namespace Chebyshev
open Real Finsupp Finset
open ArithmeticFunction hiding log


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T.le (x : ℝ) (hx : 1 ≤ x) : T x ≤ x * log x - x + 1 + log x := by
  rw [T, ← insert_right_Ico <| Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne',
    sum_insert right_notMem_Ico]
  have : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) :=
    fun a ha _ _ hab ↦ log_le_log (lt_of_lt_of_le one_pos (by grind)) hab
  have : ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 :=
    calc ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n
        ≤ ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t := this.sum_le_integral_Ico <|
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by simp_all
  have h3 : ∀ t ∈ interior (Set.Ici 1),
      DifferentiableWithinAt ℝ (id * log - id) (interior (Set.Ici 1)) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    exact ((differentiableAt_id.mul (Real.differentiableAt_log (by linarith))).sub
      differentiableAt_id).differentiableWithinAt
  have h4 : ∀ t ∈ interior (Set.Ici 1), 0 ≤ deriv (fun t ↦ t * log t - t) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    have : DifferentiableAt ℝ (fun t ↦ t * log t) t := by fun_prop ( disch := positivity )
    have hderiv : deriv (fun t ↦ t * log t - t) t = log t := by
      simp [show (fun t ↦ t * log t - t) = (fun t ↦ t * log t) - id by rfl,
        deriv_sub this differentiableAt_id, deriv_mul_log (by linarith)]
    exact hderiv ▸ log_nonneg (le_of_lt ht)
  have h5 : ContinuousOn (fun t ↦ t * log t - t) (Set.Ici 1) := by fun_prop
  have h2 : MonotoneOn (fun t ↦ t * log t - t) (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) h5 h3 h4
  have : (⌊x⌋₊ : ℝ) * log ⌊x⌋₊ - ⌊x⌋₊ ≤ x * log x - x := by
    exact h2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr hx) <| Nat.floor_le (by grind)
  linarith [log_le_log (by positivity) <| Nat.floor_le (by linarith)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T.ge (x : ℝ) (hx : 1 ≤ x) : T x ≥ x * log x - x + 1 - log x := by
  have hone_le_floor : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  simp only [T, ← insert_right_Ico hone_le_floor, sum_insert right_notMem_Ico]
  have mono_log : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) := fun a ha _ _ hab ↦
    log_le_log (lt_of_lt_of_le one_pos (by simpa using ha.1)) hab
  have h1 : ∀ n ≥ 1, ∑ i ∈ Ico 1 n, log (i + 1 : ℕ) = log n + ∑ i ∈ Ico 1 n, log i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => grind [Nat.Ico_succ_right_eq_insert_Ico]
  have sum_shift : ∑ i ∈ Ico 1 ⌊x⌋₊, log (i + 1 : ℕ) = log ⌊x⌋₊ + ∑ i ∈ Ico 1 ⌊x⌋₊, log i := by
    exact h1 ⌊x⌋₊ hone_le_floor
  have int_le_T : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t ≤ log ⌊x⌋₊ + ∑ n ∈ Ico 1 ⌊x⌋₊, log n := by
    linarith [mono_log.integral_le_sum_Ico hone_le_floor]
  have int_eq : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h2 : ∫ t in (⌊x⌋₊ : ℝ)..x, log t ≤ (x - ⌊x⌋₊) * log x := by
    calc ∫ t in (⌊x⌋₊ : ℝ)..x, log t
      ≤ ∫ _ in (⌊x⌋₊ : ℝ)..x, log x :=
          (intervalIntegral.integral_mono_on (Nat.floor_le <| by linarith)
            intervalIntegral.intervalIntegrable_log'
            intervalIntegrable_const fun t ht ↦
                log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2)
      _ = (x - ⌊x⌋₊) * log x := by simp
  have target_le_int : x * log x - x + 1 - log x ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by
    calc x * log x - x + 1 - log x
        ≤ (x * log x - x + 1) - (x - ⌊x⌋₊) * log x := by
            nlinarith [log_nonneg hx, Nat.lt_floor_add_one x]
      _ ≤ (x * log x - x + 1) - ∫ t in (⌊x⌋₊ : ℝ)..x, log t := by grind
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by grind [integral_log]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T.eq_sum_Lambda (x : ℝ) : T x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * ⌊x / n⌋₊ := by
  unfold T
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta]
  rw [← Ioc_eq_Icc, sum_Ioc_mul_zeta_eq_sum]
  simp [Nat.floor_div_natCast]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def E (ν : ℕ →₀ ℝ) (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * ⌊ x / m ⌋₊)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T.weighted_eq_sum (ν : ℕ →₀ ℝ) (x : ℝ) :
    ν.sum (fun m w ↦ w * T (x/m)) = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * E ν (x/n) := by
  simp_rw [T.eq_sum_Lambda, E, Finsupp.mul_sum]
  rw [← sum_finsetSum_comm]
  apply Finsupp.sum_congr fun y hy ↦ ?_
  rw [Finset.mul_sum]
  by_cases hy : y = 0
  · simp [hy]
  have one_le_y : 1 ≤ (y : ℝ) := by grind [Nat.one_le_cast]
  by_cases hx : x < 1
  · simp [hx, show x / y < 1 from div_lt_one (by linarith)|>.mpr (by linarith)]
  apply sum_subset_zero_on_sdiff
  · apply Icc_subset_Icc_right
    gcongr
    exact div_le_self (by linarith) one_le_y
  · intro t ht
    simp only [mem_sdiff, mem_Icc, not_and, not_le] at ht
    simp only [mul_eq_zero, Nat.cast_eq_zero, Nat.floor_eq_zero]
    right
    right
    apply div_lt_one (by linarith)|>.mpr
    have := ht.2 ht.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · grind

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def e (x : ℝ) : ℝ :=
  (T x - (x * log x - x + 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma U_bound.lemma_2 (x : ℝ) (hx : 1 ≤ x) : |e x| ≤ log x := by
  rw [abs_le]
  unfold e
  constructor <;> linarith [T.ge x hx, T.le x hx]

end Chebyshev

end
end

-- 来源单元：RS12.Factorial
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Real Finsupp Finset Chebyshev
open ArithmeticFunction hiding log
namespace RS12Factorial


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_diff_le_weighted {w : ℕ →₀ ℝ} {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x)
    (hpos : ∀ y ≥ 0, 0 ≤ Chebyshev.E w y)
    (hfirst : ∀ y ∈ Set.Ico 1 a, 1 ≤ Chebyshev.E w y) :
    ψ x - ψ (x / a) ≤ w.sum (fun m b ↦ b * Chebyshev.T (x / m)) := by
  unfold Chebyshev.psi
  rw [Chebyshev.T.weighted_eq_sum, ← Ioc_eq_Icc]
  have hsub : Ioc 0 ⌊x / a⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := by
    apply Ioc_subset_Ioc_right
    gcongr
    exact div_le_self hx.le ha
  rw [← sum_sdiff_eq_sub hsub, ← sum_sdiff hsub]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_)
    (sum_nonneg fun n hn ↦
        mul_nonneg vonMangoldt_nonneg (hpos _ (div_nonneg hx.le (by positivity))))
  have hn' := hn
  simp only [Finset.mem_sdiff, Finset.mem_Ioc, not_and, not_le] at hn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn'.1.1
  have hnle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn'.1.2
  have hsmall : x / a < n := (Nat.floor_lt (div_nonneg hx.le (by linarith))).mp (hn'.2 hn'.1.1)
  have he := hfirst (x / n) ⟨(one_le_div hnpos).mpr hnle,
    (div_lt_iff₀ hnpos).mpr (by nlinarith [(div_lt_iff₀ (by linarith : 0 < a)).mp hsmall])⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (vonMangoldt_nonneg (n := n))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T_small_error {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    |Chebyshev.T y - (y * log y - y + 1)| ≤ 1 := by
  have ht : Chebyshev.T y = 0 := by
    by_cases heq : y = 1
    · simp [heq, Chebyshev.T]
    · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_le_of_ne hy1 heq)
      simp [Chebyshev.T, hfl]
  rw [ht, zero_sub, abs_neg, abs_le]
  have hl : log y ≤ 0 := Real.log_nonpos hy.le hy1
  have hm : y * log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.le hl
  have hg : 0 ≤ y * log y - y + 1 := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at hi
    have hh := mul_le_mul_of_nonneg_left hi hy.le
    rw [mul_sub, mul_inv_cancel₀ hy.ne', mul_one] at hh
    nlinarith
  constructor <;> linarith

end RS12Factorial

end
end

-- 来源单元：RS12.Period
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Real Finsupp Finset Chebyshev
namespace RS12Factorial


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def realWeights (cs : List (ℕ × ℤ)) : ℕ →₀ ℝ :=
  (cs.map (fun dw => Finsupp.single dw.1 ((dw.2 : ℝ) / 1000000))).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem realWeights_sum (cs : List (ℕ × ℤ)) (f : ℕ → ℝ) :
    (realWeights cs).sum (fun m b => b * f m) =
      (cs.map (fun dw => ((dw.2 : ℝ) / 1000000) * f dw.1)).sum := by
  induction cs with
  | nil => simp [realWeights]
  | cons dw cs ih =>
    simp only [realWeights, List.map_cons, List.sum_cons] at *
    rw [Finsupp.sum_add_index (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem E_realWeights (cs : List (ℕ × ℤ)) (y : ℝ) :
    Chebyshev.E (realWeights cs) y = (floorNumerator cs ⌊y⌋₊ : ℝ) / 1000000 := by
  rw [Chebyshev.E, realWeights_sum]
  induction cs with
  | nil => simp [floorNumerator]
  | cons dw cs ih =>
    simp only [List.map_cons, List.sum_cons, floorNumerator, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] at *
    rw [← Nat.floor_div_natCast, ih]
    ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem floorNumerator_add_period (cs : List (ℕ × ℤ)) {P : ℕ}
    (hd : ∀ dw ∈ cs, dw.1 ∣ P) (n : ℕ) :
    floorNumerator cs (n + P) = floorNumerator cs n + floorNumerator cs P := by
  induction cs with
  | nil => simp [floorNumerator]
  | cons dw cs ih =>
    have hdiv := hd dw (by simp)
    have hrest : ∀ dw ∈ cs, dw.1 ∣ P := fun dw h => hd dw (by simp [h])
    simp only [floorNumerator, List.map_cons, List.sum_cons] at *
    rw [Nat.add_div_of_dvd_left hdiv, Nat.cast_add, mul_add, ih hrest]
    ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floorNumerator_mod_period (cs : List (ℕ × ℤ)) {P : ℕ} (hP : 0 < P)
    (hd : ∀ dw ∈ cs, dw.1 ∣ P) (hb : floorNumerator cs P = 0) (n : ℕ) :
    floorNumerator cs n = floorNumerator cs (n % P) := by
  have hp (m q : ℕ) : floorNumerator cs (m + q * P) = floorNumerator cs m := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, floorNumerator_add_period cs hd, hb, add_zero, ih]
  have hn : n % P + (n / P) * P = n := by simpa only [Nat.mul_comm] using Nat.mod_add_div n P
  calc
    floorNumerator cs n = floorNumerator cs (n % P + (n / P) * P) := congrArg _ hn.symm
    _ = floorNumerator cs (n % P) := hp _ _


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkFloorBlock (cs : List (ℕ × ℤ)) (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    decide ((if 0 < start ∧ start < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator cs start) &&
      checkFloorBlock cs (start + 1) count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checkFactorialPeriod : Bool :=
  (List.range 3003).all (fun k => checkFloorBlock factorialWeights (120 * k) 120)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkFloorBlock_sound {cs : List (ℕ × ℤ)} {start count : ℕ}
    (hc : checkFloorBlock cs start count = true) {n : ℕ}
    (hlo : start ≤ n) (hhi : n < start + count) :
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator cs n := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [checkFloorBlock, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hn : n = start
    · simpa [hn] using hc.1
    · exact ih hc.2 (by omega) (by omega)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_checked_sound (hc : checkFactorialPeriod = true) {n : ℕ}
    (hn : n < 360360) :
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator factorialWeights n := by
  have hk : n / 120 ∈ List.range 3003 := by simp only [List.mem_range]; omega
  have hb := (List.all_eq_true.mp hc) (n / 120) hk
  exact checkFloorBlock_sound hb (by omega) (by omega)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floorBlock_join {cs : List (ℕ × ℤ)} {lo mid hi : ℕ}
    (hl : ∀ n, lo ≤ n → n < mid →
      (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator cs n)
    (hr : ∀ n, mid ≤ n → n < hi →
      (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator cs n) :
    ∀ n, lo ≤ n → n < hi →
      (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator cs n := by
  intro n hn hhi
  by_cases hm : n < mid
  · exact hl n hn hm
  · exact hr n (by omega) hhi

end RS12Factorial

end
end

-- 来源单元：RS12.FixedCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

namespace RS12Factorial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def positiveFixed (n : ℕ) : ℕ :=
  Nat.add (Nat.mul 1000000 (Nat.div n 1))
    (Nat.add (Nat.mul 1000000 (Nat.div n 6))
    (Nat.add (Nat.mul 1000000 (Nat.div n 10))
    (Nat.add (Nat.mul 1000000 (Nat.div n 14))
    (Nat.add (Nat.mul 1000000 (Nat.div n 15))
    (Nat.add (Nat.mul 1000000 (Nat.div n 21))
    (Nat.add (Nat.mul 1000000 (Nat.div n 22))
    (Nat.add (Nat.mul 1000000 (Nat.div n 26))
    (Nat.add (Nat.mul 1000000 (Nat.div n 35))
    (Nat.add (Nat.mul 1000000 (Nat.div n 36))
    (Nat.add (Nat.mul 205578 (Nat.div n 39))
    (Nat.add (Nat.mul 794422 (Nat.div n 40))
    (Nat.add (Nat.mul 1000000 (Nat.div n 55))
    (Nat.add (Nat.mul 1000000 (Nat.div n 65))
    (Nat.add (Nat.mul 483312 (Nat.div n 88))
    (Nat.add (Nat.mul 1000000 (Nat.div n 90))
    (Nat.add (Nat.mul 2000000 (Nat.div n 91))
    (Nat.add (Nat.mul 1000000 (Nat.div n 99))
    (Nat.add (Nat.mul 311110 (Nat.div n 117))
    (Nat.add (Nat.mul 1091269 (Nat.div n 120))
    (Nat.add (Nat.mul 3000000 (Nat.div n 126))
    (Nat.add (Nat.mul 386522 (Nat.div n 140))
    (Nat.add (Nat.mul 1613478 (Nat.div n 143))
    (Nat.add (Nat.mul 1277734 (Nat.div n 168))
    (Nat.add (Nat.mul 5205578 (Nat.div n 210))
    (Nat.add (Nat.mul 3402378 (Nat.div n 220))
    (Nat.add (Nat.mul 1000000 (Nat.div n 260))
    (Nat.add (Nat.mul 516688 (Nat.div n 264))
    (Nat.add (Nat.mul 193009 (Nat.div n 280))
    (Nat.add (Nat.mul 219841 (Nat.div n 308))
    (Nat.add (Nat.mul 1369003 (Nat.div n 312))
    (Nat.add (Nat.mul 1205578 (Nat.div n 315))
    (Nat.add (Nat.mul 2607957 (Nat.div n 330))
    (Nat.add (Nat.mul 732601 (Nat.div n 390))
    (Nat.add (Nat.mul 191622 (Nat.div n 396))
    (Nat.add (Nat.mul 2588360 (Nat.div n 462))
    (Nat.add (Nat.mul 1000000 (Nat.div n 468))
    (Nat.add (Nat.mul 487053 (Nat.div n 504))
    (Nat.add (Nat.mul 1000000 (Nat.div n 520))
    (Nat.add (Nat.mul 4234004 (Nat.div n 546))
    (Nat.add (Nat.mul 373953 (Nat.div n 572))
    (Nat.add (Nat.mul 155368 (Nat.div n 585))
    (Nat.add (Nat.mul 1000000 (Nat.div n 693))
    (Nat.add (Nat.mul 1794422 (Nat.div n 728))
    (Nat.add (Nat.mul 1066094 (Nat.div n 770))
    (Nat.add (Nat.mul 1236301 (Nat.div n 780))
    (Nat.add (Nat.mul 619635 (Nat.div n 792))
    (Nat.add (Nat.mul 894468 (Nat.div n 819))
    (Nat.add (Nat.mul 1101056 (Nat.div n 910))
    (Nat.add (Nat.mul 264640 (Nat.div n 924))
    (Nat.add (Nat.mul 633527 (Nat.div n 1155))
    (Nat.add (Nat.mul 1502425 (Nat.div n 1260))
    (Nat.add (Nat.mul 1063371 (Nat.div n 1287))
    (Nat.add (Nat.mul 929259 (Nat.div n 1320))
    (Nat.add (Nat.mul 1805477 (Nat.div n 1365))
    (Nat.add (Nat.mul 45745 (Nat.div n 1386))
    (Nat.add (Nat.mul 848487 (Nat.div n 1430))
    (Nat.add (Nat.mul 73427 (Nat.div n 1980))
    (Nat.add (Nat.mul 3207271 (Nat.div n 2002))
    (Nat.add (Nat.mul 218627 (Nat.div n 2520))
    (Nat.add (Nat.mul 91909 (Nat.div n 2574))
    (Nat.add (Nat.mul 1167780 (Nat.div n 3080))
    (Nat.add (Nat.mul 427269 (Nat.div n 3465))
    (Nat.add (Nat.mul 177542 (Nat.div n 8008)) (Nat.mul 2466174 (Nat.div n 10920
    )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def negativeFixed (n : ℕ) : ℕ :=
  Nat.add (Nat.mul 1000000 (Nat.div n 2))
    (Nat.add (Nat.mul 1000000 (Nat.div n 3))
    (Nat.add (Nat.mul 1000000 (Nat.div n 5))
    (Nat.add (Nat.mul 1000000 (Nat.div n 7))
    (Nat.add (Nat.mul 1000000 (Nat.div n 11))
    (Nat.add (Nat.mul 1000000 (Nat.div n 13))
    (Nat.add (Nat.mul 1000000 (Nat.div n 18))
    (Nat.add (Nat.mul 1000000 (Nat.div n 20))
    (Nat.add (Nat.mul 1000000 (Nat.div n 24))
    (Nat.add (Nat.mul 2000000 (Nat.div n 30))
    (Nat.add (Nat.mul 2000000 (Nat.div n 42))
    (Nat.add (Nat.mul 1000000 (Nat.div n 44))
    (Nat.add (Nat.mul 1000000 (Nat.div n 63))
    (Nat.add (Nat.mul 2000000 (Nat.div n 70))
    (Nat.add (Nat.mul 205578 (Nat.div n 78))
    (Nat.add (Nat.mul 277734 (Nat.div n 84))
    (Nat.add (Nat.mul 794422 (Nat.div n 104))
    (Nat.add (Nat.mul 2205578 (Nat.div n 105))
    (Nat.add (Nat.mul 2402378 (Nat.div n 110))
    (Nat.add (Nat.mul 2000000 (Nat.div n 130))
    (Nat.add (Nat.mul 219841 (Nat.div n 154))
    (Nat.add (Nat.mul 574581 (Nat.div n 156))
    (Nat.add (Nat.mul 1000000 (Nat.div n 165))
    (Nat.add (Nat.mul 483312 (Nat.div n 180))
    (Nat.add (Nat.mul 2000000 (Nat.div n 182))
    (Nat.add (Nat.mul 394321 (Nat.div n 195))
    (Nat.add (Nat.mul 1811257 (Nat.div n 198))
    (Nat.add (Nat.mul 2000000 (Nat.div n 231))
    (Nat.add (Nat.mul 196800 (Nat.div n 234))
    (Nat.add (Nat.mul 2722266 (Nat.div n 252))
    (Nat.add (Nat.mul 2205578 (Nat.div n 273))
    (Nat.add (Nat.mul 987431 (Nat.div n 286))
    (Nat.add (Nat.mul 1402378 (Nat.div n 360))
    (Nat.add (Nat.mul 718645 (Nat.div n 385))
    (Nat.add (Nat.mul 108788 (Nat.div n 420))
    (Nat.add (Nat.mul 819056 (Nat.div n 429))
    (Nat.add (Nat.mul 3277734 (Nat.div n 440))
    (Nat.add (Nat.mul 2000000 (Nat.div n 455))
    (Nat.add (Nat.mul 75412 (Nat.div n 495))
    (Nat.add (Nat.mul 1466477 (Nat.div n 616))
    (Nat.add (Nat.mul 4296847 (Nat.div n 630))
    (Nat.add (Nat.mul 2519652 (Nat.div n 660))
    (Nat.add (Nat.mul 2562012 (Nat.div n 840))
    (Nat.add (Nat.mul 3172687 (Nat.div n 1001))
    (Nat.add (Nat.mul 1939152 (Nat.div n 1092))
    (Nat.add (Nat.mul 2707420 (Nat.div n 1540))
    (Nat.add (Nat.mul 1955096 (Nat.div n 1560))
    (Nat.add (Nat.mul 523470 (Nat.div n 1638))
    (Nat.add (Nat.mul 701158 (Nat.div n 2145))
    (Nat.add (Nat.mul 597013 (Nat.div n 2310))
    (Nat.add (Nat.mul 3063059 (Nat.div n 2730))
    (Nat.add (Nat.mul 43821 (Nat.div n 2772))
    (Nat.add (Nat.mul 2616536 (Nat.div n 3640))
    (Nat.add (Nat.mul 1589734 (Nat.div n 3960))
    (Nat.add (Nat.mul 298593 (Nat.div n 4095))
    (Nat.add (Nat.mul 1006349 (Nat.div n 4290))
    (Nat.add (Nat.mul 1836980 (Nat.div n 6006))
    (Nat.add (Nat.mul 234346 (Nat.div n 6435))
    (Nat.add (Nat.mul 434282 (Nat.div n 6552))
    (Nat.add (Nat.mul 428428 (Nat.div n 12870))
    (Nat.add (Nat.mul 870478 (Nat.div n 18018))
    (Nat.add (Nat.mul 587950 (Nat.div n 20020))
    (Nat.add (Nat.mul 1220010 (Nat.div n 27720))
    (Nat.add (Nat.mul 1327486 (Nat.div n 40040))
    (Nat.add (Nat.mul 1373945 (Nat.div n 45045))
    (Nat.add (Nat.mul 1595971 (Nat.div n 72072))
    (Nat.add (Nat.mul 1522774 (Nat.div n 120120))
    (Nat.add (Nat.mul 1088091 (Nat.div n 180180)) (Nat.mul 3387801 (Nat.div n 360360
    )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkFixedBlock (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    Nat.ble (Nat.add (negativeFixed start)
      (if 0 < start ∧ start < 60 then 1000000 else 0)) (positiveFixed start) &&
      checkFixedBlock (start + 1) count




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cast_nat_add (a b : ℕ) : ((Nat.add a b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) :=
  Nat.cast_add a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cast_nat_mul (a b : ℕ) : ((Nat.mul a b : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) :=
  Nat.cast_mul a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def positiveParts : List (ℕ × ℤ) → ℕ → ℕ
  | [], _ => 0
  | (d, .ofNat b) :: cs, n => Nat.add (Nat.mul b (Nat.div n d)) (positiveParts cs n)
  | (_, .negSucc _) :: cs, n => positiveParts cs n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def negativeParts : List (ℕ × ℤ) → ℕ → ℕ
  | [], _ => 0
  | (_, .ofNat _) :: cs, n => negativeParts cs n
  | (d, .negSucc b) :: cs, n => Nat.add (Nat.mul (b + 1) (Nat.div n d)) (negativeParts cs n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parts_floor_eq (cs : List (ℕ × ℤ)) (n : ℕ) :
    floorNumerator cs n = (positiveParts cs n : ℤ) - (negativeParts cs n : ℤ) := by
  induction cs with
  | nil => simp [floorNumerator, positiveParts, negativeParts]
  | cons dw cs ih =>
    rcases dw with ⟨d, b⟩
    cases b with
    | ofNat b =>
      simp only [floorNumerator, List.map_cons, List.sum_cons,
        positiveParts, negativeParts, cast_nat_add, cast_nat_mul] at *
      rw [ih]
      change (b : ℤ) * (↑(n / d) : ℤ) + ((positiveParts cs n : ℤ) - (negativeParts cs n : ℤ)) =
        (b : ℤ) * (↑(n / d) : ℤ) + (positiveParts cs n : ℤ) - (negativeParts cs n : ℤ)
      ring
    | negSucc b =>
      simp only [floorNumerator, List.map_cons, List.sum_cons,
        positiveParts, negativeParts, cast_nat_add, cast_nat_mul] at *
      rw [ih]
      change (-(b + 1 : ℤ)) * (↑(n / d) : ℤ) +
          ((positiveParts cs n : ℤ) - (negativeParts cs n : ℤ)) =
        (positiveParts cs n : ℤ) - (((b + 1 : ℕ) : ℤ) * (↑(n / d) : ℤ) + (negativeParts cs n : ℤ))
      push_cast
      ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fixed_floor_eq (n : ℕ) :
    floorNumerator factorialWeights n = (positiveFixed n : ℤ) - (negativeFixed n : ℤ) := by
  have hp : positiveParts factorialWeights n = positiveFixed n := by rfl
  have hn : negativeParts factorialWeights n = negativeFixed n := by rfl
  rw [← hp, ← hn]
  exact parts_floor_eq _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFixedBlock_sound {start count : ℕ}
    (hc : checkFixedBlock start count = true) {n : ℕ}
    (hlo : start ≤ n) (hhi : n < start + count) :
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤ floorNumerator factorialWeights n := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [checkFixedBlock, Bool.and_eq_true, Nat.ble_eq] at hc
    by_cases hn : n = start
    · subst n
      rw [fixed_floor_eq]
      have h := hc.1
      split_ifs at h ⊢ <;>
        have hh := Int.ofNat_le.mpr h
        <;> norm_num only [cast_nat_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] at hh
        <;> linarith
    · exact ih hc.2 (by omega) (by omega)

end RS12Factorial

end
end

