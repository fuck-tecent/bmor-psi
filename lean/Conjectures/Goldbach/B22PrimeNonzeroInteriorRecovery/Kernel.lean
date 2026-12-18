import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Base
import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Arc
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology
open MeasureTheory

lemma harm {n b : ℕ} (hb : b ≤ n) : ∑ i ∈ Icc 1 b, (1:ℝ) / i ≤ logBudget n := by
  have h := harmonic_le_one_add_log (n+2)
  rw [harmonic_eq_sum_Icc] at h
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (show b ≤ n+2 by omega))
    (fun i _ _ => by positivity)).trans ?_
  simpa [logBudget, one_div] using h

lemma multiples {n b d : ℕ} (hb : b ≤ n) (hd : 0 < d) :
    ∑ q ∈ (Ioc 0 b).filter (d ∣ ·), (d:ℝ) / q ≤ logBudget n := by
  refine le_trans ?_ (harm hb)
  apply sum_le_sum_of_injOn (· / d)
  · intro i hi j hj hij
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * d) hij).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    obtain ⟨hq,hb⟩ := mem_Ioc.mp hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq hdq) hd, (Nat.div_le_self ..).trans hb⟩
  · intro q hq
    have h : (↑(q/d) : ℝ) * d = q := by exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hq).2
    have hd' : (d:ℝ) ≠ 0 := by positivity
    rw [← h, div_mul_eq_div_div_swap, div_self hd']
  · intros; positivity

lemma num_bound (h : ℤ) (hh : h ≠ 0) (q : ℕ) (hq : 0 < q) :
    ‖∑ c ∈ chartNumerators q, phase h ((c:ℝ)/q)‖ ≤
    ∑ d ∈ h.natAbs.divisors, if d ∣ q then (d:ℝ) else 0 := by
  have he : (∑ c ∈ chartNumerators q, phase h ((c:ℝ)/q)) =
      ∑ d ∈ (q.gcd h.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ) := by
    refine Eq.trans ?_ (Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q h hq).symm
    refine sum_congr rfl fun c _ => ?_
    unfold phase
    rw [← mul_div_assoc (h:ℝ), mul_comm (h:ℝ)]
  rw [he, ← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  have hs : (q.gcd h.natAbs).divisors ⊆ h.natAbs.divisors.filter (· ∣ q) := by
    intro d hd
    have he := Nat.dvd_of_mem_divisors hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he.trans (Nat.gcd_dvd_right ..),by omega⟩,
      he.trans (Nat.gcd_dvd_left ..)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun d _ => ?_
  rw [norm_mul, Complex.norm_natCast,Complex.norm_intCast]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)

lemma chart_bound (n q : ℕ) (hq : 0 < q) (h : ℤ) (hh : h ≠ 0) :
    ‖∑ c ∈ chartNumerators q, ∫ β in Set.Icc (-(chartRadius n q)) (chartRadius n q),
      phase h ((c : ℝ)/q+β)‖ ≤
    2 * (height n : ℝ) / n * ∑ d ∈ h.natAbs.divisors, if d ∣ q then (d:ℝ)/q else 0 := by
  have he (x y : ℝ) : phase h (x+y) = phase h x * phase h y := by
    unfold phase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hr : 0 ≤ chartRadius n q := by unfold chartRadius; positivity
  have hi : ‖∫ β in Set.Icc (-(chartRadius n q)) (chartRadius n q), phase h β‖ ≤ 2 * chartRadius n q := by
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) (by simp)
      (fun x _ => by simp [phase,Complex.norm_exp])).trans ?_
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    linarith
  simp_rw [he, integral_const_mul]
  rw [← sum_mul, norm_mul]
  refine (mul_le_mul (num_bound h hh q hq) hi (norm_nonneg _) ((norm_nonneg _).trans
    (num_bound h hh q hq))).trans_eq ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold chartRadius
  split_ifs <;> ring

lemma qbounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ shortUpper n ∧ shortUpper n ≤ n ∧
    (height n:ℝ) ≤ 1024 * (n:ℝ)^(1/3:ℝ) * logBudget n ^ 2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (2:ℝ) ^ Nat.log 2 (n+2) ≤ (n:ℝ)+2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at he
  have hl : (Nat.log 2 (n+2):ℝ) ≤ 2 * logBudget n := by
    unfold logBudget
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n+2))]
  have hq : (shortUpper n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/3)),?_,?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (hq.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/3:ℝ) ≤ 1)))
  · unfold height
    push_cast
    calc
      _ ≤ 256 * (n:ℝ)^(1/3:ℝ) * (2 * logBudget n)^2 := by gcongr
      _ = _ := by ring

def scale (n : ℕ) : ℝ := 2 * (height n : ℝ) / n * logBudget n

lemma scale_nn (n : ℕ) : 0 ≤ scale n := by
  have := lp n
  unfold scale
  positivity

lemma kernel_bound {n : ℕ} (hn : 1 ≤ n) (hs : 2*shortUpper n*height n<n)
    (h : ℤ) (hh : h ≠ 0) : ‖I n h‖ ≤ scale n * T h.natAbs := by
  obtain ⟨hq,hb,_⟩ := qbounds hn
  have hH : height n ≤ n := (Nat.le_mul_of_pos_left _ (show 0 < 2 * shortUpper n by omega)).trans hs.le
  have hc : Continuous (phase h) := by unfold phase; fun_prop
  change ‖kernel (wide n)ᶜ h‖ ≤ _
  rw [kernel_complement h _ (measurableSet_wide n), ite_eq_right hh, zero_sub, norm_neg,
    kernel, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurableSet_wide n)]
  change ‖∫ t in arcDomain n, phase h t‖ ≤ _
  rw [integral_original_arc_charts hn hH hs hc (phase_periodic h)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q hq => chart_bound n q (mem_Ioc.mp hq).1 h hh).trans ?_)
  rw [← mul_sum, sum_comm, scale, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (logBudget _), T, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter]
  exact multiples hb (Nat.pos_of_mem_divisors hd)
end
end GBNZ
