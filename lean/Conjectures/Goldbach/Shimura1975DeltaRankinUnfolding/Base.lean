import Mathlib
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

noncomputable section
namespace DeltaRankin
open MeasureTheory Complex UpperHalfPlane MordellHecke MordellReduction Finset
open scoped UpperHalfPlane

lemma aeq (n : ℕ) (h : 0 < n) : a n = tau n := by
  rw [tau_eq_frozen n h]
  exact (GoldbachMomentShadow.frozenTauFourier n).symm

@[simp] lemma a0 : a 0 = 0 := by
  unfold a
  rw [← GoldbachMomentShadow.frozenTauFourier]
  simp

@[simp] lemma a1 : a 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one

lemma sq (n : ℕ) : (↑(‖a n‖ ^ 2) : ℂ) = a n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [aeq _ (by omega), Complex.norm_intCast, sq_abs]
    push_cast
    rfl

lemma av (m n : ℕ) (hc : m.Coprime n) : a (m*n) = a m * a n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have h : tau (m*n) = tau m * tau n :=
    Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity m n (by omega) (by omega) hc
  rw [aeq _ (by positivity), aeq _ (by omega), aeq _ (by omega), h, Int.cast_mul]

lemma summ (t : ℝ) (ht : 12 < t) : Summable fun n : ℕ => ‖a n‖ ^ 2 / (n : ℝ) ^ t := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    (k := 12) CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  change ∀ M : ℕ, ∑ n ∈ range M, ‖a n‖ ^ 2 ≤ C * (M : ℝ)^12 at hC
  let q : ℝ := 2^12 / (2:ℝ)^t
  have hq : q < 1 := by
    rw [show q = _ from rfl, div_lt_one (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) ht
  have hq0 : 0 ≤ q := by unfold q; positivity
  let f (n : ℕ) := ‖a n‖ ^ 2 / (n : ℝ)^t
  have hf (n) : 0 ≤ f n := by unfold f; positivity
  have hc0 : 0 ≤ C := by simpa using (sum_nonneg (fun _ _ => sq_nonneg _)).trans (hC 1)
  have aux (k : ℕ) : ∑ n ∈ range (2^k), f n ≤ C * 2^12 * ∑ i ∈ range k, q^i := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [sum_range_succ, mul_add]
      have hk : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← sum_range_add_sum_Ico f hk]
      refine add_le_add ih ?_
      calc
        _ ≤ ∑ n ∈ Ico (2^k) (2^(k+1)), ‖a n‖ ^ 2 / ((2:ℝ)^k)^t := by
          refine sum_le_sum fun n hn => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          exact_mod_cast (mem_Ico.mp hn).1
        _ ≤ C * ((2^(k+1) : ℕ) : ℝ)^12 / ((2:ℝ)^k)^t := by
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
            (fun i _ _ => sq_nonneg _)).trans (hC _)
        _ = _ := by
          push_cast
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), mul_comm (k:ℝ),
            Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
          unfold q
          rw [div_pow, pow_succ (2:ℝ) k, mul_pow, ← pow_mul, mul_comm k 12, pow_mul]
          ring
  refine summable_of_sum_range_le hf (c := C * 2^12 * ∑' i : ℕ, q^i) fun n => ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n := n)).le)
    (fun i _ _ => hf i)).trans ((aux n).trans ?_)
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hq0 hq).sum_le_tsum _
    (fun i _ => pow_nonneg hq0 i)) (by positivity)

def coef (s : ℂ) (n : ℕ) := a n ^ 2 / (n : ℂ) ^ (s + 11)
def series (s : ℂ) := ∑' n, coef s n
lemma csum {s : ℂ} (hs : 1 < s.re) : Summable (coef s) := by
  apply Summable.of_norm
  refine (summ (s+11).re (by simp; linarith)).congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn,coef]
  rw [coef,norm_div,norm_pow,norm_natCast_cpow_of_pos (by omega)]

def delta (z : ℂ) := ∑' n : ℕ, (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
lemma delta_eq (z : ℍ) : delta z = ModularForm.discriminant z := by
  have h := (hasSum_nat_add_iff' 1).mpr (atD z z.im_pos)
  simp only [sum_range_one, a0, zero_mul, sub_zero, D, ofComplex_apply] at h
  unfold delta
  refine HasSum.tsum_eq (h.congr_fun fun n => ?_)
  rw [aeq _ (by omega), Function.Periodic.qParam, ← Complex.exp_nat_mul]
  push_cast
  ring_nf
