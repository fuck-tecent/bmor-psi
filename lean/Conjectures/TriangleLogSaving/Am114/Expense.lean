import Conjectures.TriangleLogSaving.Am114.AmpBound
namespace MEdge
open Finset Real PairBudget
noncomputable section

def pairs (x : ℝ) := ((band x) ×ˢ (band x)).filter (fun p => p.1 < p.2)
def gap (p : ℕ × ℕ) := log p.2 - log p.1
def qwt (x : ℝ) (p : ℕ × ℕ) := coeff x p.1 * coeff x p.2
def bump (T d : ℝ) := min T (1/(T*d^2))
def expense (x T : ℝ) := ∑ p ∈ pairs x, qwt x p * bump T (gap p)

theorem pair_mem {x : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairs x) :
    p.1 ∈ band x ∧ p.2 ∈ band x ∧ p.1 < p.2 := by
  simpa only [pairs,mem_filter,mem_product,and_assoc] using hp

theorem gap_pos {x : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairs x) : 0 < gap p := by
  have hh := pair_mem hp
  exact sub_pos.mpr (Real.log_lt_log (by exact_mod_cast (mem_Icc.mp hh.1).1)
    (by exact_mod_cast hh.2.2))

theorem qwt_nn (x : ℝ) (p : ℕ × ℕ) : 0 ≤ qwt x p :=
  mul_nonneg (coeff_nonneg x _) (coeff_nonneg x _)

theorem exp_small {x T : ℝ} (hx : 1 ≤ x) (ht : T ≤ 6) :
    expense x T ≤ 6*144^2*x := by
  have hq : (∑ p ∈ pairs x, qwt x p) ≤ (144*Real.sqrt x)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg
      (show pairs x ⊆ (band x) ×ˢ (band x) from filter_subset _ _)
      (fun p _ _ => qwt_nn x p)).trans
    rw [sum_product]
    simp only [qwt,←sum_mul_sum]
    rw [←sq]
    exact pow_le_pow_left₀ (sum_nonneg (fun n _ => coeff_nonneg x n)) (coeff_mass hx) _
  apply (sum_le_sum (s:=pairs x) (fun p _ =>
    mul_le_mul_of_nonneg_left ((min_le_left T (1/(T*(gap p)^2))).trans ht)
      (qwt_nn x p))).trans
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right hq (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ x)]
  ring

theorem bump_far {T d : ℝ} (hT : 0 < T) (h : 2*Real.pi < T*d) :
    bump T d ≤ bump (T/2) d/2 := by
  have hh : 2 < T*d := by linarith [Real.pi_gt_three]
  have hd : 0 < d := pos_of_mul_pos_right (by linarith : 0 < T*d) hT.le
  have he : 1/(T/2*d^2) ≤ T/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show 2^2 ≤ (T*d)^2 by gcongr]
  rw [bump,bump,min_eq_right he]
  apply (min_le_right _ _).trans_eq
  ring

theorem exp_term {x T : ℝ} (ht : 0 < T) (hx : 0 < x)
    (p : ℕ × ℕ) (hp : p ∈ pairs x) :
    qwt x p*bump T (gap p) ≤
      T/x*bWeight x T p + qwt x p*bump (T/2) (gap p)/2 := by
  classical
  obtain ⟨hn,hm,hnm⟩ := pair_mem hp
  by_cases h : closePair T p
  · have hq : qwt x p*x ≤ aWeight x p.1 * aWeight x p.2 := by
      conv_lhs => arg 2; rw [←Real.sq_sqrt hx.le,sq]
      rw [qwt,mul_mul_mul_comm]
      exact mul_le_mul (coeff_amp hx hn) (coeff_amp hx hm)
        (mul_nonneg (coeff_nonneg x _) (by positivity)) (amp_nn hx.le _)
    have hqt : qwt x p*T ≤ T/x*bWeight x T p := by
      simp only [bWeight,h,ite_true]
      rw [div_mul_eq_mul_div,le_div_iff₀ hx,mul_right_comm,mul_comm _ T]
      exact mul_le_mul_of_nonneg_left hq ht.le
    refine ((mul_le_mul_of_nonneg_left (min_le_left _ _) (qwt_nn x p)).trans hqt).trans
      (le_add_of_nonneg_right ?_)
    exact div_nonneg (mul_nonneg (qwt_nn x p) (le_min (by positivity) (by positivity)))
      (by norm_num)
  · have hnm1 := (mem_Icc.mp hn).1
    have hnm2 := (mem_Icc.mp hm).1
    have hd : 2*Real.pi < T * gap p := by
      by_contra! hle
      apply h
      refine ⟨hnm1,hnm,?_⟩
      rw [Real.log_div (by positivity) (by positivity)]
      exact hle
    simp only [bWeight,h,ite_false,mul_zero,zero_add]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bump_far ht hd) (qwt_nn x p)

theorem expense_bound : ∃ B:ℝ, 0 < B ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x →
    expense x T ≤ B*x := by
  obtain ⟨C,hC,hc⟩ := PairBudget.shift
  let B := 6*144^2+2*3240000*C
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  have hh (j : ℕ) : ∀ T x : ℝ, 3 ≤ T → T ≤ x → T < 6*2^j →
      expense x T ≤ B*x := by
    induction j with
    | zero =>
      intro T x hT hTx ht
      norm_num at ht
      apply (exp_small (by linarith : 1 ≤ x) ht.le).trans
      exact mul_le_mul_of_nonneg_right (by unfold B; linarith) (by linarith)
    | succ j ih =>
      intro T x hT hTx ht
      by_cases h6 : T < 6
      · apply (exp_small (by linarith : 1 ≤ x) h6.le).trans
        exact mul_le_mul_of_nonneg_right (by unfold B; linarith) (by linarith)
      rw [pow_succ] at ht
      have hT0 : 0 < T := by linarith
      have hx : 0 < x := by linarith
      have hrec := ih (T/2) x (by linarith) (by linarith) (by linarith)
      have hm := all_finite_bound hC hc hT hTx (pairs x)
      apply (sum_le_sum (exp_term hT0 hx)).trans
      rw [sum_add_distrib, ←mul_sum, ←sum_div]
      apply (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ T/x))
        (div_le_div_of_nonneg_right hrec (by norm_num : (0:ℝ) ≤ 2))).trans
      rw [show T/x*(3240000*C*x^2/T) = 3240000*C*x by field_simp]
      unfold B
      linarith
  intro T x ht hx
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt T (by norm_num : (1:ℝ) < 2)
  exact hh j T x ht hx (by linarith)

end
end MEdge
