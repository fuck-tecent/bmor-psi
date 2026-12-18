import Conjectures.TriangleLogSaving.Am114.DWeight
import Conjectures.TriangleLogSaving.Am112.AmShift
import Conjectures.TriangleLogSaving.Am112.AmEnvelope
namespace MEdge
open Finset Real PairBudget
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem amp_nn {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ aWeight x n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (amp_nonneg hx n)

theorem coeff_amp {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ band x) :
    coeff x n * Real.sqrt x ≤ aWeight x n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hd : drift x n ≤ (n:ℝ)/x := by
    have h := neg_le_abs (log n-log x)
    apply le_trans (b:=Real.exp (log n-log x)) (Real.exp_le_exp.mpr (by linarith))
    rw [Real.exp_sub,Real.exp_log hn',Real.exp_log hx]
  have hd' : drift x n ≤ x/n := by
    have h := le_abs_self (log n-log x)
    apply le_trans (b:=Real.exp (log x-log n)) (Real.exp_le_exp.mpr (by linarith))
    rw [Real.exp_sub,Real.exp_log hn',Real.exp_log hx]
  rw [coeff_eq hn hx,aWeight,amp,
    show Λ n*(drift x n-1/x)/Real.sqrt n*Real.sqrt x =
      Λ n*((drift x n-1/x)*(Real.sqrt x/Real.sqrt n)) by ring]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  rw [Real.sqrt_div hn'.le,Real.sqrt_div hx.le]
  apply le_min
  · apply (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity : 0 ≤ 1/x)).trans hd)
      (by positivity : 0 ≤ Real.sqrt x/Real.sqrt n)).trans
    apply le_of_eq
    field_simp
    simp [Real.sq_sqrt,hx.le,hn'.le, mul_comm]
  · exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by positivity : 0 ≤ 1/x)).trans hd') (by positivity)

theorem vm_mass (N : ℕ) (S : Finset ℕ) (hN : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S, Λ n) ≤ 8*N := by
  have hh : S ⊆ Icc 0 N := fun n h => mem_Icc.mpr ⟨Nat.zero_le _,hN n h⟩
  apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans
  have hv := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at hv
  apply hv.trans
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity)

theorem amp_block {x : ℝ} (hx : 0 < x) {X : ℕ} (hX : x ≤ X) (j : ℕ) (S : Finset ℕ)
    (lo : ∀ n ∈ S, 2^(2*j)*X < n) (hi : ∀ n ∈ S, n ≤ 2^(2*(j+1))*X) :
    (∑ n ∈ S, aWeight x n) ≤ 32*X/(2:ℝ)^j := by
  have hp : (2:ℝ)^(2*j) = ((2:ℝ)^j)^2 := by rw [Nat.mul_comm,pow_mul]
  have hq : (2:ℝ)^(2*(j+1)) = 4*((2:ℝ)^j)^2 := by
    rw [Nat.mul_add,pow_add,hp]
    ring
  have he : Real.sqrt (1/(2:ℝ)^(2*j)) = 1/(2:ℝ)^j := by
    rw [hp, Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (by positivity)]
  apply (sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
    (amp_tail hx hX (lo n hn)) ArithmeticFunction.vonMangoldt_nonneg)).trans
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (vm_mass _ S hi) (by positivity)).trans_eq ?_
  push_cast
  rw [he,hp,hq]
  field_simp
  ring

theorem amp_total {x : ℝ} (hx : 1 ≤ x) (S : Finset ℕ) :
    (∑ n ∈ S, aWeight x n) ≤ 144*x := by
  let X := ⌈x⌉₊
  let R (j : ℕ) := 2^(2*j)*X
  let F (j : ℕ) := S.filter (fun n => n ≤ R j)
  let G (j : ℕ) := S.filter (fun n => R j < n ∧ n ≤ R (j+1))
  have hx0 : 0 < x := by linarith
  have hX : x ≤ (X:ℝ) := Nat.le_ceil x
  have hX1 : 1 ≤ X := by exact_mod_cast hx.trans hX
  have hr : Monotone R := by
    intro i j hij
    unfold R; gcongr
  have hF (j : ℕ) :
      (∑ n ∈ F j, aWeight x n) ≤ (72-64/(2:ℝ)^j)*X := by
    induction j with
    | zero =>
      have ho : ∀ n ∈ F 0, n ≤ X := fun n hn => by
        simpa [R] using (mem_filter.mp hn).2
      have hh (n : ℕ) (_hn : n ∈ F 0) : aWeight x n ≤ Λ n :=
        mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (amp_unit hx0 n)
      exact ((sum_le_sum hh).trans (vm_mass X _ ho)).trans_eq (by norm_num)
    | succ j ih =>
      have he : F (j+1) = F j ∪ G j := by
        ext n
        simp only [F,G,mem_filter,mem_union]
        have hle : R j ≤ R (j+1) := hr (Nat.le_succ _)
        grind
      have hd : Disjoint (F j) (G j) := by
        apply disjoint_left.mpr
        intro n hn hm
        exact (Nat.not_lt_of_ge (mem_filter.mp hn).2) (mem_filter.mp hm).2.1
      have hblock := amp_block hx0 hX j (G j) (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.2)
      rw [he,sum_union hd]
      refine (add_le_add ih hblock).trans_eq ?_
      rw [pow_succ]
      field_simp
      ring
  let J := S.sup id
  have hSJ : F J = S := by
    apply filter_true_of_mem
    intro n hn
    calc
      n ≤ J := le_sup (f:=id) hn
      _ ≤ 2*J := by omega
      _ ≤ 2^(2*J) := Nat.lt_two_pow_self.le
      _ ≤ R J := Nat.le_mul_of_pos_right _ hX1
  have hX2 : (X:ℝ) ≤ 2*x := by
    have h := Nat.ceil_lt_add_one hx0.le
    change (X:ℝ) < x+1 at h
    linarith
  rw [←hSJ]
  apply (hF J).trans
  calc
    _ ≤ (72:ℝ)*X := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ _ := by linarith

theorem coeff_mass {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ band x, coeff x n) ≤ 144*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hx0)
  rw [sum_mul,mul_assoc,←sq,Real.sq_sqrt hx0.le]
  exact (sum_le_sum (fun _ hn => coeff_amp hx0 hn)).trans (amp_total hx _)

end
end MEdge
