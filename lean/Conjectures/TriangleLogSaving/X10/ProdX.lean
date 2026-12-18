import Conjectures.TriangleLogSaving.X10.BaseX

noncomputable section
namespace X10.Intp
open Finset
open scoped Classical

lemma fact_prod (n : ℕ) : ∏ j ∈ range n, ((j:ℝ)+1) = (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm]

lemma mid_fact (n i : ℕ) (hi : i ≤ 2*n) :
    (n.factorial:ℝ)^2 ≤ i.factorial * ((2*n-i).factorial:ℝ) := by
  have hm : (2*n).choose i ≤ (2*n).choose n := by
    simpa using Nat.choose_le_middle i (2*n)
  have a : (2*n).choose n * (n.factorial^2) = (2*n).factorial := by
    rw [sq,← mul_assoc]
    simpa [show 2*n-n=n by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega))
  have b := Nat.choose_mul_factorial_mul_factorial hi
  have cd : n.factorial^2 ≤ i.factorial * (2*n-i).factorial := by
    apply le_of_mul_le_mul_left _ (Nat.choose_pos (show n ≤ 2*n by omega))
    rw [a,← b,mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  exact_mod_cast cd

lemma asc_prod (n : ℕ) :
    ∏ j ∈ range n, ((n:ℝ)+1+j) / ((j:ℝ)+1) = ((n+n).choose n:ℝ) := by
  rw [prod_div_distrib,fact_prod,div_eq_iff (by positivity),mul_comm]
  have h := Nat.ascFactorial_eq_factorial_mul_choose n n
  rw [Nat.ascFactorial_eq_prod_range] at h
  exact_mod_cast h

lemma head (n : ℕ) :
    ∏ j ∈ range n, (1+(n:ℝ)^2/((j:ℝ)+1)^2) ≤ (16:ℝ)^n := by
  calc
    _ ≤ ∏ j ∈ range n, (((n:ℝ)+1+j) / ((j:ℝ)+1))^2 := by
      refine prod_le_prod₀ (fun i _ => by positivity) ?_
      intro j _
      rw [div_pow]
      field_simp
      nlinarith [show (0:ℝ) ≤ j*n by positivity]
    _ = (((n+n).choose n:ℝ))^2 := by rw [Finset.prod_pow,asc_prod]
    _ ≤ ((2:ℝ)^(n+n))^2 := by
      gcongr
      exact_mod_cast Nat.choose_le_two_pow (n+n) n
    _ = (16:ℝ)^n := by
      rw [← two_mul,← pow_mul,mul_right_comm, pow_mul]
      norm_num

lemma recip_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u^2/(v+1)^2 ≤ u^2/v - u^2/(v+1) := by
  field_simp
  nlinarith

lemma tail (n s : ℕ) (hn : 1 ≤ n) :
    ∏ j ∈ range s, (1+(n:ℝ)^2/(((n+j:ℕ):ℝ)+1)^2) ≤ (3:ℝ)^n := by
  let f := fun j : ℕ => (n:ℝ)^2/((n+j:ℕ):ℝ)
  have hn' : 0 < (n:ℝ) := by positivity
  have h0 : f 0 = n := by simp only [f,add_zero]; field_simp
  calc
    _ ≤ ∏ j ∈ range s, Real.exp (f j-f (j+1)) := by
      refine prod_le_prod₀ (fun i _ => by positivity) ?_
      intro j _
      rw [add_comm]
      apply le_trans _ (Real.add_one_le_exp _)
      simp only [f,Nat.cast_add,Nat.cast_one,← add_assoc]
      exact add_le_add (recip_bound _ ((n:ℝ)+j) hn' (by positivity)) le_rfl
    _ = Real.exp (f 0-f s) := by rw [← Real.exp_sum,sum_range_sub']
    _ ≤ Real.exp (n*1) := by
      rw [h0,mul_one]
      exact Real.exp_le_exp.mpr (sub_le_self _ (by unfold f; positivity))
    _ ≤ (3:ℝ)^n := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

lemma squares (n q : ℕ) (hn : 1 ≤ n) (hq : n ≤ q) :
    (∏ j ∈ range q, ((n:ℝ)^2+((j:ℝ)+1)^2)) ≤
      (48:ℝ)^n * (q.factorial:ℝ)^2 := by
  have h : (∏ j ∈ range q, (1+(n:ℝ)^2/((j:ℝ)+1)^2)) ≤ (48:ℝ)^n := by
    rw [← Nat.add_sub_of_le hq,prod_range_add,show (48:ℝ)=16*3 by norm_num,mul_pow]
    exact mul_le_mul (head n) (tail n _ hn) (prod_nonneg (by intros; positivity))
      (by positivity)
  calc
    _ = ∏ j ∈ range q, (1+(n:ℝ)^2/((j:ℝ)+1)^2) * ((j:ℝ)+1)^2 := by
      exact prod_congr rfl (fun j _ => by field_simp; ring)
    _ ≤ _ := by rw [prod_mul_distrib,prod_pow,fact_prod]; gcongr

end X10.Intp
end
