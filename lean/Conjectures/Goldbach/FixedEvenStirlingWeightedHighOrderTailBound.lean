import Mathlib

open Finset

namespace HighOrder

structure Row where
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  t3 : ℕ
  t4 : ℕ
  t5 : ℕ
  t6 : ℕ
  t7 : ℕ
  t8 : ℕ
  t9 : ℕ
  t10 : ℕ
  t11 : ℕ
  t12 : ℕ
  t13 : ℕ
  cnt : ℕ
  wgt : ℕ
  pw : ℕ
  fac : ℕ
  den : ℕ
  num : ℕ

def start : Row := ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0⟩

def advance (i : ℕ) (u : Row) : Row :=
  ⟨0,
   i * u.t1 + u.t0,
   i * u.t2 + u.t1,
   i * u.t3 + u.t2,
   i * u.t4 + u.t3,
   i * u.t5 + u.t4,
   i * u.t6 + u.t5,
   i * u.t7 + u.t6,
   i * u.t8 + u.t7,
   i * u.t9 + u.t8,
   i * u.t10 + u.t9,
   i * u.t11 + u.t10,
   i * u.t12 + u.t11,
   i * u.t13 + u.t12,
   (i+1) * u.cnt + u.t13,
   (i+1) * u.wgt + u.cnt + 13 * u.t13,
   102 * u.pw,
   (i+1)*u.fac,
   (i+1)*u.den + 102*u.pw,
   (i+1)^2 * u.num + (102*u.pw)*(i+1)*((i+1)*u.wgt + u.cnt + 13*u.t13)⟩

def atRow : ℕ → Row
  | 0 => start
  | i+1 => advance i (atRow i)

lemma certificate :
    1000000 * ((atRow 204).num + 4 * 204^2 * (atRow 204).pw * (atRow 204).fac) ≤
      163029 * (atRow 204).den * (atRow 204).fac := by
  decide +kernel

end HighOrder

namespace HighOrder

def moment (f : ℕ → ℕ) (n : ℕ) := ∑ k ∈ Icc 14 n, f k * Nat.stirlingFirst n k

def count (n : ℕ) := moment (fun _ => 1) n

def mass (n : ℕ) := moment (fun k => k-1) n

lemma shift (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Icc 14 (n+1), f k * Nat.stirlingFirst n (k-1)) =
    f 14 * Nat.stirlingFirst n 13 + moment (fun k => f (k+1)) n := by
  trans ∑ k ∈ Icc 13 n, f (k+1) * Nat.stirlingFirst n k
  · refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intros; omega
    · intro k hk
      rw [Nat.sub_add_cancel (by have := mem_Icc.mp hk; omega : 1 ≤ k)]
  · unfold moment
    by_cases hn : 13 ≤ n
    · have he : Icc 13 n = insert 13 (Icc 14 n) := by
        ext i
        simp only [mem_Icc,mem_insert]
        omega
      rw [he,sum_insert (by simp)]
    · simp [Icc_eq_empty_of_lt (by omega : n < 13), Icc_eq_empty_of_lt (by omega : n < 14),
        Nat.stirlingFirst_eq_zero_of_lt (by omega : n < 13)]

lemma step (f : ℕ → ℕ) (n : ℕ) :
    moment f (n+1) = n*moment f n +
      (f 14 * Nat.stirlingFirst n 13 + moment (fun k => f (k+1)) n) := by
  rw [← shift]
  have he : moment f n = ∑ k ∈ Icc 14 (n+1), f k * Nat.stirlingFirst n k := by
    apply sum_subset
    · simp only [subset_iff,mem_Icc]; intros; omega
    · intro k hk h
      rw [Nat.stirlingFirst_eq_zero_of_lt (by simp only [mem_Icc] at *; omega : n < k),mul_zero]
  rw [he,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [Nat.stirlingFirst_succ_left _ _ (by have := mem_Icc.mp hk; omega)]
  ring

lemma step_count (n : ℕ) : count (n+1) = (n+1) * count n + Nat.stirlingFirst n 13 := by
  unfold count
  rw [step,one_mul]
  ring

lemma step_mass (n : ℕ) :
    mass (n+1) = (n+1)*mass n + count n + 13 * Nat.stirlingFirst n 13 := by
  have he : moment (fun k => k+1-1) n = mass n + count n := by
    unfold mass count moment
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← add_mul,Nat.sub_add_cancel (by have := mem_Icc.mp hk; omega : 1 ≤ k)]
    simp
  unfold mass at *
  rw [step,he]
  norm_num
  ring

lemma stirling_total (n : ℕ) :
    (∑ k ∈ range (n+1), Nat.stirlingFirst n k) = n.factorial := by
  induction n with
  | zero => simp [Nat.stirlingFirst_zero]
  | succ n ih =>
    rw [sum_range_succ', Nat.stirlingFirst_succ_zero,add_zero]
    simp_rw [Nat.stirlingFirst_succ_succ]
    rw [sum_add_distrib,← mul_sum,ih]
    have he : (∑ k ∈ range (n+1), Nat.stirlingFirst n (k+1)) = n.factorial - Nat.stirlingFirst n 0 := by
      have h : (∑ k ∈ range (n+1+1), Nat.stirlingFirst n k) = n.factorial := by
        rw [sum_range_succ,ih,Nat.stirlingFirst_eq_zero_of_lt (by omega : n < n+1),add_zero]
      rw [sum_range_succ'] at h
      omega
    rw [he,Nat.factorial_succ]
    cases n
    · simp
    · rw [Nat.stirlingFirst_succ_zero,Nat.sub_zero]
      ring

lemma mass_bound (n : ℕ) : mass n ≤ n*n.factorial := by
  rw [← stirling_total,mul_sum]
  unfold mass moment
  apply le_trans _ (sum_le_sum_of_subset (s:=Icc 14 n)
    (by simp only [subset_iff,mem_Icc,mem_range]; intros; omega))
  exact sum_le_sum fun k hk => Nat.mul_le_mul_right _ (by have := mem_Icc.mp hk; omega : k-1 ≤ n)

end HighOrder

namespace HighOrder

lemma fields (n : ℕ) :
    (atRow n).t0 = Nat.stirlingFirst n 0 ∧
    (atRow n).t1 = Nat.stirlingFirst n 1 ∧
    (atRow n).t2 = Nat.stirlingFirst n 2 ∧
    (atRow n).t3 = Nat.stirlingFirst n 3 ∧
    (atRow n).t4 = Nat.stirlingFirst n 4 ∧
    (atRow n).t5 = Nat.stirlingFirst n 5 ∧
    (atRow n).t6 = Nat.stirlingFirst n 6 ∧
    (atRow n).t7 = Nat.stirlingFirst n 7 ∧
    (atRow n).t8 = Nat.stirlingFirst n 8 ∧
    (atRow n).t9 = Nat.stirlingFirst n 9 ∧
    (atRow n).t10 = Nat.stirlingFirst n 10 ∧
    (atRow n).t11 = Nat.stirlingFirst n 11 ∧
    (atRow n).t12 = Nat.stirlingFirst n 12 ∧
    (atRow n).t13 = Nat.stirlingFirst n 13 ∧
    (atRow n).cnt = count n ∧
    (atRow n).wgt = mass n ∧
    (atRow n).pw = 102^n ∧
    (atRow n).fac = n.factorial := by
  induction n with
  | zero =>
    simp [atRow,start,mass,count,moment,Nat.stirlingFirst]
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := ih
    rw [atRow]
    simp only [advance,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
      step_count,step_mass,pow_succ',Nat.factorial_succ]
    repeat' constructor

lemma values (n : ℕ) : (atRow n).wgt = mass n ∧ (atRow n).pw = 102^n ∧ (atRow n).fac = n.factorial :=
  (fields n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

noncomputable def term (n : ℕ) : ℝ := (102:ℝ)^n * n * mass n / (n.factorial : ℝ)^2

noncomputable def expTerm (n : ℕ) : ℝ := (102:ℝ)^n / n.factorial

lemma term_eq (n : ℕ) : term n =
    (102 : ℝ)^n / ((n.factorial : ℝ) * ((n-1).factorial : ℝ)) *
        ∑ k ∈ Finset.Icc 14 n, ((k-1 : ℕ) : ℝ) * (Nat.stirlingFirst n k : ℝ) := by
  unfold term mass moment
  push_cast only [Nat.cast_sum,Nat.cast_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.factorial_succ,Nat.succ_sub_one,Nat.cast_mul]
    have h : (0:ℝ) < n.factorial := by positivity
    field_simp

lemma num_step (n : ℕ) :
    (atRow (n+1)).num = (n+1)^2 * (atRow n).num + 102^(n+1)*(n+1)*mass (n+1) := by
  rw [← (values (n+1)).2.1,← (values (n+1)).1]
  rfl

lemma den_step (n : ℕ) :
    (atRow (n+1)).den = (n+1) * (atRow n).den + 102^(n+1) := by
  rw [← (values (n+1)).2.1]
  rfl

lemma num_eq (n : ℕ) :
    (∑ k ∈ range (n+1), term k) = ((atRow n).num:ℝ) / (n.factorial:ℝ)^2 := by
  induction n with
  | zero => simp [term,atRow,start]
  | succ n ih =>
    rw [sum_range_succ,ih,num_step,term,Nat.factorial_succ]
    push_cast
    have h : (0:ℝ) < n.factorial := by positivity
    field_simp

lemma den_eq (n : ℕ) :
    (∑ k ∈ range (n+1), expTerm k) = ((atRow n).den:ℝ) / (n.factorial:ℝ) := by
  induction n with
  | zero => simp [expTerm,atRow,start]
  | succ n ih =>
    rw [sum_range_succ,ih,den_step,expTerm,Nat.factorial_succ]
    push_cast
    have h : (0:ℝ) < n.factorial := by positivity
    field_simp

end HighOrder

namespace HighOrder

noncomputable def big (n : ℕ) : ℝ := (n:ℝ)^2 * 102^n / n.factorial

lemma term_le (n : ℕ) : term n ≤ big n := by
  have h : (mass n : ℝ) ≤ n * (n.factorial:ℝ) := by exact_mod_cast mass_bound n
  unfold term big
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by positivity : (0:ℝ) ≤ 102^n * n)) (by positivity))
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp
  exact le_rfl

lemma big_step (n : ℕ) (hn : 204 ≤ n) : big (n+1) ≤ big n * (3/4) := by
  have h : (204:ℝ) ≤ n := by exact_mod_cast hn
  unfold big
  rw [Nat.factorial_succ,pow_succ (102:ℝ) n]
  push_cast
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp
  nlinarith [sq_nonneg ((n:ℝ)-204)]

lemma tail_le (n : ℕ) (hn : 204 ≤ n) :
    Summable term ∧ (∑' j : ℕ, term j) ≤ (∑ j ∈ range (n+1), term j) + 4 * big n := by
  have ht (k : ℕ) : big (k+(n+1)) ≤ big n * (3/4)^k := by
    induction k with
    | zero =>
      rw [zero_add,pow_zero,mul_one]
      exact (big_step n hn).trans (mul_le_of_le_one_right (by unfold big; positivity) (by norm_num))
    | succ k ih =>
      rw [Nat.succ_add,pow_succ,← mul_assoc]
      exact (big_step _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have hg := hgeo.mul_left (big n)
  have hle (k : ℕ) : term (k+(n+1)) ≤ big n * (3/4)^k := (term_le _).trans (ht k)
  have htail : Summable (fun k => term (k+(n+1))) :=
    Summable.of_nonneg_of_le (fun _ => by unfold term; positivity) hle hg
  have hs : Summable term := (summable_nat_add_iff (n+1)).mp htail
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add (n+1)]
  apply add_le_add_right
  apply (htail.tsum_le_tsum hle hg).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

lemma finish (n : ℕ) (hn : 204 ≤ n) (hcert :
    1000000 * ((atRow n).num + 4 * n^2 * (atRow n).pw * (atRow n).fac) ≤
      163029 * (atRow n).den * (atRow n).fac) :
    Summable term ∧ Real.exp (-102) * (∑' n : ℕ, term n) ≤ 163029 / 1000000 := by
  obtain ⟨hs,ht⟩ := tail_le n hn
  refine ⟨hs,?_⟩
  rw [Real.exp_neg,inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  apply le_trans ht
  have he : (∑ k ∈ range (n+1), expTerm k) ≤ Real.exp 102 :=
    Real.sum_le_exp_of_nonneg (by norm_num) _
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [num_eq,den_eq,big]
  rw [(values n).2.1,(values n).2.2] at hcert
  have h : (1000000:ℝ) * (((atRow n).num:ℝ) + 4 * (n:ℝ)^2 * 102^n * n.factorial) ≤
      163029 * (atRow n).den * (n.factorial:ℝ) := by exact_mod_cast hcert
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp
  linarith

end HighOrder

theorem Conjectures.Goldbach.FixedEvenStirlingWeightedHighOrderTailBound : (by
  classical
  exact let T := fun n : ℕ =>
      (102 : ℝ)^n / ((n.factorial : ℝ) * ((n-1).factorial : ℝ)) *
        ∑ k ∈ Finset.Icc 14 n, ((k-1 : ℕ) : ℝ) * (Nat.stirlingFirst n k : ℝ)
    Summable T ∧ Real.exp (-102) * (∑' n : ℕ, T n) ≤ 163029 / 1000000) := by
  have h := HighOrder.finish 204 le_rfl HighOrder.certificate
  rw [funext HighOrder.term_eq] at h
  exact h
