import Mathlib

/-! ## A bounded sieve polynomial on each prime band

The Chebyshev doubling recursion gives a small nonnegative value on the
nonzero counts in the band. Forward differences give the expansion into
square-free monomials and a bound at every natural argument.
-/

noncomputable section
namespace ShortAP

open Finset Polynomial
open scoped fwdDiff

def bandM (j : ℕ) : ℕ := 2^(62+j)
def bandN (j : ℕ) : ℕ := 2^(31+(j+1)/2)
def bandDeg (j : ℕ) : ℕ := 2*(j+1)*bandN j

theorem bandM_pos (j : ℕ) : 0 < bandM j := by unfold bandM; positivity

private def cost (j : ℕ) : ℝ := (bandDeg j : ℝ) * (1/2^(60+j))

private theorem pair_cost (r : ℕ) :
    cost (2*r) + cost (2*r+1) = (4*r+3) / (2^28 * 2^r : ℝ) := by
  unfold cost bandDeg bandN
  rw [show (2*r+1)/2 = r by omega, show (2*r+1+1)/2 = r+1 by omega]
  push_cast
  rw [show 2*r = r+r by omega]
  simp only [pow_add, pow_one]
  field_simp
  ring

private theorem costs (R : ℕ) :
    (∑ j ∈ range (2*R), cost j) + (8*R+14) / (2^28 * 2^R : ℝ) = 14/2^28 := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc _ (cost (2*R)),
      pair_cost, ← ih, add_assoc]
    congr 1
    rw [pow_succ, Nat.cast_succ]
    field_simp
    ring

theorem bandDeg_sum (J : ℕ) :
    (∑ j ∈ Finset.range J, (bandDeg j : ℝ) * ((1:ℝ)/2^(60+j))) ≤ 1/100000 := by
  change ∑ j ∈ range J, cost j ≤ _
  calc
    _ ≤ ∑ j ∈ range (2*J), cost j := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro j _ _
      unfold cost
      positivity
    _ ≤ 14 / 2^28 := (le_add_of_nonneg_right (by positivity)).trans_eq (costs J)
    _ ≤ _ := by norm_num

theorem bandDeg_le (j : ℕ) : bandDeg j ≤ bandM j := by
  have h : cost j ≤ 1/100000 := by
    apply le_trans _ (bandDeg_sum (j+1))
    exact single_le_sum (f := cost) (fun _ _ => by unfold cost; positivity)
      (mem_range.mpr (by omega))
  rw [cost, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  have hb : (bandDeg j:ℝ) ≤ (bandM j:ℝ) := by
    unfold bandM
    rw [Nat.cast_pow, Nat.cast_ofNat, show 62+j = 2+(60+j) by omega, pow_add]
    linarith [show 0 < (2:ℝ)^(60+j) by positivity]
  exact_mod_cast hb

private def twice : ℕ → ℝ[X] → ℝ[X]
  | 0, P => P
  | n+1, P => C 2 * (twice n P)^2 - 1

private theorem twice_degree {P : ℝ[X]} (hP : P.natDegree ≤ 1) (n : ℕ) :
    (twice n P).natDegree ≤ 2^n := by
  induction n with
  | zero => simpa [twice] using hP
  | succ n ih =>
    rw [twice, pow_succ (2:ℕ) n]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, natDegree_pow, mul_comm 2]
    exact Nat.mul_le_mul_right 2 ih

private theorem twice_in {P : ℝ[X]} {x : ℝ} (h : |P.eval x| ≤ 1) (n : ℕ) :
    |(twice n P).eval x| ≤ 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [twice, eval_sub, eval_mul, eval_pow, eval_C, eval_one]
    have hs := sq_le_sq' (abs_le.mp ih).1 (abs_le.mp ih).2
    exact abs_le.mpr ⟨by linarith [sq_nonneg ((twice n P).eval x)], by linarith⟩

private theorem twice_out {P : ℝ[X]} {x u : ℝ} (h : 1 + u ≤ P.eval x) (n : ℕ) :
    1 + ((2:ℝ)^n)^2 * u ≤ (twice n P).eval x := by
  induction n with
  | zero => simpa [twice] using h
  | succ n ih =>
    rw [twice, eval_sub, eval_mul, eval_pow, eval_C, eval_one, pow_succ (2:ℝ) n]
    linarith [sq_nonneg ((twice n P).eval x - 1)]

private def argument (j : ℕ) : ℝ[X] :=
  1 + C (2 / ((bandM j:ℝ)-1)) * (1 - X)

private def cheb (j : ℕ) : ℝ[X] := twice (31+(j+1)/2) (argument j)

private theorem cheb_degree (j : ℕ) : (cheb j).natDegree ≤ bandN j := by
  apply twice_degree
  unfold argument
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact (natDegree_sub_le _ _).trans (by simp)

private theorem M_large (j : ℕ) : 1 < (bandM j:ℝ) := by
  have h : 1 < bandM j := one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : 62+j ≠ 0)
  exact_mod_cast h

private theorem cheb_zero (j : ℕ) : 2 ≤ (cheb j).eval 0 := by
  have h : 1 + 2 / ((bandM j:ℝ) - 1) ≤ (argument j).eval 0 := by
    simp [argument]
  have ha := twice_out h (31+(j+1)/2)
  have hs : (bandM j:ℝ) ≤ ((2:ℝ)^(31+(j+1)/2))^2 := by
    unfold bandM
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hm := M_large j
  refine le_trans ?_ ha
  rw [← mul_div_assoc]
  have ht : 1 ≤ ((2:ℝ)^(31+(j+1)/2))^2 * 2 / ((bandM j:ℝ)-1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  linarith

private theorem cheb_in {j m : ℕ} (h₁ : 1 ≤ m) (hm : m ≤ bandM j) :
    |(cheb j).eval (m:ℝ)| ≤ 1 := by
  apply twice_in
  rw [argument, eval_add, eval_one, eval_mul, eval_C, eval_sub, eval_one, eval_X,
    div_mul_eq_mul_div]
  have hm' : (m:ℝ) ≤ bandM j := by exact_mod_cast hm
  have h₁' : (1:ℝ) ≤ m := by exact_mod_cast h₁
  have hd : 0 < (bandM j:ℝ)-1 := sub_pos.mpr (M_large j)
  rw [abs_le]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    linarith
  · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

private def bandPoly (j : ℕ) : ℝ[X] :=
  (cheb j * C ((cheb j).eval 0)⁻¹)^(2*(j+1))

private theorem bandPoly_degree (j : ℕ) : (bandPoly j).natDegree ≤ bandDeg j := by
  rw [bandPoly, natDegree_pow, bandDeg]
  apply Nat.mul_le_mul_left
  exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact cheb_degree j)

def bandU (j m : ℕ) : ℝ := (bandPoly j).eval (m:ℝ)

private theorem bandU_eq (j m : ℕ) :
    bandU j m = (((cheb j).eval (m:ℝ) / (cheb j).eval 0)^2)^(j+1) := by
  rw [bandU, bandPoly, eval_pow, eval_mul, eval_C, pow_mul, div_eq_mul_inv]

theorem bandU_zero (j : ℕ) : bandU j 0 = 1 := by
  have h : 0 < (cheb j).eval 0 := lt_of_lt_of_le (by norm_num) (cheb_zero j)
  rw [bandU_eq, Nat.cast_zero, div_self h.ne', one_pow, one_pow]

theorem bandU_nonneg (j m : ℕ) : 0 ≤ bandU j m := by
  rw [bandU_eq]
  exact pow_nonneg (sq_nonneg _) _

theorem bandU_small {j m : ℕ} (h₁ : 1 ≤ m) (hm : m ≤ bandM j) :
    bandU j m ≤ (4:ℝ)⁻¹ ^ (j+1) := by
  have hz := cheb_zero j
  have hz' : 0 < (cheb j).eval 0 := lt_of_lt_of_le (by norm_num) hz
  have hh : |(cheb j).eval (m:ℝ) / (cheb j).eval 0| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hz', div_le_iff₀ hz']
    linarith [cheb_in h₁ hm]
  rw [bandU_eq]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
  exact (sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2).trans_eq (by norm_num)

theorem bandU_le_one {j m : ℕ} (hm : m ≤ bandM j) : bandU j m ≤ 1 := by
  by_cases h : m = 0
  · rw [h, bandU_zero]
  exact (bandU_small (Nat.pos_of_ne_zero h) hm).trans (pow_le_one₀ (by norm_num) (by norm_num))

/- The coefficient of a prime subset of cardinality r. -/
def bandCoef (j r : ℕ) : ℝ := Δ_[(1:ℝ)] ^[r] (bandPoly j).eval 0

theorem bandCoef_zero (j : ℕ) : bandCoef j 0 = 1 := by
  simpa only [bandU, Nat.cast_zero, bandCoef, Function.iterate_zero_apply] using bandU_zero j

theorem bandCoef_zero_of_lt {j r : ℕ} (hr : bandDeg j < r) : bandCoef j r = 0 := by
  rw [bandCoef, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (lt_of_le_of_lt (bandPoly_degree j) hr)]
  rfl

private theorem diff_bound {j m r : ℕ} (h : m+r ≤ bandM j) :
    |Δ_[(1:ℝ)] ^[r] (bandPoly j).eval (m:ℝ)| ≤ (2:ℝ)^r := by
  induction r generalizing m with
  | zero =>
    rw [pow_zero]
    change |bandU j m| ≤ 1
    rw [abs_of_nonneg (bandU_nonneg j m)]
    exact bandU_le_one (by omega)
  | succ r ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ← Nat.cast_succ, pow_succ]
    apply (abs_sub _ _).trans
    rw [mul_two]
    exact add_le_add (ih (by omega)) (ih (by omega))

theorem bandCoef_bound (j r : ℕ) : |bandCoef j r| ≤ 2^r := by
  rcases le_or_gt r (bandDeg j) with hr | hr
  · have h := diff_bound (j := j) (r := r) (m := 0) (by simpa using hr.trans (bandDeg_le j))
    simpa only [Nat.cast_zero, bandCoef] using h
  · rw [bandCoef_zero_of_lt hr, abs_zero]
    positivity

theorem bandU_expand (j m : ℕ) :
    bandU j m = ∑ r ∈ range (m+1), bandCoef j r * (m.choose r:ℝ) := by
  have h := shift_eq_sum_fwdDiff_iter (1:ℝ) (bandPoly j).eval m 0
  simp only [nsmul_eq_mul, mul_one, zero_add] at h
  rw [bandU, h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem bandU_powerset (j : ℕ) (s : Finset ℕ) :
    bandU j s.card = ∑ t ∈ s.powerset, bandCoef j t.card := by
  rw [bandU_expand, sum_powerset_apply_card (bandCoef j)]
  exact sum_congr rfl fun _ _ => by rw [nsmul_eq_mul, mul_comm]

theorem bandU_le_pow (j m : ℕ) : bandU j m ≤ 3^m := by
  have h := bandU_powerset j (range m)
  rw [card_range] at h
  rw [h]
  calc
    _ ≤ ∑ s ∈ (range m).powerset, ∏ _p ∈ s, (2:ℝ) := by
      refine sum_le_sum fun s _ => ?_
      rw [prod_const]
      exact (le_abs_self _).trans (bandCoef_bound j s.card)
    _ = _ := by
      rw [← prod_one_add (f := fun _ => (2:ℝ)), prod_const, card_range]
      norm_num

end ShortAP
