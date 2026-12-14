import Mathlib

namespace Sesame7.Spin
open Finset Filter

noncomputable def S (n : ℕ) := ∑ k ∈ Icc 1 n, Real.sqrt k

lemma three (x : ℝ) (hx : 0 ≤ x) : x^(3/2:ℝ) = (Real.sqrt x)^3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
  norm_num

lemma step (n : ℕ) :
    Real.sqrt n ≤ 2/3 * ((n:ℝ)+1)^(3/2:ℝ) - 2/3 * (n:ℝ)^(3/2:ℝ) ∧
    2/3 * ((n:ℝ)+1)^(3/2:ℝ) - 2/3 * (n:ℝ)^(3/2:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := by
  rw [three _ (by positivity),three _ (by positivity)]
  set a := Real.sqrt (n:ℝ)
  set b := Real.sqrt ((n:ℝ)+1)
  have he : b^2 - a^2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  constructor
  · linarith only [congrArg (fun t : ℝ => a*t) he, mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ 2*b+a by positivity)]
  · linarith only [congrArg (fun t : ℝ => b*t) he, mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ b+2*a by positivity)]

lemma squeeze (n : ℕ) :
    2/3 * (n:ℝ)^(3/2:ℝ) ≤ S n ∧ S n ≤ 2/3 * ((n:ℝ)+1)^(3/2:ℝ) := by
  induction n with
  | zero => norm_num [S,Real.zero_rpow]
  | succ n ih =>
    have h : S (n+1) = S n + Real.sqrt ((n:ℝ)+1) := by
      unfold S
      rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have h' := (step (n+1)).1
    rw [Nat.cast_succ] at h'
    rw [h,Nat.cast_succ]
    exact ⟨by linarith only [ih.1,(step n).2],by linarith only [ih.2,h']⟩

lemma crude (n : ℕ) : S n ≤ (n:ℝ)^(3/2:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Icc 1 n, Real.sqrt n :=
      sum_le_sum fun k hk => Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp hk).2)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,three _ (by positivity)]
      have h : (Icc 1 n).card = n := by simp
      rw [h,pow_succ,Real.sq_sqrt (by positivity)]

lemma mass_limit (m : ℕ) :
    Tendsto (fun X : ℕ => (X:ℝ)^(-(3/2:ℝ)) * S (X/m)) atTop
      (nhds (2/3 * (1/(m:ℝ))^(3/2:ℝ))) := by
  have h : Tendsto (fun X : ℕ => (↑(X/m:ℕ):ℝ) / X) atTop (nhds (1/(m:ℝ))) := by
    have q := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1/(m:ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,one_div,inv_mul_eq_div,Nat.floor_div_eq_div] using q
  have hu : Tendsto (fun X : ℕ => ((↑(X/m:ℕ):ℝ) + 1) / X) atTop (nhds (1/(m:ℝ))) := by
    simpa only [add_div,one_div,add_zero,Pi.inv_apply] using
      h.add (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have hlow := (h.rpow_const (p:=(3/2:ℝ)) (Or.inr (by norm_num))).const_mul (2/3)
  have hhigh := (hu.rpow_const (p:=(3/2:ℝ)) (Or.inr (by norm_num))).const_mul (2/3)
  refine hlow.squeeze hhigh ?_ ?_
  · intro X
    dsimp only
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      ← mul_div_assoc,mul_comm _ (S _),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (squeeze _).1 (by positivity)
  · intro X
    dsimp only
    rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity),
      ← mul_div_assoc,mul_comm _ (S _),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (squeeze _).2 (by positivity)

end Sesame7.Spin
