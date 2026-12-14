import Mathlib

open Finset
namespace QuadraticSampling

lemma shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j+1) := by
  symm
  refine sum_bij (fun j _ => j+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_range, mem_Icc]; omega
  · intros; omega
  · intro j hj
    simp only [mem_Icc] at hj
    exact ⟨j-1, mem_range.mpr (by omega), by omega⟩

lemma splitSum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*n+1), f i =
    (∑ j ∈ Icc 1 n, f (n-j)) + ((∑ j ∈ Icc 1 n, f (n+j)) + f n) := by
  rw [show 2*n+1 = n+(n+1) by omega, sum_range_add, sum_range_succ', Nat.add_zero,
    shift, shift, ← sum_range_reflect f n]
  simp only [Nat.sub_sub, Nat.add_comm 1]

lemma moment (n m : ℕ) (hm : m < n) :
    2 * (∑ j ∈ Icc 1 n, (-1 : ℝ)^j * ((2*n).choose (n+j) : ℝ) * (j : ℝ)^(2*m)) +
      ((2*n).choose n : ℝ) * (0 : ℝ)^(2*m) = 0 := by
  let F := fun i : ℕ => (-1 : ℝ)^(2*n-i) * ((2*n).choose i : ℝ) *
    (-(n : ℝ) + (i : ℝ))^(2*m)
  let G := fun j : ℕ => (-1 : ℝ)^j * ((2*n).choose (n+j) : ℝ) * (j : ℝ)^(2*m)
  have hz : ∑ i ∈ range (2*n+1), F i = 0 := by
    have h := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun x => x^(2*m)) (2*n) (-(n : ℝ))
    rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega), Pi.zero_apply] at h
    simpa only [F, zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast] using h.symm
  have plus (j : ℕ) (hj : j ≤ n) : (-1 : ℝ)^n * F (n+j) = G j := by
    have sign : (-1 : ℝ)^n * (-1 : ℝ)^(2*n-(n+j)) = (-1 : ℝ)^j := by
      rw [← pow_add, show n+(2*n-(n+j)) = 2*(n-j)+j by omega, pow_add, pow_mul]
      norm_num
    unfold F G
    rw [Nat.cast_add, neg_add_cancel_left, ← mul_assoc, ← mul_assoc, sign]
  have minus (j : ℕ) (hj : j ≤ n) : (-1 : ℝ)^n * F (n-j) = G j := by
    have sign : (-1 : ℝ)^n * (-1 : ℝ)^(2*n-(n-j)) = (-1 : ℝ)^j := by
      rw [← pow_add, show n+(2*n-(n-j)) = 2*n+j by omega, pow_add, pow_mul]
      norm_num
    have sym : (2*n).choose (n-j) = (2*n).choose (n+j) := by
      simpa only [show 2*n-(n+j) = n-j by omega] using
        (Nat.choose_symm (show n+j ≤ 2*n by omega))
    unfold F G
    rw [sym, Nat.cast_sub hj, show -(n : ℝ) + ((n : ℝ) - j) = -(j : ℝ) by ring,
      (even_two_mul m).neg_pow, ← mul_assoc, ← mul_assoc, sign]
  have h := congrArg (fun z => (-1 : ℝ)^n * z) hz
  rw [splitSum, mul_add, mul_add, mul_sum, mul_sum, mul_zero,
    sum_congr rfl (fun j hj => minus j (mem_Icc.mp hj).2),
    sum_congr rfl (fun j hj => plus j (mem_Icc.mp hj).2)] at h
  have h0 : (-1 : ℝ)^n * F n = ((2*n).choose n : ℝ) * (0 : ℝ)^(2*m) := by
    simpa [G] using plus 0 (Nat.zero_le n)
  rw [h0, ← add_assoc, ← two_mul] at h
  exact h

noncomputable def coeff (n : ℕ) (h : ℝ) (j : ℕ) :=
  2 * (-1 : ℝ) ^ (j+1) * (n.factorial : ℝ) ^ 2 /
    ((((j : ℝ)*h) ^ 2) * ((n-j).factorial : ℝ) * ((n+j).factorial : ℝ))

lemma scale (n j : ℕ) (h : ℝ) (hh : 0 < h) (hj : 0 < j) (hjn : j ≤ n) :
    coeff n h j * ((j : ℝ)*h)^2 =
      (-2 / ((2*n).choose n : ℝ)) * ((-1 : ℝ)^j * ((2*n).choose (n+j) : ℝ)) := by
  unfold coeff
  rw [Nat.cast_choose ℝ (show n ≤ 2*n by omega), Nat.cast_choose ℝ (show n+j ≤ 2*n by omega),
    show 2*n-n = n by omega, show 2*n-(n+j) = n-j by omega, pow_succ]
  have ha := Nat.factorial_pos n
  have hb := Nat.factorial_pos (n-j)
  have hc := Nat.factorial_pos (n+j)
  have hd := Nat.factorial_pos (2*n)
  field_simp

lemma reproduce (n k : ℕ) (h : ℝ) (hh : 0 < h) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ j ∈ Icc 1 n, coeff n h j * ((j : ℝ)*h)^(2*k)) = if k = 1 then 1 else 0 := by
  let m := k-1
  have hm : m < n := by unfold m; omega
  have hc : (0 : ℝ) < ((2*n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  calc
    _ = (-2 / ((2*n).choose n : ℝ)) * h^(2*m) *
        (∑ j ∈ Icc 1 n, (-1 : ℝ)^j * ((2*n).choose (n+j) : ℝ) * (j : ℝ)^(2*m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj0, hjn⟩ := mem_Icc.mp hj
      rw [show 2*k = 2+2*m by unfold m; omega, pow_add, ← mul_assoc, scale n j h hh hj0 hjn,
        mul_pow]
      ring
    _ = _ := by
      have hsum := moment n m hm
      split
      · next he =>
        have hm0 : m = 0 := by unfold m; omega
        rw [hm0, mul_zero, pow_zero, mul_one]
        rw [hm0, mul_zero, pow_zero, mul_one] at hsum
        field_simp
        simp only [pow_zero, mul_one] at hsum
        linarith
      · next he =>
        have hm0 : 2*m ≠ 0 := by unfold m; omega
        rw [zero_pow hm0, mul_zero, add_zero] at hsum
        rw [(mul_eq_zero.mp hsum).resolve_left (by norm_num), mul_zero]

lemma bound (n : ℕ) (h : ℝ) (hh : 0 < h) :
    ∑ j ∈ Icc 1 n, |coeff n h j| ≤ 4 / h ^ 2 := by
  let f := fun i : ℕ => 4 / (h^2 * ((i : ℝ)+1))
  have term (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      |coeff n h j| ≤ 4 / (h^2 * j) - 4 / (h^2 * ((j : ℝ)+1)) := by
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjp : (0 : ℝ) < j := by linarith
    have hc : (0 : ℝ) < ((2*n).choose n : ℝ) := by
      exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
    have hle : ((2*n).choose (n+j) : ℝ) ≤ ((2*n).choose n : ℝ) := by
      exact_mod_cast Nat.choose_le_centralBinom (n+j) n
    have hs := congrArg abs (scale n j h hh hj hjn)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ((j : ℝ)*h)), abs_mul, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc, abs_mul, abs_neg_one_pow,
      one_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((2*n).choose (n+j) : ℝ) by positivity)] at hs
    calc
      _ ≤ 2 / ((j : ℝ)*h)^2 := by
        rw [le_div_iff₀ (by positivity), hs, div_mul_eq_mul_div, div_le_iff₀ hc]
        gcongr
      _ ≤ _ := by
        field_simp
        nlinarith
  rw [shift]
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      simpa only [f, Nat.cast_add, Nat.cast_one] using term (i+1) (by omega) (by omega)
    _ ≤ _ := by
      rw [sum_range_sub']
      have hn : 0 ≤ f n := by unfold f; positivity
      exact (sub_le_self _ hn).trans_eq (by simp [f])

end QuadraticSampling
open QuadraticSampling

theorem Conjectures.Goldbach.FixedEvenOppositeShiftQuadraticSampleError : (by
  classical
  exact ∀ (n : ℕ) (h δ : ℝ) (a y : ℕ → ℝ), 1 ≤ n → 0 < h → 0 ≤ δ →
    let S := Finset.Icc 1 n
    let P := fun x : ℝ => ∑ k ∈ S, a k * x ^ (2 * k)
    let c := fun j : ℕ =>
      2 * (-1 : ℝ) ^ (j+1) * (n.factorial : ℝ) ^ 2 /
      ((((j : ℝ)*h) ^ 2) * ((n-j).factorial : ℝ) * ((n+j).factorial : ℝ))
    (∀ j ∈ S, |y j - P ((j : ℝ)*h)| ≤ δ) →
    (∑ j ∈ S, |c j|) ≤ 4 / h ^ 2 ∧
    |(∑ j ∈ S, c j * y j) - a 1| ≤ 4 * δ / h ^ 2) := by
  classical
  intro n h δ a y hn hh hδ S P c hy
  have hb : (∑ j ∈ S, |c j|) ≤ 4 / h^2 := QuadraticSampling.bound n h hh
  refine ⟨hb, ?_⟩
  have exactP : (∑ j ∈ S, c j * P ((j : ℝ)*h)) = a 1 := by
    unfold P
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ k ∈ S, a k * (if k = 1 then 1 else 0) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨hk0, hkn⟩ := mem_Icc.mp hk
        rw [← reproduce n k h hh hk0 hkn, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        exact mul_left_comm _ _ _
      _ = a 1 := by
        have hmem : 1 ∈ S := mem_Icc.mpr ⟨le_rfl, hn⟩
        simp [mul_ite, hmem]
  rw [← exactP, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ S, |c j| * δ := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hy j hj) (abs_nonneg _)
    _ ≤ 4 * δ / h ^ 2 := by
      rw [← sum_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hb hδ
