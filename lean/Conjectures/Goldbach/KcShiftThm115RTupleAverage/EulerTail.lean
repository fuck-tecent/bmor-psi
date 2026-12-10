import Conjectures.Goldbach.KcShiftThm115RTupleAverage.EulerFactors
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TupleDiscriminant

open Finset Filter

namespace KcShiftTuple

private theorem inv_sq_tail (w : ℕ) (hw : 0 < w) (M : ℕ) :
    ∑ n ∈ range M, (if w < n then (1 : ℝ) / (n : ℝ)^2 else 0) ≤ 1 / (w : ℝ) := by
  have h (k : ℕ) (hk : w ≤ k) :
      ∑ n ∈ range (k+1), (if w < n then (1 : ℝ) / (n : ℝ)^2 else 0) ≤
        1 / (w : ℝ) - 1 / (k : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact sum_nonpos fun n hn => by simp [Nat.not_lt.mpr (Nat.lt_succ_iff.mp (mem_range.mp hn))]
    | succ k hk ih =>
      rw [sum_range_succ]
      simp only [Nat.lt_succ_of_le hk, ↓reduceIte, Nat.cast_add_one]
      have kpos : (0 : ℝ) < k := by exact_mod_cast hw.trans_le hk
      have hdiff : (1 : ℝ) / ((k : ℝ)+1)^2 ≤ 1/(k : ℝ) - 1/((k : ℝ)+1) := by
        field_simp
        nlinarith
      linarith
  by_cases hM : w < M
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hw.trans hM))
    have hb := h k (by omega)
    exact hb.trans (sub_le_self _ (by positivity))
  · refine (sum_nonpos fun n hn => ?_).trans (by positivity)
    simp [show ¬w < n by have := mem_range.mp hn; omega]

/-- The infinite Euler product beyond w, with an error uniform over all tuples
of height polynomial in w. The coefficient height enters only via K. -/
theorem tuple_euler_tail_with_prefixes {r w K : ℕ} (hw : 1 < w) {N : ℤ} (hN : N ≠ 0)
    (hNw : N.natAbs ≤ w) {a : Fin r → ℕ} (ha : ∀ i, 0 < a i) (hi : Function.Injective a)
    (hheight : tupleDiscriminant N a ≤ w ^ K) :
    let H := (2 : ℝ)^(r+1) * (((r : ℝ)+1)^2 + r*K) / w
    let F := fun p : ℕ => if w < p then tupleFactor N a p else 1
    (Multipliable F ∧ |(∏' p, F p) - 1| ≤ Real.exp H - 1) ∧
      ∀ M : ℕ, |(∏ p ∈ range M, F p) - 1| ≤ Real.exp H - 1 := by
  classical
  intro H F
  let D := tupleDiscriminant N a
  let B := D.primeFactors.filter (fun p => w < p)
  let A := (2 : ℝ)^(r+1)
  have hD : 0 < D := discriminant_pos hN ha hi
  have hB : B.card ≤ K := large_prime_factor_count hw hD.ne' hheight
  have hwpos : 0 < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let t := fun n : ℕ => if w < n then (1 : ℝ) / (n : ℝ)^2 else 0
  have hpoint (n : ℕ) : ‖F n - 1‖ ≤ A * ((r : ℝ)+1)^2 * t n +
      (if n ∈ B then A * r / w else 0) := by
    have ht : 0 ≤ t n := by dsimp [t]; split <;> positivity
    have hbase : 0 ≤ A * ((r : ℝ)+1)^2 * t n := by positivity
    by_cases hn : w < n ∧ n.Prime
    · obtain ⟨hwn,hp⟩ := hn
      have hnN : ¬(n : ℤ) ∣ N := fun h => hwn.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.mpr hN) (Int.ofNat_dvd_left.mp h)).trans hNw)
      have hrc := root_count_le hp N a hnN
      have hf := tuple_factor_bound hp N a hrc
      simp only [F, t, hwn, ↓reduceIte, Real.norm_eq_abs]
      by_cases hbad : n ∈ B
      · simp only [hbad, ↓reduceIte]
        have hn' : (w : ℝ) ≤ n := by exact_mod_cast hwn.le
        have h1 : ((r : ℝ) - (roots N a n).card) / n ≤ (r : ℝ) / w :=
          (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) hwpos hn')
        change _ ≤ A * _ at hf
        refine hf.trans ?_
        rw [mul_add]
        calc _ ≤ A * (((r : ℝ)+1)^2 / (n : ℝ)^2) + A * ((r : ℝ)/w) := by
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hA)
             _ = _ := by ring
      · have hd : ¬n ∣ D := fun hd => hbad (mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hD.ne'⟩,hwn⟩)
        have hc := roots_off_discriminant hp N a hd
        rw [hc, sub_self, zero_div, add_zero] at hf
        simpa [A,hbad,div_eq_mul_inv,mul_assoc] using hf
    · have he : F n = 1 := by
        dsimp [F]
        split_ifs with h
        · have hnp : ¬ n.Prime := fun hp => hn ⟨h,hp⟩
          simp [tupleFactor, hnp]
        · rfl
      rw [he, sub_self, norm_zero]
      split <;> positivity
  have hsum (M : ℕ) : ∑ n ∈ range M, ‖F n - 1‖ ≤ H := by
    have hs := sum_le_sum (fun n (_ : n ∈ range M) => hpoint n)
    rw [sum_add_distrib, ← mul_sum] at hs
    have hcard : ((range M).filter (fun n => n ∈ B)).card ≤ K :=
      (card_le_card (fun n (hn : n ∈ (range M).filter (fun n => n ∈ B)) =>
        (mem_filter.mp hn).2)).trans hB
    have hb : (∑ n ∈ range M, if n ∈ B then A * r / w else 0) ≤ K * (A * r / w) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have ht := inv_sq_tail w (by omega) M
    refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left ht
      (mul_nonneg hA (sq_nonneg _))) hb).trans_eq ?_)
    dsimp [H,A]; ring
  have hs := summable_of_sum_range_le (fun n => norm_nonneg (F n - 1)) hsum
  have hmult : Multipliable F := by
    simpa only [add_sub_cancel] using
      (multipliable_one_add_of_summable (f := fun n => F n - 1) hs)
  have hfin (M : ℕ) : |(∏ n ∈ range M, F n) - 1| ≤ Real.exp H - 1 := by
    have h := (range M).norm_prod_one_add_sub_one_le (fun n => F n - 1)
    simp only [add_sub_cancel, Real.norm_eq_abs] at h
    exact h.trans (sub_le_sub_right (Real.exp_le_exp.mpr (hsum M)) _)
  refine ⟨⟨hmult,?_⟩,hfin⟩
  exact le_of_tendsto ((hmult.hasProd.comp tendsto_finset_range).sub_const 1).abs
    (Eventually.of_forall hfin)

theorem tuple_euler_tail {r w K : ℕ} (hw : 1 < w) {N : ℤ} (hN : N ≠ 0)
    (hNw : N.natAbs ≤ w) {a : Fin r → ℕ} (ha : ∀ i, 0 < a i) (hi : Function.Injective a)
    (hheight : tupleDiscriminant N a ≤ w ^ K) :
    let H := (2 : ℝ)^(r+1) * (((r : ℝ)+1)^2 + r*K) / w
    let F := fun p : ℕ => if w < p then tupleFactor N a p else 1
    Multipliable F ∧ |(∏' p, F p) - 1| ≤ Real.exp H - 1 :=
  (tuple_euler_tail_with_prefixes hw hN hNw ha hi hheight).1

end KcShiftTuple
