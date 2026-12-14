import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private def cFun (k l : ℕ) : ℚ :=
  if l ≤ k then ((2 * k).choose (k - l) : ℚ) else 0

private def bFun (k l : ℕ) : ℚ :=
  (cFun k l - cFun k (l + 2)) / 4 ^ k

private lemma choose_two_step (n r : ℕ) :
    (n + 2).choose (r + 2) = n.choose (r + 2) + 2 * n.choose (r + 1) + n.choose r := by
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
  ring

private lemma cFun_succ_pos (k l : ℕ) (hl : 1 ≤ l) :
    cFun (k + 1) l = cFun k (l - 1) + 2 * cFun k l + cFun k (l + 1) := by
  unfold cFun
  by_cases h1 : l + 1 ≤ k
  · have h2 : l ≤ k := by omega
    have h3 : l - 1 ≤ k := by omega
    have h4 : l ≤ k + 1 := by omega
    rw [if_pos h4, if_pos h3, if_pos h2, if_pos h1]
    have hsub : k + 1 - l = (k - (l + 1)) + 2 := by omega
    have hsub1 : k - l = (k - (l + 1)) + 1 := by omega
    have hsub2 : k - (l - 1) = (k - (l + 1)) + 2 := by omega
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hsub, hsub1, hsub2, choose_two_step]
    push_cast
    ring
  · by_cases h2 : l ≤ k
    · have hlk : l = k := by omega
      subst hlk
      have h3 : l - 1 ≤ l := by omega
      have h4 : l ≤ l + 1 := by omega
      rw [if_pos h4, if_pos h3, if_pos (le_refl l), if_neg (by omega : ¬ l + 1 ≤ l)]
      rw [show l + 1 - l = 1 by omega, show l - (l - 1) = 1 by omega, Nat.sub_self,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      ring
    · by_cases h3 : l = k + 1
      · subst h3
        rw [if_pos (le_refl _), if_pos (by omega : k + 1 - 1 ≤ k),
          if_neg (by omega : ¬ k + 1 ≤ k), if_neg (by omega : ¬ k + 1 + 1 ≤ k)]
        rw [Nat.sub_self, show k - (k + 1 - 1) = 0 by omega,
          Nat.choose_zero_right, Nat.choose_zero_right]
        norm_num
      · rw [if_neg (by omega : ¬ l ≤ k + 1), if_neg (by omega : ¬ l - 1 ≤ k),
          if_neg h2, if_neg h1]
        norm_num

private lemma cFun_succ_zero (k : ℕ) :
    cFun (k + 1) 0 = 2 * cFun k 0 + 2 * cFun k 1 := by
  unfold cFun
  by_cases hk : 1 ≤ k
  · rw [if_pos (Nat.zero_le _), if_pos (Nat.zero_le _), if_pos hk]
    rw [Nat.sub_zero, Nat.sub_zero, show 2 * (k + 1) = 2 * k + 2 by omega,
      show k + 1 = (k - 1) + 2 by omega, choose_two_step]
    have hsym : (2 * k).choose ((k - 1) + 2) = (2 * k).choose (k - 1) := by
      have hle : k - 1 ≤ 2 * k := by omega
      have := Nat.choose_symm hle
      rw [show 2 * k - (k - 1) = (k - 1) + 2 by omega] at this
      exact this
    rw [hsym, show (k - 1) + 1 = k by omega]
    push_cast
    ring
  · have hk0 : k = 0 := by omega
    subst hk0
    norm_num

private lemma bFun_eq_zero_of_gt {k l : ℕ} (h : k < l) : bFun k l = 0 := by
  unfold bFun cFun
  rw [if_neg (by omega : ¬ l ≤ k), if_neg (by omega : ¬ l + 2 ≤ k)]
  norm_num

private lemma bFun_succ_pos (k l : ℕ) (hl : 1 ≤ l) :
    bFun (k + 1) l = (bFun k (l - 1) + 2 * bFun k l + bFun k (l + 1)) / 4 := by
  unfold bFun
  rw [cFun_succ_pos k l hl, cFun_succ_pos k (l + 2) (by omega)]
  have h1 : l + 2 - 1 = l + 1 := by omega
  have h2 : l + 2 + 1 = l + 3 := by omega
  have h3 : l - 1 + 2 = l + 1 := by omega
  rw [h1, h2, ← h3, pow_succ]
  ring

private lemma bFun_succ_zero (k : ℕ) :
    bFun (k + 1) 0 = (2 * bFun k 0 + bFun k 1) / 4 := by
  unfold bFun
  rw [cFun_succ_zero k, cFun_succ_pos k 2 (by omega), pow_succ]
  norm_num
  ring

private lemma v_mul_U (l : ℕ) :
    ((1 + Polynomial.X) * Polynomial.C (1 / 2 : ℚ)) * Polynomial.Chebyshev.U ℚ (l : ℤ) =
      Polynomial.C (1 / 4 : ℚ) *
        (Polynomial.Chebyshev.U ℚ ((l + 1 : ℕ) : ℤ) +
          2 * Polynomial.Chebyshev.U ℚ (l : ℤ) +
          Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1)) := by
  have hrec := Polynomial.Chebyshev.U_add_one ℚ (l : ℤ)
  have h2X : 2 * Polynomial.X * Polynomial.Chebyshev.U ℚ (l : ℤ) =
      Polynomial.Chebyshev.U ℚ ((l : ℤ) + 1) + Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1) := by
    linear_combination -hrec
  have hC1 : Polynomial.C (1 / 2 : ℚ) = 2 * Polynomial.C (1 / 4 : ℚ) := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  have hC4 : (4 : Polynomial ℚ) * Polynomial.C (1 / 4 : ℚ) = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  have hcast : ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 := by push_cast; rfl
  rw [hcast]
  calc ((1 + Polynomial.X) * Polynomial.C (1 / 2 : ℚ)) * Polynomial.Chebyshev.U ℚ (l : ℤ)
      = Polynomial.C (1 / 4 : ℚ) *
          (2 * Polynomial.Chebyshev.U ℚ (l : ℤ) +
            2 * Polynomial.X * Polynomial.Chebyshev.U ℚ (l : ℤ)) := by
        rw [hC1]; ring
    _ = Polynomial.C (1 / 4 : ℚ) *
          (Polynomial.Chebyshev.U ℚ ((l : ℤ) + 1) +
            2 * Polynomial.Chebyshev.U ℚ (l : ℤ) +
            Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1)) := by
        rw [h2X]; ring

private lemma v_pow_eq_sum_U (k : ℕ) :
    ((1 + Polynomial.X) * Polynomial.C (1 / 2 : ℚ)) ^ k =
      Finset.sum (Finset.range (k + 1))
        (fun l => Polynomial.C (bFun k l) * Polynomial.Chebyshev.U ℚ (l : ℤ)) := by
  let v : Polynomial ℚ := (1 + Polynomial.X) * Polynomial.C (1 / 2 : ℚ)
  induction k with
  | zero =>
    simp [bFun, cFun]
  | succ k ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ l ∈ Finset.range (k + 1),
        v * (Polynomial.C (bFun k l) * Polynomial.Chebyshev.U ℚ (l : ℤ)) =
          Polynomial.C (bFun k l / 4) * Polynomial.Chebyshev.U ℚ ((l + 1 : ℕ) : ℤ) +
          Polynomial.C (2 * bFun k l / 4) * Polynomial.Chebyshev.U ℚ (l : ℤ) +
          Polynomial.C (bFun k l / 4) * Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1) := by
      intro l _
      have hv := v_mul_U l
      have h1 : v * (Polynomial.C (bFun k l) * Polynomial.Chebyshev.U ℚ (l : ℤ)) =
          Polynomial.C (bFun k l) * (v * Polynomial.Chebyshev.U ℚ (l : ℤ)) := by ring
      rw [h1, hv]
      have hq1 : Polynomial.C (bFun k l) * Polynomial.C (1 / 4 : ℚ) = Polynomial.C (bFun k l / 4) := by
        rw [← map_mul]; ring_nf
      have hq2 : Polynomial.C (bFun k l) * Polynomial.C (1 / 4 : ℚ) * 2 =
          Polynomial.C (2 * bFun k l / 4) := by
        rw [← Polynomial.C_ofNat, ← map_mul, ← map_mul]; ring_nf
      calc Polynomial.C (bFun k l) *
            (Polynomial.C (1 / 4 : ℚ) *
              (Polynomial.Chebyshev.U ℚ ((l + 1 : ℕ) : ℤ) +
                2 * Polynomial.Chebyshev.U ℚ (l : ℤ) +
                Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1)))
          = (Polynomial.C (bFun k l) * Polynomial.C (1 / 4 : ℚ)) *
              Polynomial.Chebyshev.U ℚ ((l + 1 : ℕ) : ℤ) +
            (Polynomial.C (bFun k l) * Polynomial.C (1 / 4 : ℚ) * 2) *
              Polynomial.Chebyshev.U ℚ (l : ℤ) +
            (Polynomial.C (bFun k l) * Polynomial.C (1 / 4 : ℚ)) *
              Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1) := by ring
        _ = _ := by rw [hq2, hq1]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Reindex the three sums onto Finset.range (k + 2)
    have hS1 : ∑ l ∈ Finset.range (k + 1),
        Polynomial.C (bFun k l / 4) * Polynomial.Chebyshev.U ℚ ((l + 1 : ℕ) : ℤ) =
        ∑ l ∈ Finset.range (k + 2),
          Polynomial.C (if 1 ≤ l then bFun k (l - 1) / 4 else 0) *
            Polynomial.Chebyshev.U ℚ (l : ℤ) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hS2 : ∑ l ∈ Finset.range (k + 1),
        Polynomial.C (2 * bFun k l / 4) * Polynomial.Chebyshev.U ℚ (l : ℤ) =
        ∑ l ∈ Finset.range (k + 2),
          Polynomial.C (2 * bFun k l / 4) * Polynomial.Chebyshev.U ℚ (l : ℤ) := by
      symm
      rw [Finset.sum_range_succ, bFun_eq_zero_of_gt (by omega : k < k + 1)]
      simp
    have hS3 : ∑ l ∈ Finset.range (k + 1),
        Polynomial.C (bFun k l / 4) * Polynomial.Chebyshev.U ℚ ((l : ℤ) - 1) =
        ∑ l ∈ Finset.range (k + 2),
          Polynomial.C (bFun k (l + 1) / 4) * Polynomial.Chebyshev.U ℚ (l : ℤ) := by
      rw [Finset.sum_range_succ']
      have hneg1 : Polynomial.Chebyshev.U ℚ ((0 : ℕ) - 1 : ℤ) = 0 := by
        simpa using Polynomial.Chebyshev.U_neg_one ℚ
      rw [hneg1, mul_zero, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [bFun_eq_zero_of_gt (by omega : k < k + 1), bFun_eq_zero_of_gt (by omega : k < k + 2)]
      simp only [zero_div, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hcast : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
      rw [hcast]
    rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_mul, ← add_mul, ← map_add, ← map_add]
    congr 2
    by_cases hl : 1 ≤ l
    · rw [if_pos hl, bFun_succ_pos k l hl]
      ring
    · have hl0 : l = 0 := by omega
      subst hl0
      rw [if_neg (by omega : ¬ 1 ≤ 0), bFun_succ_zero k]
      ring

theorem Conjectures.Tfc.V2F5 : (by
    classical
    exact
      let c : ℕ → ℕ → ℚ := fun k l => if l ≤ k then ((2*k).choose (k-l) : ℚ) else 0
      let b : ℕ → ℕ → ℚ := fun k l => (c k l - c k (l+2)) / 4^k
      let B : ℕ → ℚ := fun l => (Finset.sum (Finset.range 6) (fun j => (Nat.choose 5 j : ℚ) * 8^j * b (4+j) l))/12^5
      let v : Polynomial ℚ := (1 + Polynomial.X) * Polynomial.C (1/2 : ℚ)
      let y : Polynomial ℚ := (1+Polynomial.C (8 : ℚ)*v)*Polynomial.C (1/12 : ℚ)
      (∀ k : ℕ, v^k = Finset.sum (Finset.range (k+1)) (fun l => Polynomial.C (b k l) * Polynomial.Chebyshev.U ℚ (l:ℤ))) ∧
      v^4*y^5 = Finset.sum (Finset.range 10) (fun l => Polynomial.C (B l) * Polynomial.Chebyshev.U ℚ (l:ℤ)) ∧
      (Polynomial.C 5*v*y^3).natDegree ≤ 4 ∧ y.natDegree ≤ 1 ∧
      (∀ l, 10 ≤ l → B l = 0) ∧ (∀ l, 0 ≤ B l) ∧
      B 7 + B 8 + B 9 = 7077888 / (248832*262144) ∧
      Real.sqrt ((B 7:ℝ)^2+(B 8:ℝ)^2+(B 9:ℝ)^2) < 1/8000) := by
  intro c b B v y
  have h1 : ∀ k : ℕ, v ^ k = Finset.sum (Finset.range (k + 1))
      (fun l => Polynomial.C (b k l) * Polynomial.Chebyshev.U ℚ (l : ℤ)) :=
    fun k => v_pow_eq_sum_U k
  have hB_zero : ∀ l, 10 ≤ l → B l = 0 := by
    intro l hl
    simp only [B]
    have hsum : Finset.sum (Finset.range 6) (fun j => (Nat.choose 5 j : ℚ) * 8 ^ j * b (4 + j) l) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j < 6 := Finset.mem_range.mp hj
      have hb0 : b (4 + j) l = 0 := bFun_eq_zero_of_gt (by omega)
      rw [hb0, mul_zero]
    rw [hsum, zero_div]
  have h2 : v ^ 4 * y ^ 5 = Finset.sum (Finset.range 10)
      (fun l => Polynomial.C (B l) * Polynomial.Chebyshev.U ℚ (l : ℤ)) := by
    have hy5 : y ^ 5 = Polynomial.C (1 / 12 ^ 5 : ℚ) * (Polynomial.C (8 : ℚ) * v + 1) ^ 5 := by
      have h12 : (Polynomial.C (1 / 12 : ℚ)) ^ 5 = Polynomial.C (1 / 12 ^ 5 : ℚ) := by
        rw [← map_pow]; congr 1; norm_num
      change ((1 + Polynomial.C (8 : ℚ) * v) * Polynomial.C (1 / 12 : ℚ)) ^ 5 = _
      rw [mul_pow, h12, add_comm (1 : Polynomial ℚ), mul_comm]
    rw [hy5, add_pow]
    simp only [one_pow, mul_one, mul_pow]
    rw [Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range 6,
        v ^ 4 * (Polynomial.C (1 / 12 ^ 5 : ℚ) *
          (Polynomial.C (8 : ℚ) ^ j * v ^ j * (Nat.choose 5 j : Polynomial ℚ))) =
        ∑ l ∈ Finset.range 10,
          Polynomial.C (((Nat.choose 5 j : ℚ) * 8 ^ j * b (4 + j) l) / 12 ^ 5) *
            Polynomial.Chebyshev.U ℚ (l : ℤ) := by
      intro j hj
      have hj' : j < 6 := Finset.mem_range.mp hj
      have hpow : v ^ 4 * (Polynomial.C (1 / 12 ^ 5 : ℚ) *
          (Polynomial.C (8 : ℚ) ^ j * v ^ j * (Nat.choose 5 j : Polynomial ℚ))) =
          Polynomial.C ((Nat.choose 5 j : ℚ) * 8 ^ j / 12 ^ 5) * v ^ (4 + j) := by
        have hC : Polynomial.C (1 / 12 ^ 5 : ℚ) * Polynomial.C (8 : ℚ) ^ j *
            (Nat.choose 5 j : Polynomial ℚ) =
            Polynomial.C ((Nat.choose 5 j : ℚ) * 8 ^ j / 12 ^ 5) := by
          rw [← map_pow, ← Polynomial.C_eq_natCast, ← map_mul, ← map_mul]
          congr 1; ring
        rw [pow_add, ← hC]; ring
      rw [hpow, h1 (4 + j), Finset.mul_sum]
      have hsub : Finset.sum (Finset.range (4 + j + 1))
          (fun l => Polynomial.C ((Nat.choose 5 j : ℚ) * 8 ^ j / 12 ^ 5) *
            (Polynomial.C (b (4 + j) l) * Polynomial.Chebyshev.U ℚ (l : ℤ))) =
          Finset.sum (Finset.range 10)
          (fun l => Polynomial.C ((Nat.choose 5 j : ℚ) * 8 ^ j / 12 ^ 5) *
            (Polynomial.C (b (4 + j) l) * Polynomial.Chebyshev.U ℚ (l : ℤ))) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_
        have hgt : 4 + j < l := by
          simp only [Finset.mem_range] at hl; omega
        have hb0 : b (4 + j) l = 0 := bFun_eq_zero_of_gt hgt
        simp [hb0]
      rw [hsub]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← map_mul]
      congr 2; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    simp only [B, div_eq_mul_inv, Finset.sum_mul]
  have hy_deg : y.natDegree ≤ 1 := by
    dsimp only [y, v]
    compute_degree!
  have hvy_deg : (Polynomial.C 5 * v * y ^ 3).natDegree ≤ 4 := by
    have hv_deg : v.natDegree ≤ 1 := by
      dsimp only [v]; compute_degree!
    calc (Polynomial.C (5 : ℚ) * v * y ^ 3).natDegree
        ≤ (Polynomial.C (5 : ℚ) * v).natDegree + (y ^ 3).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (5 : ℚ)).natDegree + v.natDegree) + 3 * y.natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      _ ≤ (0 + 1) + 3 * 1 := by
          have := Polynomial.natDegree_C (5 : ℚ); omega
      _ = 4 := rfl
  have hB_nonneg : ∀ l, 0 ≤ B l := by
    have hchoose_mono : ∀ k r : ℕ, r < k → (2 * k).choose r ≤ (2 * k).choose (r + 1) := by
      intro k r hr
      have hEq : (2 * k).choose (r + 1) * (r + 1) = (2 * k).choose r * (2 * k - r) := by
        have := Nat.choose_succ_right_eq (2 * k) r
        linarith
      have hle : r + 1 ≤ 2 * k - r := by omega
      have hmul : (2 * k).choose r * (r + 1) ≤ (2 * k).choose (r + 1) * (r + 1) := by
        rw [hEq]
        exact Nat.mul_le_mul_left _ hle
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)
    have hb_nn : ∀ k l : ℕ, 0 ≤ b k l := by
      intro k l
      dsimp only [b, c]
      refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
      by_cases h2 : l + 2 ≤ k
      · have h1 : l ≤ k := by omega
        rw [if_pos h2, if_pos h1]
        have hm1 := hchoose_mono k (k - (l + 2)) (by omega)
        have hm2 := hchoose_mono k (k - (l + 2) + 1) (by omega)
        have heq : k - (l + 2) + 1 + 1 = k - l := by omega
        rw [heq] at hm2
        exact_mod_cast le_trans hm1 hm2
      · rw [if_neg h2]
        split_ifs <;> positivity
    intro l
    dsimp only [B]
    refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
    exact mul_nonneg (by positivity) (hb_nn (4 + j) l)
  have h53 : Nat.choose 5 3 = 10 := by decide
  have h182 : Nat.choose 18 2 = 153 := by decide
  have hB7 : B 7 = 389 / 3981312 := by
    norm_num [B, b, c, Finset.sum_range_succ, h53, h182]
  have hB8 : B 8 = 41 / 3981312 := by
    norm_num [B, b, c, Finset.sum_range_succ]
  have hB9 : B 9 = 1 / 1990656 := by
    norm_num [B, b, c, Finset.sum_range_succ]
  have hB_sum : B 7 + B 8 + B 9 = 7077888 / (248832 * 262144) := by
    rw [hB7, hB8, hB9]; norm_num
  have hB_sqrt : Real.sqrt ((B 7 : ℝ) ^ 2 + (B 8 : ℝ) ^ 2 + (B 9 : ℝ) ^ 2) < 1 / 8000 := by
    rw [Real.sqrt_lt' (by norm_num), hB7, hB8, hB9]
    norm_num
  exact ⟨h1, h2, hvy_deg, hy_deg, hB_zero, hB_nonneg, hB_sum, hB_sqrt⟩
