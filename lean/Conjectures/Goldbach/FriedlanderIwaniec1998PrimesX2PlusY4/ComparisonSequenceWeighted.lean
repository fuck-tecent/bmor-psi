import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComparisonSequence

/-!
# Weighted Comparison Sequence for Friedlander-Iwaniec (1998)

We define the weighted comparison sequence
`fiCompWeight n = (3 * fiIntegral / Real.pi) * (fiModelWeight n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)`
and prove by elementary Abel summation:
1. Exact Type I asymptotic on odd squarefree moduli `d` matching `fiLocalDensity d * fiMainScale x`
   with error `O((rho d * tau d / sqrt d) * x^(1/4) * (log x + 1) + rho d * tau d)`.
2. Reduction of the prime-weighted asymptotic
   `∑_{n ≤ x} fiCompWeight n * Λ(n) = (cFI + o(1)) * x^(3/4)`
   to the Prime Number Theorem in arithmetic progressions mod 4 (`ψ(x; 4, 1) = (1/2 + o(1)) * x`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- Weighted comparison sequence matching both the total mass `fiMainScale x` and local density
`fiLocalDensity d` of `fiOddRep`. -/
noncomputable def fiCompWeight (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (3 * fiIntegral / Real.pi) * (fiModelWeight n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)

lemma fiCompWeight_nonneg (n : ℕ) : 0 ≤ fiCompWeight n := by
  unfold fiCompWeight
  split_ifs with h
  · exact le_rfl
  · have hI : 0 ≤ fiIntegral := fiIntegral_pos.le
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity

lemma fiCompWeight_zero : fiCompWeight 0 = 0 := by
  unfold fiCompWeight; simp

lemma fiCompWeight_of_pos {n : ℕ} (hn : 1 ≤ n) :
    fiCompWeight n = (3 * fiIntegral / Real.pi) * (fiModelWeight n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
  unfold fiCompWeight
  rw [if_neg (by omega)]

lemma fiIntegral_le_one : fiIntegral ≤ 1 := by
  have h1 := (cFI_riemann_bounds 1 (by norm_num)).2
  simp only [Nat.cast_one, one_div, inv_one, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, zero_div, zero_pow (by norm_num : 4 ≠ 0), sub_zero, Real.sqrt_one,
    mul_one] at h1
  unfold cFI at h1
  have h4pi : (0 : ℝ) < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  nlinarith

/-- Elementary summation by parts on `Finset.Icc 1 N`. -/
lemma sum_Icc_mul_eq_abel {N : ℕ} (hN : 1 ≤ N) (a f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, a n * f n =
      (∑ k ∈ Finset.Icc 1 N, a k) * f N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f n - f (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_m : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc_succ, Finset.sum_insert hnotmem, ih, Finset.sum_insert hnotmem]
    have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hm_sub]
    have hrhs_split : ∑ n ∈ Finset.Icc 1 m, (∑ k ∈ Finset.Icc 1 n, a k) * (f n - f (n + 1)) =
        (∑ k ∈ Finset.Icc 1 m, a k) * (f m - f (m + 1)) +
        ∑ n ∈ Finset.Icc 1 (m - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f n - f (n + 1)) := by
      conv_lhs => rw [hIcc_m]
      rw [Finset.sum_insert hnotmem_m]
    rw [hrhs_split]
    ring

/-! ### Elementary power-difference inequalities for Abel summation -/

/-- `(n + 1)^(3/4) - n^(3/4) ≤ (3/4) * n^(-1/4)` for `n ≥ 1`. -/
private lemma rpow_three_quarters_sub_le (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4) ≤
      (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  set v : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n + 1)) _
  have hu4 : u ^ 4 = (n : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hv4 : v ^ 4 = (n : ℝ) + 1 := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu3 : u ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hv3 : v ^ 3 = ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hneg : (n : ℝ) ^ (-(1 : ℝ) / 4) = u⁻¹ := by
    dsimp only [u]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le]
  rw [← hu3, ← hv3, hneg]
  have huv : u ≤ v := by
    dsimp only [u, v]
    exact Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)
  -- Since v >= u > 0: 4 * u * (v^3 - u^3) <= 3 * (v^4 - u^4) = 3
  -- Proof: 3*(v^4 - u^4) - 4*u*(v^3 - u^3) = (v - u)^2 * (3*v^2 + 2*u*v + u^2) >= 0
  have hpoly : 4 * u * (v ^ 3 - u ^ 3) ≤ 3 * (v ^ 4 - u ^ 4) := by
    have hdiff : 3 * (v ^ 4 - u ^ 4) - 4 * u * (v ^ 3 - u ^ 3) =
        (v - u) ^ 2 * (3 * v ^ 2 + 2 * u * v + u ^ 2) := by ring
    have hnn : 0 ≤ (v - u) ^ 2 * (3 * v ^ 2 + 2 * u * v + u ^ 2) := by positivity
    linarith
  have hvu4 : v ^ 4 - u ^ 4 = 1 := by linarith
  rw [hvu4, mul_one] at hpoly
  rw [show (3 / 4 : ℝ) * u⁻¹ = 3 / (4 * u) by ring, le_div_iff₀ (by positivity)]
  linarith

/-- `(3/4) * (n + 1)^(-1/4) ≤ (n + 1)^(3/4) - n^(3/4)` for `n ≥ 1`. -/
private lemma le_rpow_three_quarters_sub (n : ℕ) (hn : 1 ≤ n) :
    (3 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤
      ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  set v : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hn1_pos _
  have hu4 : u ^ 4 = (n : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hv4 : v ^ 4 = (n : ℝ) + 1 := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num
  have hu3 : u ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hv3 : v ^ 3 = ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num
  have hneg : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) = v⁻¹ := by
    dsimp only [v]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn1_pos.le]
  rw [← hu3, ← hv3, hneg]
  -- 4 * v * (v^3 - u^3) - 3 * (v^4 - u^4) = (v - u)^2 * (v^2 + 2*u*v + 3*u^2) >= 0
  have hpoly : 3 * (v ^ 4 - u ^ 4) ≤ 4 * v * (v ^ 3 - u ^ 3) := by
    have hdiff : 4 * v * (v ^ 3 - u ^ 3) - 3 * (v ^ 4 - u ^ 4) =
        (v - u) ^ 2 * (v ^ 2 + 2 * u * v + 3 * u ^ 2) := by ring
    have hnn : 0 ≤ (v - u) ^ 2 * (v ^ 2 + 2 * u * v + 3 * u ^ 2) := by positivity
    linarith
  have hvu4 : v ^ 4 - u ^ 4 = 1 := by linarith
  rw [hvu4, mul_one] at hpoly
  rw [show (3 / 4 : ℝ) * v⁻¹ = 3 / (4 * v) by ring, div_le_iff₀ (by positivity)]
  linarith

/-- Sandwich bound `|∑_{n=1}^N n^(-1/4) - (4/3) * N^(3/4)| ≤ 2` for `N ≥ 1`. -/
lemma abs_sum_rpow_neg_quarter_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) -
        (4 / 3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)| ≤ 2 := by
  have hlower : (4 / 3 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - 4 / 3 ≤
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have htele : ∑ n ∈ Finset.Icc 1 N,
          (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) =
        ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - 1 := by
      induction N, hN using Nat.le_induction with
      | base => simp; norm_num
      | succ m hm ih =>
        have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        ring
    have hsum : ∑ n ∈ Finset.Icc 1 N,
          (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) ≤
        (3 / 4 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun n hn => rpow_three_quarters_sub_le n (Finset.mem_Icc.mp hn).1)
    linarith
  have hupper : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) ≤
      (4 / 3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) + 1 := by
    by_cases hN1 : N = 1
    · subst hN1; simp; norm_num
    · have hN2 : 2 ≤ N := by omega
      have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [Nat.cast_one, Real.one_rpow]
      have hshift : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(1 : ℝ) / 4) =
          ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn
          congr 1; exact_mod_cast (by omega : n = n - 1 + 1)
      rw [hshift]
      have htele : ∑ n ∈ Finset.Icc 1 (N - 1),
            (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) =
          (N : ℝ) ^ ((3 : ℝ) / 4) - 1 := by
        have hM : 1 ≤ N - 1 := by omega
        have hbase : ∀ M : ℕ, 1 ≤ M →
            ∑ n ∈ Finset.Icc 1 M,
              (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) =
            ((M + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - 1 := by
          intro M hM1
          induction M, hM1 using Nat.le_induction with
          | base => simp; norm_num
          | succ m hm ih =>
            have hsp2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
            ring
        have hres := hbase (N - 1) hM
        rw [Nat.sub_add_cancel (by omega)] at hres
        exact hres
      have hsum : (3 / 4 : ℝ) * ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤
          ∑ n ∈ Finset.Icc 1 (N - 1),
            (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun n hn => le_rpow_three_quarters_sub n (Finset.mem_Icc.mp hn).1)
      linarith
  have hN_le : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast Nat.le_succ N) (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- Elementary difference bound `0 ≤ n^(-1/4) - (n + 1)^(-1/4) ≤ (1/4) * n^(-5/4)`. -/
private lemma rpow_neg_quarter_sub_le (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ∧
    (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  set v : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hn1_pos _
  have huv : u ≤ v := Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)
  have hu4 : u ^ 4 = (n : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hv4 : v ^ 4 = (n : ℝ) + 1 := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num
  have h1 : (n : ℝ) ^ (-(1 : ℝ) / 4) = u⁻¹ := by
    dsimp only [u]; rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le]
  have h2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) = v⁻¹ := by
    dsimp only [v]; rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn1_pos.le]
  have h5 : (n : ℝ) ^ (-(5 : ℝ) / 4) = (u ^ 5)⁻¹ := by
    dsimp only [u]
    rw [show (-(5 : ℝ) / 4) = -((5 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [h1, h2, h5]
  constructor
  · have : v⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos huv
    linarith
  · -- u⁻¹ - v⁻¹ = (v - u) / (u * v), and 1 = v^4 - u^4 = (v - u) * (v^3 + v^2*u + v*u^2 + u^3) >= 4 * u^3 * (v - u)
    have hvu4 : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = 1 := by
      have : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = v ^ 4 - u ^ 4 := by ring
      linarith
    have hge4 : 4 * u ^ 3 ≤ v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 := by
      have h1 : u ^ 2 ≤ v ^ 2 := by nlinarith
      have h2 : u ^ 3 ≤ v ^ 3 := by nlinarith
      nlinarith
    have hvmu : 4 * u ^ 3 * (v - u) ≤ 1 := by nlinarith
    have hsub : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp
    rw [hsub, show (1 / 4 : ℝ) * (u ^ 5)⁻¹ = 1 / (4 * u ^ 5) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : (v - u) * (4 * u ^ 5) = (4 * u ^ 3 * (v - u)) * u ^ 2 := by ring
    have hu2 : u ^ 2 ≤ u * v := by nlinarith
    nlinarith

/-- Elementary upper bound `∑_{n=1}^N n^(-3/4) ≤ 4 * N^(1/4)` for `N ≥ 1`. -/
private lemma sum_rpow_neg_three_quarters_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 4) - ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      set v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
      set u : ℝ := ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
      have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
      have huv : u ≤ v := Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.sub_le n 1) (by norm_num)
      have hv4 : v ^ 4 = (n : ℝ) := by
        dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hu4 : u ^ 4 = (n : ℝ) - 1 := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        rw [this]; norm_num
      have hneg3 : (n : ℝ) ^ (-(3 : ℝ) / 4) = (v ^ 3)⁻¹ := by
        dsimp only [v]
        rw [show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [hneg3, inv_eq_one_div, div_le_iff₀ (by positivity)]
      -- 1 = v^4 - u^4 = (v - u) * (v^3 + v^2*u + v*u^2 + u^3) <= 4 * v^3 * (v - u)
      have hvu4 : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = 1 := by
        have : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = v ^ 4 - u ^ 4 := by ring
        linarith
      have hle4 : v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 ≤ 4 * v ^ 3 := by
        have h1 : u ^ 2 ≤ v ^ 2 := by nlinarith
        have h2 : u ^ 3 ≤ v ^ 3 := by nlinarith
        nlinarith
      nlinarith
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(3 : ℝ) / 4)
      ≤ ∑ n ∈ Finset.Icc 1 N,
          4 * ((n : ℝ) ^ ((1 : ℝ) / 4) - ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
        Finset.sum_le_sum (fun n hn => hstep n (Finset.mem_Icc.mp hn).1)
    _ = 4 * ∑ n ∈ Finset.Icc 1 N,
          ((n : ℝ) ^ ((1 : ℝ) / 4) - ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [Finset.mul_sum]
    _ = 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        congr 1
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          simp only [Nat.add_sub_cancel]
          ring

/-- Elementary upper bound `∑_{n=1}^N n^(-5/4) ≤ 5` for `N ≥ 1`. -/
private lemma sum_rpow_neg_five_quarters_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(5 : ℝ) / 4) ≤ 5 := by
  by_cases hN1 : N = 1
  · subst hN1; simp
  · have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.cast_one, Real.one_rpow]
    have hstep : ∀ n : ℕ, 2 ≤ n →
        (n : ℝ) ^ (-(5 : ℝ) / 4) ≤
          4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - (n : ℝ) ^ (-(1 : ℝ) / 4)) := by
      intro n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      set v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
      set u : ℝ := ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
      have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
      have huv : u ≤ v := Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.sub_le n 1) (by norm_num)
      have hv4 : v ^ 4 = (n : ℝ) := by
        dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hu4 : u ^ 4 = (n : ℝ) - 1 := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [this]; norm_num
      have h1 : ((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) = u⁻¹ := by
        dsimp only [u]; rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hm_pos.le]
      have h2 : (n : ℝ) ^ (-(1 : ℝ) / 4) = v⁻¹ := by
        dsimp only [v]; rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le]
      have h5 : (n : ℝ) ^ (-(5 : ℝ) / 4) = (v ^ 5)⁻¹ := by
        dsimp only [v]
        rw [show (-(5 : ℝ) / 4) = -((5 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [h1, h2, h5]
      have hsub : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp
      rw [hsub, inv_eq_one_div, show 4 * ((v - u) / (u * v)) = (4 * (v - u)) / (u * v) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hvu4 : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = 1 := by
        have : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = v ^ 4 - u ^ 4 := by ring
        linarith
      have hle4 : v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 ≤ 4 * v ^ 3 := by
        have h1 : u ^ 2 ≤ v ^ 2 := by nlinarith
        have h2 : u ^ 3 ≤ v ^ 3 := by nlinarith
        nlinarith
      have h4v : 1 ≤ 4 * v ^ 3 * (v - u) := by nlinarith
      have huv2 : u * v ≤ v ^ 2 := by nlinarith
      nlinarith
    have hsum_le : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(5 : ℝ) / 4) ≤ 4 := by
      calc ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(5 : ℝ) / 4)
          ≤ ∑ n ∈ Finset.Icc 2 N,
              4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - (n : ℝ) ^ (-(1 : ℝ) / 4)) :=
            Finset.sum_le_sum (fun n hn => hstep n (Finset.mem_Icc.mp hn).1)
        _ = 4 * ∑ n ∈ Finset.Icc 2 N,
              (((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - (n : ℝ) ^ (-(1 : ℝ) / 4)) := by
            rw [Finset.mul_sum]
        _ = 4 * (1 - (N : ℝ) ^ (-(1 : ℝ) / 4)) := by
            congr 1
            have htele : ∀ M : ℕ, 2 ≤ M →
                ∑ n ∈ Finset.Icc 2 M,
                  (((n - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - (n : ℝ) ^ (-(1 : ℝ) / 4)) =
                1 - (M : ℝ) ^ (-(1 : ℝ) / 4) := by
              intro M hM2
              induction M, hM2 using Nat.le_induction with
              | base =>
                simp only [Finset.Icc_self, Finset.sum_singleton]
                norm_num
              | succ m hm ih =>
                have hsp2 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
                have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
                rw [hsub]
                ring
            exact htele N (by omega)
        _ ≤ 4 := by
            have : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg N) _
            linarith
    linarith

/-! ### Type I asymptotic for `fiCompWeight` -/

/-- Exact Type I asymptotic for `fiCompWeight` on odd squarefree moduli `d`, matching
`fiLocalDensity d * fiMainScale x`. -/
theorem abs_sum_fiCompWeight_dvd_sub_main_le {x : ℝ} {d : ℕ}
    (hx : 1 ≤ x) (hd1 : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d) :
    |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) -
        fiLocalDensity d * fiMainScale x| ≤
      36 * ((rho d : ℝ) * (d.divisors.card : ℝ) / Real.sqrt (d : ℝ)) *
        x ^ ((1 : ℝ) / 4) * (Real.log x + 1) +
      10 * (rho d : ℝ) * (d.divisors.card : ℝ) + 4 := by
  set N := ⌊x⌋₊
  have hN_pos : 1 ≤ N := Nat.le_floor (by linarith : (1 : ℝ) ≤ x)
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hx_pos : 0 < x := by linarith
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hI_pos : 0 < fiIntegral := fiIntegral_pos
  have hI_le1 : fiIntegral ≤ 1 := fiIntegral_le_one
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set C0 : ℝ := 3 * fiIntegral / Real.pi
  have hC0_pos : 0 < C0 := by positivity
  have hC0_le1 : C0 ≤ 1 := by
    dsimp only [C0]
    rw [div_le_one Real.pi_pos]
    linarith
  -- Rewrite the sum over m <= N / d as a sum over n <= N with indicator d | n
  let a : ℕ → ℝ := fun n => if d ∣ n then (fiModelWeight n : ℝ) else 0
  let f : ℕ → ℝ := fun n => C0 * (n : ℝ) ^ (-(1 : ℝ) / 4)
  have hsum_eq : ∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) =
      ∑ n ∈ Finset.Icc 1 N, a n * f n := by
    have hfilt : ∑ n ∈ Finset.Icc 1 N, a n * f n =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), (fiModelWeight n : ℝ) * f n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      dsimp only [a]; split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hdm : d * m ≤ N := by
        have := (Nat.le_div_iff_mul_le hd1).mp hm.2; rwa [mul_comm] at this
      exact ⟨⟨Nat.mul_pos hd1 hm.1, hdm⟩, dvd_mul_right d m⟩
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd1 heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n / d, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd1,
        Nat.div_le_div_right hn.1.2⟩, Nat.mul_div_cancel' hn.2⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rw [fiCompWeight_of_pos (Nat.mul_pos hd1 hm.1)]
      dsimp only [f, C0]; ring
  -- Partial sum of a up to n equals sum_{m <= n/d} fiModelWeight (d * m)
  have hpart : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, a k = ∑ m ∈ Finset.Icc 1 (n / d), (fiModelWeight (d * m) : ℝ) := by
    intro n hn
    have hfilt : ∑ k ∈ Finset.Icc 1 n, a k =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d ∣ k), (fiModelWeight k : ℝ) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hdm : d * m ≤ n := by
        have := (Nat.le_div_iff_mul_le hd1).mp hm.2; rwa [mul_comm] at this
      exact ⟨⟨Nat.mul_pos hd1 hm.1, hdm⟩, dvd_mul_right d m⟩
    · intro m₁ _ m₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd1 heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      exact ⟨k / d, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hk.2) hd1,
        Nat.div_le_div_right hk.1.2⟩, Nat.mul_div_cancel' hk.2⟩
    · intro _ _; rfl
  -- Apply Abel summation to both a and the constant-density model b_k = fiLocalDensity d / pi
  let c : ℝ := fiLocalDensity d / Real.pi
  let E : ℕ → ℝ := fun n => (∑ k ∈ Finset.Icc 1 n, a k) - c * (n : ℝ)
  have habel_a := sum_Icc_mul_eq_abel hN_pos a f
  have habel_c := sum_Icc_mul_eq_abel hN_pos (fun _ => c) f
  have hsum_c_part : ∀ n : ℕ, ∑ _k ∈ Finset.Icc 1 n, c = c * (n : ℝ) := by
    intro n; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have hdiff_id : ∑ n ∈ Finset.Icc 1 N, a n * f n - ∑ n ∈ Finset.Icc 1 N, c * f n =
      E N * f N + ∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1)) := by
    rw [habel_a, habel_c, hsum_c_part N]
    simp only [hsum_c_part]
    have hsub_sum : (∑ n ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f n - f (n + 1))) -
        (∑ n ∈ Finset.Icc 1 (N - 1), c * (n : ℝ) * (f n - f (n + 1))) =
        ∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; dsimp only [E]; ring
    dsimp only [E]
    linarith
  -- Error bound on E n for 1 <= n <= N
  set R : ℝ := (rho d : ℝ) * (d.divisors.card : ℝ) / Real.sqrt (d : ℝ)
  set T : ℝ := (rho d : ℝ) * (d.divisors.card : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  have hT_nn : 0 ≤ T := by positivity
  have hE_bound : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      |E n| ≤ 18 * R * Real.sqrt (n : ℝ) * (Real.log x + 1) + 4 * T := by
    intro n hn1 hnN
    dsimp only [E, c]
    rw [hpart n hn1, show fiLocalDensity d / Real.pi * (n : ℝ) =
      fiLocalDensity d * ((n : ℝ) / Real.pi) by ring]
    have hb := abs_sum_fiModelWeight_dvd_sub_main_le hn1 hd1 hodd hsqf
    have hsqrt_div : Real.sqrt ((n : ℝ) / (d : ℝ)) = Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ) :=
      Real.sqrt_div (Nat.cast_nonneg n) (d : ℝ)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hn1) ((by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)).trans hN_le_x)
    have hfac : (18 * (rho d : ℝ) * (d.divisors.card : ℝ)) * Real.sqrt ((n : ℝ) / (d : ℝ)) =
        18 * R * Real.sqrt (n : ℝ) := by
      rw [hsqrt_div]; dsimp only [R]; ring
    rw [hfac] at hb
    have hnn : 0 ≤ 18 * R * Real.sqrt (n : ℝ) := by positivity
    have hmul : 18 * R * Real.sqrt (n : ℝ) * (Real.log (n : ℝ) + 1) ≤
        18 * R * Real.sqrt (n : ℝ) * (Real.log x + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    dsimp only [T]
    linarith
  -- Bound the Abel error term
  have habel_err : |E N * f N + ∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1))| ≤
      36 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) + 10 * T := by
    have hbd1 : |E N * f N| ≤ 18 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) + 4 * T := by
      rw [abs_mul]
      have hfN_nn : 0 ≤ f N := by dsimp only [f]; positivity
      rw [abs_of_nonneg hfN_nn]
      have hfN_le : f N ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        dsimp only [f]
        calc C0 * (N : ℝ) ^ (-(1 : ℝ) / 4)
            ≤ 1 * (N : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hC0_le1 (by positivity)
          _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := one_mul _
      have hEN := hE_bound N hN_pos le_rfl
      have hprod1 : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_posR]
        norm_num
        exact Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x (by norm_num)
      have hN_neg_le1 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hN_posR.le,
          inv_le_one₀ (Real.rpow_pos_of_pos hN_posR _)]
        exact Real.one_le_rpow h1 (by norm_num)
      have hlog_nn0 : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
      calc |E N| * f N
          ≤ (18 * R * Real.sqrt (N : ℝ) * (Real.log x + 1) + 4 * T) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul hEN hfN_le hfN_nn (by positivity)
        _ = 18 * R * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4)) * (Real.log x + 1) +
            4 * T * (N : ℝ) ^ (-(1 : ℝ) / 4) := by ring
        _ ≤ 18 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) + 4 * T * 1 := by
            have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
            have h1 : 18 * R * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4)) * (Real.log x + 1) ≤
                18 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) := by
              apply mul_le_mul_of_nonneg_right _ hlog_nn
              exact mul_le_mul_of_nonneg_left hprod1 (by positivity)
            have h2 : 4 * T * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 4 * T * 1 :=
              mul_le_mul_of_nonneg_left hN_neg_le1 (by positivity)
            linarith
        _ = 18 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) + 4 * T := by ring
    have hbd2 : |∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1))| ≤
        18 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) + 6 * T := by
      by_cases hN1 : N = 1
      · rw [hN1, Nat.sub_self, Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
        have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
        positivity
      · have hM_pos : 1 ≤ N - 1 := by omega
        calc |∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1))|
            ≤ ∑ n ∈ Finset.Icc 1 (N - 1), |E n * (f n - f (n + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
                ((18 / 4 : ℝ) * R * (Real.log x + 1) * (n : ℝ) ^ (-(3 : ℝ) / 4) +
                  T * (n : ℝ) ^ (-(5 : ℝ) / 4)) := by
              apply Finset.sum_le_sum; intro n hn
              simp only [Finset.mem_Icc] at hn
              have hdiff := rpow_neg_quarter_sub_le n hn.1
              have hf_diff_eq : f n - f (n + 1) =
                  C0 * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
                dsimp only [f]; ring
              have hf_diff_nn : 0 ≤ f n - f (n + 1) := by
                rw [hf_diff_eq]; exact mul_nonneg hC0_pos.le hdiff.1
              have hf_diff_le : f n - f (n + 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
                rw [hf_diff_eq]
                calc C0 * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))
                    ≤ 1 * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
                      mul_le_mul hC0_le1 hdiff.2 hdiff.1 zero_le_one
                  _ = (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) := one_mul _
              rw [abs_mul, abs_of_nonneg hf_diff_nn]
              have hEn := hE_bound n hn.1 (by omega)
              have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
              have hpow_mul : Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) =
                  (n : ℝ) ^ (-(3 : ℝ) / 4) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_posR]; norm_num
              have hlog_nn0 : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
              calc |E n| * (f n - f (n + 1))
                  ≤ (18 * R * Real.sqrt (n : ℝ) * (Real.log x + 1) + 4 * T) *
                      ((1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
                    mul_le_mul hEn hf_diff_le hf_diff_nn (by positivity)
                _ = (18 / 4 : ℝ) * R * (Real.log x + 1) *
                      (Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) +
                    T * (n : ℝ) ^ (-(5 : ℝ) / 4) := by ring
                _ = (18 / 4 : ℝ) * R * (Real.log x + 1) * (n : ℝ) ^ (-(3 : ℝ) / 4) +
                    T * (n : ℝ) ^ (-(5 : ℝ) / 4) := by rw [hpow_mul]
          _ = (18 / 4 : ℝ) * R * (Real.log x + 1) *
                (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(3 : ℝ) / 4)) +
              T * (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(5 : ℝ) / 4)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (18 / 4 : ℝ) * R * (Real.log x + 1) * (4 * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) +
              T * 5 := by
              have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
              have h1 := mul_le_mul_of_nonneg_left
                (sum_rpow_neg_three_quarters_le (N - 1) hM_pos)
                (show 0 ≤ (18 / 4 : ℝ) * R * (Real.log x + 1) by positivity)
              have h2 := mul_le_mul_of_nonneg_left (sum_rpow_neg_five_quarters_le (N - 1) hM_pos) hT_nn
              linarith
          _ ≤ 18 * R * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) + 6 * T := by
              have hN1_le_x : ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _)
                  ((by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le_x)
                  (by norm_num)
              have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
              have h1 : (18 / 4 : ℝ) * R * (Real.log x + 1) * (4 * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) =
                  18 * R * (Real.log x + 1) * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by ring
              have h2 : 18 * R * (Real.log x + 1) * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
                  18 * R * (Real.log x + 1) * x ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left hN1_le_x (by positivity)
              linarith
    exact (abs_add_le _ _).trans (by linarith)
  -- Bound the main term approximation |∑_{n=1}^N c * f n - fiLocalDensity d * fiMainScale x| <= 4
  have hmain_err : |∑ n ∈ Finset.Icc 1 N, c * f n - fiLocalDensity d * fiMainScale x| ≤ 4 := by
    have hsum_cf : ∑ n ∈ Finset.Icc 1 N, c * f n =
        (fiLocalDensity d * C0 / Real.pi) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; dsimp only [c, f]; ring
    have hmain_re : fiLocalDensity d * fiMainScale x =
        (fiLocalDensity d * C0 / Real.pi) * ((4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4)) := by
      unfold fiMainScale; dsimp only [C0]; ring
    rw [hsum_cf, hmain_re, ← mul_sub, abs_mul]
    have hcoeff_nn : 0 ≤ fiLocalDensity d * C0 / Real.pi :=
      div_nonneg (mul_nonneg (fiLocalDensity_nonneg d) hC0_pos.le) Real.pi_pos.le
    have hcoeff_le1 : fiLocalDensity d * C0 / Real.pi ≤ 1 := by
      have hld := fiLocalDensity_le_one d
      rw [div_le_one Real.pi_pos]
      have : fiLocalDensity d * C0 ≤ 1 * 1 := mul_le_mul hld hC0_le1 hC0_pos.le zero_le_one
      linarith
    rw [abs_of_nonneg hcoeff_nn]
    have hN_pow_diff : |((4 / 3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) -
        ((4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4))| ≤ 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      have hle : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x (by norm_num)
      have hlt : x ^ ((3 : ℝ) / 4) ≤ ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (by norm_num)
      have hsub1 := rpow_three_quarters_sub_le N hN_pos
      have hN_neg1 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hN_posR.le,
          inv_le_one₀ (Real.rpow_pos_of_pos hN_posR _)]
        exact Real.one_le_rpow (by exact_mod_cast hN_pos) (by norm_num)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4))
      ((4 / 3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4))
      ((4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4))
    have hsum_b := abs_sum_rpow_neg_quarter_sub_le N hN_pos
    have htot : |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) -
        (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4)| ≤ 4 := by linarith
    calc (fiLocalDensity d * C0 / Real.pi) *
          |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4)|
        ≤ 1 * 4 := mul_le_mul hcoeff_le1 htot (abs_nonneg _) zero_le_one
      _ = 4 := one_mul 4
  -- Combine hdiff_id, habel_err, and hmain_err
  rw [hsum_eq]
  have htri := abs_sub_le
    (∑ n ∈ Finset.Icc 1 N, a n * f n)
    (∑ n ∈ Finset.Icc 1 N, c * f n)
    (fiLocalDensity d * fiMainScale x)
  rw [hdiff_id] at htri
  linarith

/-! ### Prime-weighted asymptotic for `fiCompWeight` from PNT in APs mod 4 -/

/-- Prime-power contributions to `∑_{n ≤ x} fiCompWeight n * Λ(n)` are `O(x^(1/2) * log x)`. -/
lemma fiCompWeight_vonMangoldt_asymptotic_of_psi_mod4
    (hpsi : ∀ ε > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀,
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1),
          ArithmeticFunction.vonMangoldt n - x / 2| ≤ ε * x) :
    Filter.Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) /
          x ^ ((3 : ℝ) / 4))
      Filter.atTop (nhds cFI) := by
  -- For n = p^k (k >= 1): fiModelWeight (p^k) = 2 if p % 4 = 1, else 0.
  -- Hence on primes p: fiModelWeight p = 2 if p % 4 = 1 else 0;
  -- on prime powers p^k (k >= 2): fiModelWeight (p^k) <= 2, contributing O(sqrt(x) * log x).
  have hmw_le2_pp : ∀ n : ℕ, IsPrimePow n → fiModelWeight n ≤ 2 := by
    intro n hpp
    rcases hpp with ⟨p, k, hp_pr, hk, rfl⟩
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_pr
    rw [fiModelWeight_prime_pow hp hk]
    split_ifs <;> omega
  have hmw_eq_prime : ∀ p : ℕ, Nat.Prime p →
      (fiModelWeight p : ℝ) = if p % 4 = 1 then 2 else 0 := by
    intro p hp
    have h1 := fiModelWeight_prime_pow hp (k := 1) le_rfl
    simp only [pow_one] at h1
    rw [h1]; split_ifs <;> norm_num
  -- Bound the difference between ∑_{n<=x} fiModelWeight n * Λ(n) and 2 * ∑_{n<=x, n mod 4 = 1} Λ(n)
  -- They agree on all primes p and all non-prime-powers (where Λ = 0), differing only on p^k (k >= 2)
  have hpp_diff : ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (fiModelWeight n : ℝ) * ArithmeticFunction.vonMangoldt n -
          2 * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = 1),
            ArithmeticFunction.vonMangoldt n| ≤
        2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) * Real.log (N : ℝ) := by
    intro N hN
    have hrew : 2 * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = 1),
          ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ Finset.Icc 1 N,
          (if n % 4 = 1 then (2 : ℝ) else 0) * ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
    rw [hrew, ← Finset.sum_sub_distrib]
    set S_pp := (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)
    have hsub_eq : ∑ n ∈ Finset.Icc 1 N,
          ((fiModelWeight n : ℝ) * ArithmeticFunction.vonMangoldt n -
            (if n % 4 = 1 then (2 : ℝ) else 0) * ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ S_pp,
          ((fiModelWeight n : ℝ) - (if n % 4 = 1 then (2 : ℝ) else 0)) *
            ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      by_cases hpp : IsPrimePow n
      · by_cases hp : Nat.Prime n
        · simp only [hpp, hp, not_true_eq_false, and_false, ↓reduceIte, hmw_eq_prime n hp]; ring
        · simp only [hpp, hp, not_false_eq_true, and_true, ↓reduceIte]; ring
      · simp only [hpp, false_and, ↓reduceIte, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; ring
    rw [hsub_eq]
    have hcard_le : (S_pp.card : ℝ) ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
      set B := Finset.Icc 2 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N + 1)
      have hinj : S_pp.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn
          (fun n => (n.minFac, n.factorization n.minFac)) ?_ ?_
        · intro n hn
          simp only [S_pp, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
          rcases hn.2.1 with ⟨p, k, hp_pr, hk, rfl⟩
          have hp : Nat.Prime p := Nat.prime_iff.mpr hp_pr
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by omega
            subst hk1; simp only [pow_one] at hn; exact hn.2.2 hp
          have hmf : (p ^ k).minFac = p := by
            have hne1 : p ^ k ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
            have hmf_pr := Nat.minFac_prime hne1
            have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
            have hdvd_p := hmf_pr.dvd_of_dvd_pow hdvd
            exact (Nat.prime_dvd_prime_iff_eq hmf_pr hp).mp hdvd_p
          have hfac : (p ^ k).factorization p = k := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]; simp
          simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, hmf, hfac]
          have hp2_le : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp.pos hk2).trans hn.1.2
          have h2k_le : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp.two_le k).trans hn.1.2
          refine ⟨⟨hp.two_le, Nat.le_sqrt.mpr (by rw [← sq]; exact hp2_le)⟩,
            hk2, (Nat.le_log_of_pow_le (by norm_num) h2k_le).trans (Nat.le_succ _)⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [S_pp, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
          rcases hn₁.2.1 with ⟨p₁, k₁, hp₁_pr, hk₁, rfl⟩
          have hp₁ : Nat.Prime p₁ := Nat.prime_iff.mpr hp₁_pr
          rcases hn₂.2.1 with ⟨p₂, k₂, hp₂_pr, hk₂, rfl⟩
          have hp₂ : Nat.Prime p₂ := Nat.prime_iff.mpr hp₂_pr
          have hmf1 : (p₁ ^ k₁).minFac = p₁ := by
            have hne1 : p₁ ^ k₁ ≠ 1 := (Nat.one_lt_pow (by omega) hp₁.one_lt).ne'
            have hpr := Nat.minFac_prime hne1
            exact (Nat.prime_dvd_prime_iff_eq hpr hp₁).mp (hpr.dvd_of_dvd_pow (Nat.minFac_dvd _))
          have hmf2 : (p₂ ^ k₂).minFac = p₂ := by
            have hne1 : p₂ ^ k₂ ≠ 1 := (Nat.one_lt_pow (by omega) hp₂.one_lt).ne'
            have hpr := Nat.minFac_prime hne1
            exact (Nat.prime_dvd_prime_iff_eq hpr hp₂).mp (hpr.dvd_of_dvd_pow (Nat.minFac_dvd _))
          have hfac1 : (p₁ ^ k₁).factorization p₁ = k₁ := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, hp₁.factorization_self]; simp
          have hfac2 : (p₂ ^ k₂).factorization p₂ = k₂ := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, hp₂.factorization_self]; simp
          dsimp only at heq
          rw [hmf1, hmf2, hfac1, hfac2] at heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rfl
      have hB_card : B.card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
        rw [Finset.card_product]
        have h1 : (Finset.Icc 2 (Nat.sqrt N)).card ≤ Nat.sqrt N := by rw [Nat.card_Icc]; omega
        have h2 : (Finset.Icc 2 (Nat.log 2 N + 1)).card ≤ Nat.log 2 N + 1 := by
          rw [Nat.card_Icc]; omega
        exact Nat.mul_le_mul h1 h2
      have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le N
      have hlog2_le : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at hlog
      calc (S_pp.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hinj
        _ ≤ (Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1) := by exact_mod_cast hB_card
        _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) :=
            mul_le_mul hsqrt_le (by linarith) (by positivity) (Real.sqrt_nonneg _)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    calc |∑ n ∈ S_pp, ((fiModelWeight n : ℝ) - (if n % 4 = 1 then (2 : ℝ) else 0)) *
            ArithmeticFunction.vonMangoldt n|
        ≤ ∑ n ∈ S_pp, |((fiModelWeight n : ℝ) - (if n % 4 = 1 then (2 : ℝ) else 0)) *
            ArithmeticFunction.vonMangoldt n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S_pp, (2 * Real.log (N : ℝ)) := by
          apply Finset.sum_le_sum; intro n hn
          simp only [S_pp, Finset.mem_filter, Finset.mem_Icc] at hn
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hcoeff : |(fiModelWeight n : ℝ) - (if n % 4 = 1 then (2 : ℝ) else 0)| ≤ 2 := by
            have hle2 : (fiModelWeight n : ℝ) ≤ 2 := by exact_mod_cast hmw_le2_pp n hn.2.1
            have hnn : (0 : ℝ) ≤ (fiModelWeight n : ℝ) := Nat.cast_nonneg _
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          have hlam : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
            (ArithmeticFunction.vonMangoldt_le_log).trans
              (Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2))
          exact mul_le_mul hcoeff hlam ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
      _ = (S_pp.card : ℝ) * (2 * Real.log (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) * Real.log (N : ℝ) := by ring
  -- Now prove Tendsto using epsilon-delta and Abel summation
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 20
  have hδ : 0 < δ := by positivity
  obtain ⟨X₀, hX₀⟩ := hpsi δ hδ
  have hlog_rpow : ∀ t : ℝ, 1 ≤ t → Real.log t ≤ 8 * t ^ ((1 : ℝ) / 8) := by
    intro t ht
    have h1 : Real.log (t ^ ((1 : ℝ) / 8)) ≤ t ^ ((1 : ℝ) / 8) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  set N₀ : ℕ := max 16 (max ⌈max X₀ 1⌉₊ ⌈(400 / δ) ^ 4⌉₊)
  have hN₀_ge16 : 16 ≤ N₀ := le_max_left _ _
  have hN₀_geX₀ : X₀ ≤ (N₀ : ℝ) := by
    have h1 : ⌈max X₀ 1⌉₊ ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact (le_max_left X₀ 1).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
  have hN₀_geB : (400 / δ) ^ 4 ≤ (N₀ : ℝ) := by
    have h1 : ⌈(400 / δ) ^ 4⌉₊ ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let a : ℕ → ℝ := fun n => (fiModelWeight n : ℝ) * ArithmeticFunction.vonMangoldt n
  let E : ℕ → ℝ := fun n => (∑ k ∈ Finset.Icc 1 n, a k) - (n : ℝ)
  have hE_large : ∀ n : ℕ, N₀ ≤ n → |E n| ≤ 3 * δ * (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_geX₀ : X₀ ≤ (n : ℝ) := hN₀_geX₀.trans (by exact_mod_cast hn)
    have hpsi_n := hX₀ (n : ℝ) hn_geX₀
    rw [Nat.floor_natCast] at hpsi_n
    have hpp_n := hpp_diff n hn1
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog_b := hlog_rpow (n : ℝ) hn_ge1
    have hn18_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hpp_le : 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) * Real.log (n : ℝ) ≤
        δ * (n : ℝ) := by
      have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have h1 : 16 * (n : ℝ) ^ ((1 : ℝ) / 8) * (1 / 2) ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 8) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
        linarith
      have hfac1 : Real.log (n : ℝ) / Real.log 2 + 1 ≤ 17 * (n : ℝ) ^ ((1 : ℝ) / 8) := by linarith
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
      have hprod_le : 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) * Real.log (n : ℝ) ≤
          2 * Real.sqrt (n : ℝ) * (17 * (n : ℝ) ^ ((1 : ℝ) / 8)) * (8 * (n : ℝ) ^ ((1 : ℝ) / 8)) := by
        apply mul_le_mul _ hlog_b hlog_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hfac1 (by positivity)
      have hrpow_id : 2 * Real.sqrt (n : ℝ) * (17 * (n : ℝ) ^ ((1 : ℝ) / 8)) * (8 * (n : ℝ) ^ ((1 : ℝ) / 8)) =
          272 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) =
            (n : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        linarith [show 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (17 * (n : ℝ) ^ ((1 : ℝ) / 8)) *
          (8 * (n : ℝ) ^ ((1 : ℝ) / 8)) =
          272 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8)) by ring]
      have hn14 : 400 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hle : (400 / δ) ^ 4 ≤ (n : ℝ) := hN₀_geB.trans (by exact_mod_cast hn)
        have hpow := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
        norm_num at hpow
        exact hpow
      have h272 : 272 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ δ * (n : ℝ) := by
        have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        conv_rhs => rw [hn_split]
        have h400 : 272 ≤ δ * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have := (div_le_iff₀ hδ).mp hn14
          linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h400 (Real.rpow_nonneg hn_pos.le _)
      linarith
    have htri := abs_sub_le
      (∑ k ∈ Finset.Icc 1 n, a k)
      (2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 4 = 1), ArithmeticFunction.vonMangoldt k)
      (n : ℝ)
    have h2psi : |2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 4 = 1),
          ArithmeticFunction.vonMangoldt k - (n : ℝ)| ≤ 2 * δ * (n : ℝ) := by
      have : 2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 4 = 1),
          ArithmeticFunction.vonMangoldt k - (n : ℝ) =
          2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 4 = 1),
            ArithmeticFunction.vonMangoldt k - (n : ℝ) / 2) := by ring
      rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    dsimp only [E]
    linarith
  set M₀ : ℝ := (N₀ : ℝ) * (2 * Real.log (N₀ : ℝ) + 1)
  have hM₀_nn : 0 ≤ M₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
    have : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg this
    positivity
  have hE_small : ∀ n : ℕ, 1 ≤ n → n ≤ N₀ → |E n| ≤ M₀ := by
    intro n hn1 hnN
    dsimp only [E]
    have hsum_le : |∑ k ∈ Finset.Icc 1 n, a k| ≤ (N₀ : ℝ) * (2 * Real.log (N₀ : ℝ)) := by
      calc |∑ k ∈ Finset.Icc 1 n, a k|
          ≤ ∑ k ∈ Finset.Icc 1 n, |a k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 n, (2 * Real.log (N₀ : ℝ)) := by
            apply Finset.sum_le_sum; intro k hk
            simp only [Finset.mem_Icc] at hk
            dsimp only [a]
            by_cases hpp : IsPrimePow k
            · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have h1 : (fiModelWeight k : ℝ) ≤ 2 := by exact_mod_cast hmw_le2_pp k hpp
              have h2 : ArithmeticFunction.vonMangoldt k ≤ Real.log (N₀ : ℝ) :=
                ArithmeticFunction.vonMangoldt_le_log.trans
                  (Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast (hk.2.trans hnN)))
              exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
            · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero, abs_zero]
              have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
              have : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg this
              positivity
        _ = (n : ℝ) * (2 * Real.log (N₀ : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (N₀ : ℝ) * (2 * Real.log (N₀ : ℝ)) := by
            have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
            have : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg this
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) (by positivity)
    have hn_le : |(n : ℝ)| ≤ (N₀ : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hnN
    calc |(∑ k ∈ Finset.Icc 1 n, a k) - (n : ℝ)|
        ≤ |∑ k ∈ Finset.Icc 1 n, a k| + |(n : ℝ)| := abs_sub _ _
      _ ≤ (N₀ : ℝ) * (2 * Real.log (N₀ : ℝ)) + (N₀ : ℝ) := by linarith
      _ = M₀ := by dsimp only [M₀]; ring
  set X_final : ℝ := max ((N₀ : ℝ) + 1) ((max 1 ((10 * M₀ + 20) / δ)) ^ 2 + 1)
  refine ⟨X_final, fun x hx => ?_⟩
  rw [Real.dist_eq]
  have hx_geN₀ : (N₀ : ℝ) + 1 ≤ x := (le_max_left _ _).trans hx
  have hx_ge1 : 1 ≤ x := by
    have : (16 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge16
    linarith
  have hx_pos : 0 < x := by linarith
  have hx34_pos : 0 < x ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
  set N := ⌊x⌋₊
  have hN_geN₀ : N₀ ≤ N := Nat.le_floor (by linarith)
  have hN_pos : 1 ≤ N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  set C0 : ℝ := 3 * fiIntegral / Real.pi
  have hC0_pos : 0 < C0 := div_pos (mul_pos (by norm_num) fiIntegral_pos) Real.pi_pos
  have hC0_le1 : C0 ≤ 1 := by
    dsimp only [C0]; rw [div_le_one Real.pi_pos]
    linarith [fiIntegral_le_one, Real.pi_gt_three]
  let f : ℕ → ℝ := fun n => C0 * (n : ℝ) ^ (-(1 : ℝ) / 4)
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, fiCompWeight n * ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ Finset.Icc 1 N, a n * f n := by
    apply Finset.sum_congr rfl; intro n hn
    rw [fiCompWeight_of_pos (Finset.mem_Icc.mp hn).1]
    dsimp only [a, f, C0]; ring
  have habel_a := sum_Icc_mul_eq_abel hN_pos a f
  have habel_1 := sum_Icc_mul_eq_abel hN_pos (fun _ => (1 : ℝ)) f
  have hsum1 : ∀ n : ℕ, ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ) := by
    intro n; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hdiff_id : ∑ n ∈ Finset.Icc 1 N, a n * f n - ∑ n ∈ Finset.Icc 1 N, f n =
      E N * f N + ∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) * f n = ∑ n ∈ Finset.Icc 1 N, f n := by
      simp only [one_mul]
    rw [habel_a, ← h1, habel_1]
    simp only [hsum1]
    have hsub_sum : (∑ n ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f n - f (n + 1))) -
        (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) * (f n - f (n + 1))) =
        ∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; dsimp only [E]; ring
    dsimp only [E]
    linarith
  have hmain_err : |∑ n ∈ Finset.Icc 1 N, f n - cFI * x ^ ((3 : ℝ) / 4)| ≤ 4 := by
    have hf_sum : ∑ n ∈ Finset.Icc 1 N, f n = C0 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Finset.mul_sum]
    have hcFI_eq : cFI * x ^ ((3 : ℝ) / 4) = C0 * ((4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4)) := by
      unfold cFI; dsimp only [C0]; ring
    rw [hf_sum, hcFI_eq, ← mul_sub, abs_mul, abs_of_nonneg hC0_pos.le]
    have hN_pow_diff : |((4 / 3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) -
        ((4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4))| ≤ 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      have hle : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x (by norm_num)
      have hlt : x ^ ((3 : ℝ) / 4) ≤ ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow hx_pos.le (by push_cast; linarith) (by norm_num)
      have hsub1 := rpow_three_quarters_sub_le N hN_pos
      have hN_neg1 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hN_posR.le,
          inv_le_one₀ (Real.rpow_pos_of_pos hN_posR _)]
        exact Real.one_le_rpow (by exact_mod_cast hN_pos) (by norm_num)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4))
      ((4 / 3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4))
      ((4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4))
    have hsum_b := abs_sum_rpow_neg_quarter_sub_le N hN_pos
    have htot : |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) -
        (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4)| ≤ 4 := by linarith
    calc C0 * |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ) / 4) - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4)|
        ≤ 1 * 4 := mul_le_mul hC0_le1 htot (abs_nonneg _) zero_le_one
      _ = 4 := one_mul 4
  have hbd_N : |E N * f N| ≤ 3 * δ * x ^ ((3 : ℝ) / 4) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ f N by dsimp only [f]; positivity)]
    have hEN := hE_large N hN_geN₀
    have hfN_le : f N ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      dsimp only [f]
      calc C0 * (N : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ 1 * (N : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hC0_le1 (by positivity)
        _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := one_mul _
    have hN34 : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) := by
      have : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_posR]; norm_num
      rw [this]
      exact Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x (by norm_num)
    calc |E N| * f N
        ≤ (3 * δ * (N : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
          mul_le_mul hEN hfN_le (show 0 ≤ f N by dsimp only [f]; positivity) (by positivity)
      _ = 3 * δ * ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
      _ ≤ 3 * δ * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hN34 (by positivity)
  have hbd_sum : |∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1))| ≤
      5 * M₀ + 3 * δ * x ^ ((3 : ℝ) / 4) := by
    have hM_pos : 1 ≤ N - 1 := by omega
    calc |∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1))|
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1), |E n * (f n - f (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
            (M₀ * (n : ℝ) ^ (-(5 : ℝ) / 4) +
              (3 / 4 : ℝ) * δ * (n : ℝ) ^ (-(1 : ℝ) / 4)) := by
          apply Finset.sum_le_sum; intro n hn
          simp only [Finset.mem_Icc] at hn
          have hdiff := rpow_neg_quarter_sub_le n hn.1
          have hf_diff_eq : f n - f (n + 1) =
              C0 * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
            dsimp only [f]; ring
          have hf_diff_nn : 0 ≤ f n - f (n + 1) := by
            rw [hf_diff_eq]; exact mul_nonneg hC0_pos.le hdiff.1
          have hf_diff_le : f n - f (n + 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
            rw [hf_diff_eq]
            calc C0 * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))
                ≤ 1 * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
                  mul_le_mul hC0_le1 hdiff.2 hdiff.1 zero_le_one
              _ = (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) := one_mul _
          rw [abs_mul, abs_of_nonneg hf_diff_nn]
          by_cases hlt : n ≤ N₀
          · have h1 := hE_small n hn.1 hlt
            have h2 : |E n| * (f n - f (n + 1)) ≤ M₀ * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
              calc |E n| * (f n - f (n + 1))
                  ≤ M₀ * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
                    mul_le_mul h1 hf_diff_le hf_diff_nn hM₀_nn
                _ ≤ M₀ * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
                    have hnn : 0 ≤ (n : ℝ) ^ (-(5 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg n) _
                    nlinarith
            have hnn2 : 0 ≤ (3 / 4 : ℝ) * δ * (n : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
            linarith
          · have h1 := hE_large n (by omega)
            have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
            have hpow : (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_posR]; norm_num
            have h2 : |E n| * (f n - f (n + 1)) ≤ (3 / 4 : ℝ) * δ * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
              calc |E n| * (f n - f (n + 1))
                  ≤ (3 * δ * (n : ℝ)) * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
                    mul_le_mul h1 hf_diff_le hf_diff_nn (by positivity)
                _ = (3 / 4 : ℝ) * δ * ((n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) := by ring
                _ = (3 / 4 : ℝ) * δ * (n : ℝ) ^ (-(1 : ℝ) / 4) := by rw [hpow]
            have hnn1 : 0 ≤ M₀ * (n : ℝ) ^ (-(5 : ℝ) / 4) := by positivity
            linarith
      _ = M₀ * (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(5 : ℝ) / 4)) +
          (3 / 4 : ℝ) * δ * (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(1 : ℝ) / 4)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ M₀ * 5 + (3 / 4 : ℝ) * δ * (4 * x ^ ((3 : ℝ) / 4)) := by
          have h1 := mul_le_mul_of_nonneg_left (sum_rpow_neg_five_quarters_le (N - 1) hM_pos) hM₀_nn
          have h2_sum : ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(1 : ℝ) / 4) ≤
              4 * x ^ ((3 : ℝ) / 4) := by
            have hb := (abs_le.mp (abs_sum_rpow_neg_quarter_sub_le (N - 1) hM_pos)).2
            have hle : ((N - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                ((by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le_x)
                (by norm_num)
            have hx34_ge1 : 1 ≤ x ^ ((3 : ℝ) / 4) := Real.one_le_rpow hx_ge1 (by norm_num)
            linarith
          have h2 := mul_le_mul_of_nonneg_left h2_sum (by positivity : 0 ≤ (3 / 4 : ℝ) * δ)
          linarith
      _ = 5 * M₀ + 3 * δ * x ^ ((3 : ℝ) / 4) := by ring
  have htot_num : |∑ n ∈ Finset.Icc 1 N, fiCompWeight n * ArithmeticFunction.vonMangoldt n -
      cFI * x ^ ((3 : ℝ) / 4)| ≤ 5 * M₀ + 4 + 6 * δ * x ^ ((3 : ℝ) / 4) := by
    rw [hsum_eq]
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 N, a n * f n)
      (∑ n ∈ Finset.Icc 1 N, f n)
      (cFI * x ^ ((3 : ℝ) / 4))
    rw [hdiff_id] at htri
    have hadd := abs_add_le (E N * f N) (∑ n ∈ Finset.Icc 1 (N - 1), E n * (f n - f (n + 1)))
    linarith
  have hdiv_eq : (∑ n ∈ Finset.Icc 1 N, fiCompWeight n * ArithmeticFunction.vonMangoldt n) /
        x ^ ((3 : ℝ) / 4) - cFI =
      (∑ n ∈ Finset.Icc 1 N, fiCompWeight n * ArithmeticFunction.vonMangoldt n -
        cFI * x ^ ((3 : ℝ) / 4)) / x ^ ((3 : ℝ) / 4) := by
    field_simp [hx34_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hx34_pos]
  have hconst_small : (5 * M₀ + 4) / x ^ ((3 : ℝ) / 4) ≤ δ := by
    rw [div_le_iff₀ hx34_pos]
    set B := max (1 : ℝ) ((10 * M₀ + 20) / δ)
    have hB_ge1 : 1 ≤ B := le_max_left _ _
    have hx_ge : B ^ 2 ≤ x := by
      have := (le_max_right ((N₀ : ℝ) + 1) (B ^ 2 + 1)).trans hx
      linarith
    have hx34_ge : B ≤ x ^ ((3 : ℝ) / 4) := by
      have h1 : (B ^ 2) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hx_ge (by norm_num)
      have h2 : (B ^ 2) ^ ((3 : ℝ) / 4) = B ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h3 : B ≤ B ^ ((3 : ℝ) / 2) := by
        conv_lhs => rw [← Real.rpow_one B]
        exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
      linarith
    have hB_ge_rat : (10 * M₀ + 20) / δ ≤ x ^ ((3 : ℝ) / 4) := (le_max_right _ _).trans hx34_ge
    have := (div_le_iff₀ hδ).mp hB_ge_rat
    linarith
  have hbound : (5 * M₀ + 4 + 6 * δ * x ^ ((3 : ℝ) / 4)) / x ^ ((3 : ℝ) / 4) ≤ 7 * δ := by
    have hsplit : (5 * M₀ + 4 + 6 * δ * x ^ ((3 : ℝ) / 4)) / x ^ ((3 : ℝ) / 4) =
        (5 * M₀ + 4) / x ^ ((3 : ℝ) / 4) + 6 * δ := by
      field_simp [hx34_pos.ne']
    rw [hsplit]; linarith
  have h1 : |∑ n ∈ Finset.Icc 1 N, fiCompWeight n * ArithmeticFunction.vonMangoldt n -
        cFI * x ^ ((3 : ℝ) / 4)| / x ^ ((3 : ℝ) / 4) ≤
      (5 * M₀ + 4 + 6 * δ * x ^ ((3 : ℝ) / 4)) / x ^ ((3 : ℝ) / 4) :=
    div_le_div_of_nonneg_right htot_num hx34_pos.le
  dsimp only [δ] at hbound ⊢
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
