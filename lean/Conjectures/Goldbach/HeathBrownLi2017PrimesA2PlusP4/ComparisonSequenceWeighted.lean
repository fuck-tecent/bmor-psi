import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.ComparisonSequence
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-!
# Weighted Comparison Sequence, Type I Error Bound, and Primes Lower Bound

We weight `rhoCM n` by `n^(-1/4)` to match the local scale `Y^(-1/4)` of `repCount X n`,
normalize to `mainTermA X`, and prove:
1. `sum_compWeightRaw_asymptotic`:
     sum_{n=1}^Y rhoCM(n) * n^(-1/4) = (4/3) * C2Const * Y^(3/4) + O(Y^(1/2)).
2. `compSeq_typeI_error_sum_bound`:
     power-saving Type I error bound over `oddSqfModuli D` with exact density `rho d / d`.
3. `compSeq_primes_lower_bound`:
     sum_{p <= X prime} compSeq X p >= c_B * X^(3/4) / (log X)^2.
-/

/-- Unnormalized weighted comparison sequence rhoCM n * n^(-1/4). -/
noncomputable def compWeightRaw (n : ℕ) : ℝ :=
  if n = 0 then 0 else (rhoCM n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)

lemma compWeightRaw_zero : compWeightRaw 0 = 0 := by simp [compWeightRaw]

lemma compWeightRaw_one : compWeightRaw 1 = 1 := by simp [compWeightRaw, rhoCM_one]

lemma compWeightRaw_nonneg (n : ℕ) : 0 ≤ compWeightRaw n := by
  unfold compWeightRaw
  by_cases hn : n = 0
  · rw [if_pos hn]
  · rw [if_neg hn]; positivity

lemma compWeightRaw_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    compWeightRaw (m * n) = compWeightRaw m * compWeightRaw n := by
  unfold compWeightRaw
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  rw [if_neg (mul_ne_zero hm0 hn0), if_neg hm0, if_neg hn0, rhoCM_mul, Nat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

private lemma rpow_neg_quarter_step_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ∧
      (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤ (n : ℝ) ^ (-(5 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
  have h1 : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hq : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hn_pos.le hle (by norm_num)
    have hneg1 : (n : ℝ) ^ (-(1 : ℝ) / 4) = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le]; ring_nf
    have hneg2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) = (((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_neg hn1_pos.le]; ring_nf
    rw [hneg1, hneg2]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hq
  constructor
  · linarith
  · -- Show n^(-1/4) - (n+1)^(-1/4) <= n^(-5/4) via (1 + 1/n)^(1/4) <= 1 + 1/n
    set u : ℝ := (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4)
    have hu_ge1 : 1 ≤ u := by
      apply Real.one_le_rpow _ (by norm_num)
      rw [one_le_div hn_pos]; exact hle
    have hu4 : u ^ (4 : ℕ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [← Real.rpow_natCast u 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hu_le : u ≤ 1 + 1 / (n : ℝ) := by
      have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        push_cast; field_simp
      have h1 : u ≤ u ^ (4 : ℕ) := by
        have hsq : u ≤ u ^ 2 := by nlinarith
        have h4 : u ^ 2 ≤ u ^ 4 := by nlinarith
        linarith
      linarith [hu4, hsub]
    have hdiff_eq : (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) =
        (n : ℝ) ^ (-(1 : ℝ) / 4) * ((u - 1) / u) := by
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
      have hu_eq : u = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.div_rpow hn1_pos.le hn_pos.le _
      have hneg1 : (n : ℝ) ^ (-(1 : ℝ) / 4) = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le]; ring_nf
      have hneg2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) = (((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg hn1_pos.le]; ring_nf
      rw [hneg1, hneg2, hu_eq]
      have ha : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hb : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
      field_simp
    have hfrac_le : (u - 1) / u ≤ 1 / (n : ℝ) := by
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
      calc (u - 1) / u ≤ (u - 1) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hu_ge1
        _ = u - 1 := div_one _
        _ ≤ 1 / (n : ℝ) := by linarith
    have hpow5 : (n : ℝ) ^ (-(1 : ℝ) / 4) * (1 / (n : ℝ)) = (n : ℝ) ^ (-(5 : ℝ) / 4) := by
      have hinv : 1 / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div]
      rw [hinv, ← Real.rpow_add hn_pos]; norm_num
    rw [hdiff_eq, ← hpow5]
    exact mul_le_mul_of_nonneg_left hfrac_le (Real.rpow_nonneg hn_pos.le _)

private lemma sum_rpow_neg_half_le (Y : ℕ) :
    ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
  have hterm : ∀ n ∈ Finset.Icc 1 Y,
      (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsn1_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
    have hpow_eq : (n : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le]; ring_nf
    rw [hpow_eq, div_le_iff₀ hsn_pos]
    have hsq_diff : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_nn]
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith
    have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hdiff_nn : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) := by linarith
    nlinarith
  have htele : ∀ K : ℕ,
      ∑ n ∈ Finset.Icc 1 K, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
        2 * Real.sqrt (K : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]; ring
  calc ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 2)
      ≤ ∑ n ∈ Finset.Icc 1 Y, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.sqrt (Y : ℝ) := htele Y
    _ = 2 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]

private lemma sum_rpow_neg_quarter_approx {Y : ℕ} (hY : 1 ≤ Y) :
    |(∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4)) - (4 / 3 : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4)| ≤ 2 := by
  -- Use convexity: (4/3)*((n+1)^(3/4) - n^(3/4)) <= n^(-1/4) <= (4/3)*(n^(3/4) - (n-1)^(3/4))
  have hlb_term : ∀ n ∈ Finset.Icc 1 Y,
      (4 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set u : ℝ := (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (by positivity) _
    have hu3 : u ^ (3 : ℕ) = ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity),
        Real.div_rpow (by positivity) hn_pos.le]; norm_num
    have hu4 : u ^ (4 : ℕ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [← Real.rpow_natCast u 4, ← Real.rpow_mul (by positivity)]; norm_num
    have hpoly : (4 / 3 : ℝ) * (u ^ (3 : ℕ) - 1) ≤ u ^ (4 : ℕ) - 1 := by
      have : 0 ≤ (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 4))
    have hlhs : (n : ℝ) ^ ((3 : ℝ) / 4) * ((4 / 3 : ℝ) * (u ^ (3 : ℕ) - 1)) =
        (4 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) := by
      rw [hu3]
      have hne : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp
    have hrhs : (n : ℝ) ^ ((3 : ℝ) / 4) * (u ^ (4 : ℕ) - 1) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [hu4]
      have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]; push_cast; field_simp; ring
      rw [hsub, ← Real.rpow_add hn_pos]; norm_num
    linarith
  have hub_term : ∀ n ∈ Finset.Icc 1 Y,
      (n : ℝ) ^ (-(1 : ℝ) / 4) ≤
        (4 / 3 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) - ((n - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set v : ℝ := (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4)
    have hv_nn : 0 ≤ v := Real.rpow_nonneg (by positivity) _
    have hv3 : v ^ (3 : ℕ) = ((n - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul (by positivity),
        Real.div_rpow (by positivity) hn_pos.le]; norm_num
    have hv4 : v ^ (4 : ℕ) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [← Real.rpow_natCast v 4, ← Real.rpow_mul (by positivity)]; norm_num
    have hpoly : 1 - v ^ (4 : ℕ) ≤ (4 / 3 : ℝ) * (1 - v ^ (3 : ℕ)) := by
      have : 0 ≤ (v - 1) ^ 2 * (3 * v ^ 2 + 2 * v + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 4))
    have hlhs : (n : ℝ) ^ ((3 : ℝ) / 4) * (1 - v ^ (4 : ℕ)) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [hv4]
      have hsub : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, Nat.cast_sub (by omega : 1 ≤ n)]; simp; field_simp; ring
      rw [hsub, ← Real.rpow_add hn_pos]; norm_num
    have hrhs : (n : ℝ) ^ ((3 : ℝ) / 4) * ((4 / 3 : ℝ) * (1 - v ^ (3 : ℕ))) =
        (4 / 3 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) - ((n - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
      rw [hv3]
      have hne : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp
    linarith
  have htele1 : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Icc 1 K, (4 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (n : ℝ) ^ ((3 : ℝ) / 4)) =
        (4 / 3 : ℝ) * (((K + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - 1) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; simp; norm_num
      · have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]; ring
  have htele2 : ∀ K : ℕ,
      ∑ n ∈ Finset.Icc 1 K, (4 / 3 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) - ((n - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) =
        (4 / 3 : ℝ) * (K : ℝ) ^ ((3 : ℝ) / 4) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; ring
  have hlb : (4 / 3 : ℝ) * ((Y : ℝ) ^ ((3 : ℝ) / 4) - 1) ≤
      ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h1 := Finset.sum_le_sum hlb_term
    rw [htele1 Y hY] at h1
    have hY_le : (Y : ℝ) ^ ((3 : ℝ) / 4) ≤ ((Y + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg Y) (by exact_mod_cast (by omega : Y ≤ Y + 1)) (by norm_num)
    linarith
  have hub : ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4) ≤
      (4 / 3 : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4) := by
    have h2 := Finset.sum_le_sum hub_term
    rw [htele2 Y] at h2
    exact h2
  rw [abs_le]; constructor <;> linarith

/-- Weighted truncated sum asymptotic for compWeightRaw n = rhoCM n * n^(-1/4). -/
theorem sum_compWeightRaw_asymptotic {Y : ℕ} (hY : 1 ≤ Y) :
    |(∑ n ∈ Finset.Icc 1 Y, compWeightRaw n) - (4 / 3 : ℝ) * C2Const * (Y : ℝ) ^ ((3 : ℝ) / 4)| ≤
      20000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
  set E : ℕ → ℝ := fun k => (∑ n ∈ Finset.Icc 1 k, (rhoCM n : ℝ)) - C2Const * (k : ℝ)
  have hE0 : E 0 = 0 := by simp [E]
  have hEdiff : ∀ n : ℕ, 1 ≤ n → (rhoCM n : ℝ) - C2Const = E n - E (n - 1) := by
    intro n hn
    simp only [E]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  -- Abel summation on sum_{n=1}^Y (rhoCM n - C2Const) * n^(-1/4)
  have habel : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Icc 1 K, ((rhoCM n : ℝ) - C2Const) * (n : ℝ) ^ (-(1 : ℝ) / 4) =
        E K * (K : ℝ) ^ (-(1 : ℝ) / 4) +
        ∑ n ∈ Finset.Icc 1 (K - 1), E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; simp; norm_num [E, rhoCM_one]
      · have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega), hEdiff (K + 1) (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [hIcc2, Finset.sum_insert (by simp; omega)]
        ring
  have hsum_split : (∑ n ∈ Finset.Icc 1 Y, compWeightRaw n) -
      C2Const * ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4) =
      ∑ n ∈ Finset.Icc 1 Y, ((rhoCM n : ℝ) - C2Const) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n hn
    simp only [Finset.mem_Icc] at hn
    unfold compWeightRaw
    rw [if_neg (by omega)]; ring
  have habel_bound : |∑ n ∈ Finset.Icc 1 Y, ((rhoCM n : ℝ) - C2Const) * (n : ℝ) ^ (-(1 : ℝ) / 4)| ≤
      18000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [habel Y hY]
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hterm1 : |E Y * (Y : ℝ) ^ (-(1 : ℝ) / 4)| ≤ 6000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hY_pos.le _)]
      have hEY : |E Y| ≤ 6000 * (Y : ℝ) ^ ((3 : ℝ) / 4) := sum_rhoCM_asymptotic hY
      calc |E Y| * (Y : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ (6000 * (Y : ℝ) ^ ((3 : ℝ) / 4)) * (Y : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hEY (Real.rpow_nonneg hY_pos.le _)
        _ = 6000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [mul_assoc, ← Real.rpow_add hY_pos]; norm_num
    have hterm2 : |∑ n ∈ Finset.Icc 1 (Y - 1),
        E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))| ≤
        12000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
      calc |∑ n ∈ Finset.Icc 1 (Y - 1),
            E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))|
          ≤ ∑ n ∈ Finset.Icc 1 (Y - 1),
              |E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 (Y - 1), 6000 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            apply Finset.sum_le_sum; intro n hn
            simp only [Finset.mem_Icc] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hstep := rpow_neg_quarter_step_bounds hn.1
            rw [abs_mul, abs_of_nonneg hstep.1]
            calc |E n| * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))
                ≤ (6000 * (n : ℝ) ^ ((3 : ℝ) / 4)) * (n : ℝ) ^ (-(5 : ℝ) / 4) :=
                  mul_le_mul (sum_rhoCM_asymptotic hn.1) hstep.2 hstep.1 (by positivity)
              _ = 6000 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
                  rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
        _ = 6000 * ∑ n ∈ Finset.Icc 1 (Y - 1), (n : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Finset.mul_sum]
        _ ≤ 6000 * ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
            · intro _ _ _; positivity
        _ ≤ 6000 * (2 * (Y : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le Y) (by norm_num)
        _ = 12000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by ring
    exact le_trans (abs_add_le _ _) (by linarith)
  have hmain_err : |C2Const * ((∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4)) -
      (4 / 3 : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4))| ≤ 2000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [abs_mul, abs_of_pos (by linarith [C2Const_bounds.1] : 0 < C2Const)]
    have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast hY) (by norm_num)
    calc C2Const * |(∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4)) - (4 / 3 : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4)|
        ≤ 1000 * 2 := mul_le_mul C2Const_bounds.2 (sum_rpow_neg_quarter_approx hY) (abs_nonneg _) (by norm_num)
      _ ≤ 2000 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by linarith
  have hdecomp : (∑ n ∈ Finset.Icc 1 Y, compWeightRaw n) - (4 / 3 : ℝ) * C2Const * (Y : ℝ) ^ ((3 : ℝ) / 4) =
      ((∑ n ∈ Finset.Icc 1 Y, compWeightRaw n) - C2Const * ∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4)) +
      C2Const * ((∑ n ∈ Finset.Icc 1 Y, (n : ℝ) ^ (-(1 : ℝ) / 4)) - (4 / 3 : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4)) := by
    ring
  rw [hdecomp, hsum_split]
  exact le_trans (abs_add_le _ _) (by linarith)

/-- Upper bound on mainTermA X matching mainTermA_lower up to a constant factor. -/
theorem mainTermA_upper {X : ℕ} (hX : 256 ≤ X) :
    mainTermA X ≤ 24 * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ) := by
  unfold mainTermA
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hterm : ∀ p ∈ oddPrimesIn X,
      ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    intro p _
    have h1 : maxEvenIdx X p - maxEvenIdx X p / p ≤ Nat.sqrt X / 2 :=
      le_trans (Nat.sub_le _ _) (maxEvenIdx_le_sqrt_div_two X p)
    have h2 : ((Nat.sqrt X / 2 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) / 2 := by
      have : 2 * (Nat.sqrt X / 2) ≤ Nat.sqrt X := Nat.mul_div_le (Nat.sqrt X) 2
      have : (2 : ℝ) * ((Nat.sqrt X / 2 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast this
      linarith
    have h3 : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le, sq]
      exact_mod_cast Nat.sqrt_le X
    have h1r : ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) ≤ ((Nat.sqrt X / 2 : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hmul_pow : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hX_pos]; norm_num
  calc ∑ p ∈ oddPrimesIn X, ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ)
      ≤ ∑ _p ∈ oddPrimesIn X, ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = ((oddPrimesIn X).card : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (48 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (oddPrimesIn_card_upper hX) (by positivity)
    _ = 24 * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ) := by rw [← hmul_pow]; ring

/-- Normalized comparison sequence matching mainTermA X and local density rho d / d. -/
noncomputable def compSeq (X n : ℕ) : ℝ :=
  (mainTermA X / ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4))) * compWeightRaw n

lemma compSeq_nonneg (X n : ℕ) : 0 ≤ compSeq X n := by
  unfold compSeq
  have hmain : 0 ≤ mainTermA X := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hC2 : 0 < C2Const := by linarith [C2Const_bounds.1]
  have hden : 0 ≤ (4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  exact mul_nonneg (div_nonneg hmain hden) (compWeightRaw_nonneg n)

private lemma sum_rhoCM_div_three_quarters_le {D : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) ≤
      60000 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
  -- Bound via compWeightRaw * d^(-1/2) <= sum_compWeightRaw_asymptotic via dyadic or direct Abel
  -- Even simpler: d^(-3/4) <= (d^(-1/4)) * (d^(-1/2)) and sum_{d=1}^D rhoCM d <= 7000 * D
  -- Apply Abel summation directly with S(k) = sum_{d=1}^k rhoCM d <= 7000 * k
  have hS_le : ∀ k : ℕ, 1 ≤ k → ∑ d ∈ Finset.Icc 1 k, (rhoCM d : ℝ) ≤ 7000 * (k : ℝ) := by
    intro k hk
    have h1 := (abs_le.mp (sum_rhoCM_asymptotic hk)).2
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) := by
      calc (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have hC2 := C2Const_bounds.2
    nlinarith
  set S : ℕ → ℝ := fun k => ∑ d ∈ Finset.Icc 1 k, (rhoCM d : ℝ)
  have habel : ∀ K : ℕ, 1 ≤ K →
      ∑ d ∈ Finset.Icc 1 K, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) =
        S K * (K : ℝ) ^ (-(3 : ℝ) / 4) +
        ∑ d ∈ Finset.Icc 1 (K - 1), S d * ((d : ℝ) ^ (-(3 : ℝ) / 4) - ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; simp; norm_num [S]
      · have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hSdiff : (rhoCM (K + 1) : ℝ) = S (K + 1) - S K := by
          simp only [S]; rw [hIcc, Finset.sum_insert (by simp)]; ring
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega), hSdiff]
        simp only [Nat.add_sub_cancel]
        rw [hIcc2, Finset.sum_insert (by simp; omega)]; ring
  rw [habel D hD]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have ht1 : S D * (D : ℝ) ^ (-(3 : ℝ) / 4) ≤ 7000 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
    calc S D * (D : ℝ) ^ (-(3 : ℝ) / 4)
        ≤ (7000 * (D : ℝ)) * (D : ℝ) ^ (-(3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (hS_le D hD) (Real.rpow_nonneg hD_pos.le _)
      _ = 7000 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 : (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(3 : ℝ) / 4) = (D : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hD_pos]; norm_num
          rw [Real.rpow_one] at h1
          rw [mul_assoc, h1]
  have hstep34 : ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ^ (-(3 : ℝ) / 4) - ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤ (d : ℝ) ^ (-(7 : ℝ) / 4) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + 1)
    have hpow_le : ((d + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) ^ ((3 : ℝ) / 4) ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
      rw [← Real.div_rpow hd1_pos.le hd_pos.le]
      have hge1 : 1 ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hle
      calc (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)
          ≤ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = ((d + 1 : ℕ) : ℝ) / (d : ℝ) := Real.rpow_one _
    set u : ℝ := ((d + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) ^ ((3 : ℝ) / 4)
    have hu_ge1 : 1 ≤ u := by
      rw [one_le_div (Real.rpow_pos_of_pos hd_pos _)]
      exact Real.rpow_le_rpow hd_pos.le hle (by norm_num)
    have hsub : ((d + 1 : ℕ) : ℝ) / (d : ℝ) = 1 + 1 / (d : ℝ) := by push_cast; field_simp
    have hfrac : (u - 1) / u ≤ 1 / (d : ℝ) := by
      calc (u - 1) / u ≤ (u - 1) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hu_ge1
        _ = u - 1 := div_one _
        _ ≤ 1 / (d : ℝ) := by linarith
    have heq : (d : ℝ) ^ (-(3 : ℝ) / 4) - ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) =
        (d : ℝ) ^ (-(3 : ℝ) / 4) * ((u - 1) / u) := by
      have h1 : (d : ℝ) ^ (-(3 : ℝ) / 4) = ((d : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg hd_pos.le]; ring_nf
      have h2 : ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) = (((d + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg hd1_pos.le]; ring_nf
      rw [h1, h2]
      have ha : (d : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
      have hb : ((d + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hd1_pos _).ne'
      dsimp only [u]; field_simp
    have hpow7 : (d : ℝ) ^ (-(3 : ℝ) / 4) * (1 / (d : ℝ)) = (d : ℝ) ^ (-(7 : ℝ) / 4) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; norm_num
    rw [heq, ← hpow7]
    exact mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hd_pos.le _)
  have hsum_neg34 : ∑ d ∈ Finset.Icc 1 (D - 1), (d : ℝ) ^ (-(3 : ℝ) / 4) ≤ 5 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
    have hterm : ∀ d ∈ Finset.Icc 1 (D - 1),
        (d : ℝ) ^ (-(3 : ℝ) / 4) ≤ 4 * ((d : ℝ) ^ ((1 : ℝ) / 4) - ((d - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      set v : ℝ := (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 4)
      have hv_nn : 0 ≤ v := Real.rpow_nonneg (by positivity) _
      have hv4 : v ^ (4 : ℕ) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
        rw [← Real.rpow_natCast v 4, ← Real.rpow_mul (by positivity)]; norm_num
      have hpoly : 1 - v ^ (4 : ℕ) ≤ 4 * (1 - v) := by
        have hv1 : v ≤ 1 := by
          have : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ 1 := by
            rw [div_le_one hd_pos]; exact_mod_cast (by omega : d - 1 ≤ d)
          exact Real.rpow_le_one (by positivity) this (by norm_num)
        have : 1 - v ^ (4 : ℕ) = (1 - v) * (1 + v + v ^ 2 + v ^ 3) := by ring
        have hle4 : 1 + v + v ^ 2 + v ^ 3 ≤ 4 := by nlinarith
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hd_pos.le ((1 : ℝ) / 4))
      have hlhs : (d : ℝ) ^ ((1 : ℝ) / 4) * (1 - v ^ (4 : ℕ)) = (d : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [hv4]
        have hsub : 1 - ((d - 1 : ℕ) : ℝ) / (d : ℝ) = (d : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one, Nat.cast_sub (by omega : 1 ≤ d)]; simp; field_simp; ring
        rw [hsub, ← Real.rpow_add hd_pos]; norm_num
      have hrhs : (d : ℝ) ^ ((1 : ℝ) / 4) * (4 * (1 - v)) =
          4 * ((d : ℝ) ^ ((1 : ℝ) / 4) - ((d - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
        have hv_eq : v = ((d - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) / (d : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.div_rpow (Nat.cast_nonneg _) hd_pos.le _
        rw [hv_eq]
        have hne : (d : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
        field_simp
      linarith
    have htele : ∀ K : ℕ,
        ∑ d ∈ Finset.Icc 1 K, 4 * ((d : ℝ) ^ ((1 : ℝ) / 4) - ((d - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) =
          4 * (K : ℝ) ^ ((1 : ℝ) / 4) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc ∑ d ∈ Finset.Icc 1 (D - 1), (d : ℝ) ^ (-(3 : ℝ) / 4)
        ≤ ∑ d ∈ Finset.Icc 1 (D - 1), 4 * ((d : ℝ) ^ ((1 : ℝ) / 4) - ((d - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
          Finset.sum_le_sum hterm
      _ = 4 * ((D - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := htele (D - 1)
      _ ≤ 4 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : D - 1 ≤ D)) (by norm_num)
      _ ≤ 5 * (D : ℝ) ^ ((1 : ℝ) / 4) := by linarith [Real.rpow_nonneg hD_pos.le ((1 : ℝ) / 4)]
  have ht2 : ∑ d ∈ Finset.Icc 1 (D - 1),
      S d * ((d : ℝ) ^ (-(3 : ℝ) / 4) - ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      35000 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
    calc ∑ d ∈ Finset.Icc 1 (D - 1),
          S d * ((d : ℝ) ^ (-(3 : ℝ) / 4) - ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
        ≤ ∑ d ∈ Finset.Icc 1 (D - 1), 7000 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
          apply Finset.sum_le_sum; intro d hd
          simp only [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hS_nn : 0 ≤ S d := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          calc S d * ((d : ℝ) ^ (-(3 : ℝ) / 4) - ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
              ≤ (7000 * (d : ℝ)) * (d : ℝ) ^ (-(7 : ℝ) / 4) :=
                mul_le_mul (hS_le d hd.1) (hstep34 d hd.1) (by
                  have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + 1)
                  have hq := Real.rpow_le_rpow hd_pos.le hle (by norm_num : (0 : ℝ) ≤ 3 / 4)
                  have h1 : (d : ℝ) ^ (-(3 : ℝ) / 4) = ((d : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
                    rw [← Real.rpow_neg hd_pos.le]; ring_nf
                  have h2 : ((d + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) = (((d + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
                    rw [← Real.rpow_neg (by positivity)]; ring_nf
                  rw [h1, h2]; linarith [inv_anti₀ (Real.rpow_pos_of_pos hd_pos _) hq]) (by positivity)
            _ = 7000 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
                have h1 : (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(7 : ℝ) / 4) = (d : ℝ) ^ (-(3 : ℝ) / 4) := by
                  rw [← Real.rpow_add hd_pos]; norm_num
                rw [Real.rpow_one] at h1
                rw [mul_assoc, h1]
      _ = 7000 * ∑ d ∈ Finset.Icc 1 (D - 1), (d : ℝ) ^ (-(3 : ℝ) / 4) := by rw [← Finset.mul_sum]
      _ ≤ 7000 * (5 * (D : ℝ) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hsum_neg34 (by norm_num)
      _ = 35000 * (D : ℝ) ^ ((1 : ℝ) / 4) := by ring
  have hD14_nn : (0 : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  linarith

/-- Power-saving Type I error bound for compSeq X n over oddSqfModuli D. -/
theorem compSeq_typeI_error_sum_bound {X D : ℕ} (hX : 256 ≤ X) (hD : 1 ≤ D) (hDX : D ≤ X) :
    (∑ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|) ≤
      (200000000000 : ℝ) * ((D : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) + (D : ℝ)) /
        Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hC2_lb : (1 : ℝ) / 6 ≤ C2Const := C2Const_bounds.1
  set α : ℝ := mainTermA X / ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4))
  have hα_nn : 0 ≤ α := by
    have hmain : 0 ≤ mainTermA X := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have : 0 < (4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    exact div_nonneg hmain this.le
  have hα_le : α ≤ 108 / Real.log (X : ℝ) := by
    have hden_ge : (2 / 9 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) ≤
        (4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (0 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      nlinarith
    calc α ≤ (24 * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)) /
              ((2 / 9 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
            exact div_le_div₀ (by positivity) (mainTermA_upper hX) (by positivity) hden_ge
      _ = 108 / Real.log (X : ℝ) := by
          have hne : (X : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
          field_simp; ring
  have hper_d : ∀ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X| ≤
        α * (22000 * (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) + 1) := by
    intro d hd
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdD⟩, hd_odd, hd_sqf⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hrho_eq : rhoCM d = rho d := rhoCM_eq_rho_of_odd_sqf hd_odd hd_sqf
    have hsum_eq : ∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n =
        α * (∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), compWeightRaw n -
          if d = 1 then 1 else 0) := by
      have hfactor : ∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n =
          α * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compWeightRaw n := by
        rw [Finset.mul_sum]; rfl
      rw [hfactor]; congr 1
      by_cases hd1_eq : d = 1
      · subst hd1_eq
        rw [if_pos rfl]
        have hIcc : (Finset.Icc 1 X).filter (fun n => 1 ∣ n) =
            insert 1 ((Finset.Icc 2 X).filter (fun n => 1 ∣ n)) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, one_dvd, and_true]; omega
        rw [hIcc, Finset.sum_insert (by simp), compWeightRaw_one]; ring
      · rw [if_neg hd1_eq, sub_zero]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h2, hX'⟩, hdvd⟩; exact ⟨⟨by omega, hX'⟩, hdvd⟩
        · rintro ⟨⟨h1, hX'⟩, hdvd⟩
          have hne1 : n ≠ 1 := by
            intro h; subst h; exact hd1_eq (Nat.dvd_one.mp hdvd)
          exact ⟨⟨by omega, hX'⟩, hdvd⟩
    have hbij : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), compWeightRaw n =
        compWeightRaw d * ∑ k ∈ Finset.Icc 1 (X / d), compWeightRaw k := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_bij (fun k _ => d * k)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hmul : d * k ≤ X := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hk.2; linarith
        exact ⟨⟨by nlinarith, hmul⟩, ⟨k, rfl⟩⟩
      · intro k₁ _ k₂ _ heq; exact mul_left_cancel₀ (by omega : d ≠ 0) heq
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        simp only [Finset.mem_Icc]
        have hk1 : 1 ≤ k := by
          by_contra h0; have : k = 0 := by omega
          rw [this, mul_zero] at hn; omega
        exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hn.1.2])⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact (compWeightRaw_mul hd1 hk.1).symm
    have hmain_eq : ((rho d : ℝ) / (d : ℝ)) * mainTermA X =
        α * (compWeightRaw d * ((4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4))) := by
      unfold compWeightRaw
      rw [if_neg (by omega : d ≠ 0), hrho_eq, Real.div_rpow hX_pos.le hd_pos.le]
      have hpow_d : (d : ℝ) ^ (-(1 : ℝ) / 4) / (d : ℝ) ^ ((3 : ℝ) / 4) = 1 / (d : ℝ) := by
        rw [← Real.rpow_sub hd_pos]; norm_num; exact Real.rpow_neg_one (d : ℝ)
      have hC2_ne : (4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := by positivity
      dsimp only [α]
      have hrew : (rho d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 4) *
          ((4 / 3 : ℝ) * C2Const * ((X : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) ^ ((3 : ℝ) / 4))) =
          ((rho d : ℝ) * ((d : ℝ) ^ (-(1 : ℝ) / 4) / (d : ℝ) ^ ((3 : ℝ) / 4))) *
            ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      rw [hrew, hpow_d]
      field_simp
    rw [hsum_eq, hbij, hmain_eq, ← mul_sub, abs_mul, abs_of_nonneg hα_nn]
    apply mul_le_mul_of_nonneg_left _ hα_nn
    set Q := X / d
    have hQ : 1 ≤ Q := Nat.div_pos (le_trans hdD hDX) hd1
    have hQ_err := sum_compWeightRaw_asymptotic hQ
    have hQ_le : (Q : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le X d)
    have hQ_ge : (X : ℝ) / (d : ℝ) - 1 ≤ (Q : ℝ) := by
      have hlt : X < d * (Q + 1) := by
        have hdiv := Nat.lt_div_mul_add (a := X) (by omega : 0 < d)
        dsimp only [Q]; nlinarith
      have : (X : ℝ) ≤ (d : ℝ) * ((Q : ℝ) + 1) := by exact_mod_cast hlt.le
      have : (X : ℝ) / (d : ℝ) ≤ (Q : ℝ) + 1 := (div_le_iff₀ hd_pos).mpr (by linarith)
      linarith
    have hpow_diff : |((Q : ℝ) ^ ((3 : ℝ) / 4)) - ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)| ≤
        ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hle1 : (Q : ℝ) ^ ((3 : ℝ) / 4) ≤ ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le (by norm_num)
      rw [abs_of_nonpos (by linarith), neg_sub]
      -- (X/d)^(3/4) - Q^(3/4) <= (X/d - Q) <= 1 <= (X/d)^(1/2)
      have hge1 : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast le_trans hdD hDX)
      have hsqrt_ge1 : (1 : ℝ) ≤ ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hge1 (by norm_num)
      have hlip : ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) - (Q : ℝ) ^ ((3 : ℝ) / 4) ≤ 1 := by
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        have hQ_pow : ((Q : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) + 1 := by
          have hu_le : (((Q : ℝ) + 1) / (Q : ℝ)) ^ ((3 : ℝ) / 4) ≤ ((Q : ℝ) + 1) / (Q : ℝ) := by
            have : 1 ≤ ((Q : ℝ) + 1) / (Q : ℝ) := by rw [one_le_div (by positivity)]; linarith
            calc (((Q : ℝ) + 1) / (Q : ℝ)) ^ ((3 : ℝ) / 4)
                ≤ (((Q : ℝ) + 1) / (Q : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le this (by norm_num)
              _ = ((Q : ℝ) + 1) / (Q : ℝ) := Real.rpow_one _
          rw [Real.div_rpow (by positivity) (by positivity)] at hu_le
          have h1 : ((Q : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) * (((Q : ℝ) + 1) / (Q : ℝ)) := by
            rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _), mul_comm] at hu_le
          have h2 : (Q : ℝ) ^ ((3 : ℝ) / 4) * (((Q : ℝ) + 1) / (Q : ℝ)) =
              (Q : ℝ) ^ ((3 : ℝ) / 4) + (Q : ℝ) ^ (-(1 : ℝ) / 4) := by
            have hne : (Q : ℝ) ≠ 0 := by positivity
            have hq : (Q : ℝ) ^ ((3 : ℝ) / 4) / (Q : ℝ) = (Q : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; norm_num
            calc (Q : ℝ) ^ ((3 : ℝ) / 4) * (((Q : ℝ) + 1) / (Q : ℝ))
                = (Q : ℝ) ^ ((3 : ℝ) / 4) + (Q : ℝ) ^ ((3 : ℝ) / 4) / (Q : ℝ) := by field_simp
              _ = (Q : ℝ) ^ ((3 : ℝ) / 4) + (Q : ℝ) ^ (-(1 : ℝ) / 4) := by rw [hq]
          have h3 : (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
            calc (Q : ℝ) ^ (-(1 : ℝ) / 4) ≤ (Q : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
              _ = 1 := Real.rpow_zero _
          linarith
        have hXd_le : ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) ≤ ((Q : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        linarith
      linarith
    have hinner : |(∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) -
        (4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)| ≤
        22000 * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hdecomp : (∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) -
          (4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4) =
          ((∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) - (4 / 3 : ℝ) * C2Const * (Q : ℝ) ^ ((3 : ℝ) / 4)) +
          (4 / 3 : ℝ) * C2Const * ((Q : ℝ) ^ ((3 : ℝ) / 4) - ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)) := by ring
      rw [hdecomp]
      have hQ12 : (Q : ℝ) ^ ((1 : ℝ) / 2) ≤ ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le (by norm_num)
      have hC2_ub := C2Const_bounds.2
      have h2 : |(4 / 3 : ℝ) * C2Const * ((Q : ℝ) ^ ((3 : ℝ) / 4) - ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4))| ≤
          2000 * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 / 3 : ℝ) * C2Const)]
        have : (4 / 3 : ℝ) * C2Const ≤ 2000 := by linarith
        exact mul_le_mul this hpow_diff (abs_nonneg _) (by norm_num)
      calc _ ≤ |(∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) - (4 / 3 : ℝ) * C2Const * (Q : ℝ) ^ ((3 : ℝ) / 4)| +
            |(4 / 3 : ℝ) * C2Const * ((Q : ℝ) ^ ((3 : ℝ) / 4) - ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4))| :=
            abs_add_le _ _
        _ ≤ 20000 * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) + 2000 * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) := by
            linarith
        _ = 22000 * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2) := by ring
    have hterm_ite : |(if d = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hpow_comb : compWeightRaw d * (((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2)) =
        (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      unfold compWeightRaw
      rw [if_neg (by omega : d ≠ 0), Real.div_rpow hX_pos.le hd_pos.le]
      have h1 : (d : ℝ) ^ (-(1 : ℝ) / 4) / (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [← Real.rpow_sub hd_pos]; norm_num
      calc (rhoCM d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 4) * ((X : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) ^ ((1 : ℝ) / 2))
          = (rhoCM d : ℝ) * ((d : ℝ) ^ (-(1 : ℝ) / 4) / (d : ℝ) ^ ((1 : ℝ) / 2)) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
        _ = (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [h1]
    have hrew2 : compWeightRaw d * ∑ k ∈ Finset.Icc 1 Q, compWeightRaw k - (if d = 1 then 1 else 0) -
        compWeightRaw d * ((4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)) =
        compWeightRaw d * ((∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) -
          (4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)) -
        (if d = 1 then 1 else 0) := by ring
    rw [hrew2]
    calc _ ≤ |compWeightRaw d * ((∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) -
              (4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4))| +
            |(if d = 1 then (1 : ℝ) else 0)| := abs_sub _ _
      _ = compWeightRaw d * |(∑ k ∈ Finset.Icc 1 Q, compWeightRaw k) -
              (4 / 3 : ℝ) * C2Const * ((X : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 4)| +
            |(if d = 1 then (1 : ℝ) else 0)| := by rw [abs_mul, abs_of_nonneg (compWeightRaw_nonneg d)]
      _ ≤ compWeightRaw d * (22000 * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2)) + 1 := by
            linarith [mul_le_mul_of_nonneg_left hinner (compWeightRaw_nonneg d)]
      _ = 22000 * (compWeightRaw d * ((X : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2)) + 1 := by ring
      _ = 22000 * (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) + 1 := by
            rw [hpow_comb]; ring
  have hsub : oddSqfModuli D ⊆ Finset.Icc 1 D := by
    intro d hd; simp only [oddSqfModuli, Finset.mem_filter] at hd; exact hd.1
  have hsum_odd : ∑ d ∈ oddSqfModuli D, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) ≤
      60000 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
    calc ∑ d ∈ oddSqfModuli D, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4)
        ≤ ∑ d ∈ Finset.Icc 1 D, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 60000 * (D : ℝ) ^ ((1 : ℝ) / 4) := sum_rhoCM_div_three_quarters_le hD
  have hcard_le : ((oddSqfModuli D).card : ℝ) ≤ (D : ℝ) := by
    have h1 : (oddSqfModuli D).card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (oddSqfModuli D).card ≤ D := by omega
    exact_mod_cast h2
  calc ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n) -
          ((rho d : ℝ) / (d : ℝ)) * mainTermA X|
      ≤ ∑ d ∈ oddSqfModuli D,
          α * (22000 * (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) + 1) :=
        Finset.sum_le_sum hper_d
    _ = α * (22000 * (X : ℝ) ^ ((1 : ℝ) / 2) *
          (∑ d ∈ oddSqfModuli D, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4)) +
          ((oddSqfModuli D).card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.mul_sum]
        congr 1; congr 1
        apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ (108 / Real.log (X : ℝ)) *
          (22000 * (X : ℝ) ^ ((1 : ℝ) / 2) * (60000 * (D : ℝ) ^ ((1 : ℝ) / 4)) + (D : ℝ)) := by
        apply mul_le_mul hα_le _ (by positivity) (by positivity)
        have hmul1 : 22000 * (X : ℝ) ^ ((1 : ℝ) / 2) *
            (∑ d ∈ oddSqfModuli D, (rhoCM d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4)) ≤
            22000 * (X : ℝ) ^ ((1 : ℝ) / 2) * (60000 * (D : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hsum_odd (by positivity)
        linarith
    _ ≤ (200000000000 : ℝ) * ((D : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) + (D : ℝ)) /
          Real.log (X : ℝ) := by
        have hA_nn : 0 ≤ (D : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hlogX_pos.le
        nlinarith

/-- Lower bound for the sum of `compSeq X` over primes r <= X. -/
theorem compSeq_primes_lower_bound :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (1 / 100000 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2 ≤
        ∑ r ∈ (Finset.Icc 2 X).filter Nat.Prime, compSeq X r := by
  obtain ⟨C_pi, hCpi_pos, hpi⟩ := primeCountAP_grh_bound
  set B : ℝ := 64 * C_pi * (Real.log 4 + 1)
  have hB_pos : 0 < B := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  -- Choose X₀ >= 100000 such that X^(5/32) >= B, e.g. X₀ = max 100000 (Nat.ceil (B ^ 7) + 1)
  set X₀ : ℕ := max 100000 (Nat.ceil (B ^ (7 : ℕ)) + 1)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX100k : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_le : Real.log (X : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 16) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 16))
    rw [Real.log_rpow hX_pos] at h1
    linarith
  have hX_532 : B ≤ (X : ℝ) ^ ((5 : ℝ) / 32) := by
    have hX_gtB7 : B ^ (7 : ℕ) ≤ (X : ℝ) := by
      have h1 : Nat.ceil (B ^ (7 : ℕ)) ≤ X := by
        have := le_trans (le_max_right 100000 (Nat.ceil (B ^ (7 : ℕ)) + 1)) hX; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h1 : B = (B ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_natCast B 7, ← Real.rpow_mul hB_pos.le]; norm_num
    calc B = (B ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := h1
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 7) := Real.rpow_le_rpow (by positivity) hX_gtB7 (by norm_num)
      _ ≤ (X : ℝ) ^ ((5 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hpi_err : C_pi * (Real.log (4 : ℝ) + 1) * (X : ℝ) ^ ((25 : ℝ) / 32) ≤
      (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
    rw [le_div_iff₀ hlogX_pos]
    have hpow_comb : (X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ ((1 : ℝ) / 16) * (X : ℝ) ^ ((5 : ℝ) / 32) =
        (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have hmul : B * ((X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ ((1 : ℝ) / 16)) ≤ (X : ℝ) := by
      calc B * ((X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ ((1 : ℝ) / 16))
          ≤ (X : ℝ) ^ ((5 : ℝ) / 32) * ((X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ ((1 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_right hX_532 (by positivity)
        _ = (X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ ((1 : ℝ) / 16) * (X : ℝ) ^ ((5 : ℝ) / 32) := by ring
        _ = (X : ℝ) := hpow_comb
    have hlog4_pos : 0 < Real.log (4 : ℝ) + 1 := by
      have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num); linarith
    calc C_pi * (Real.log (4 : ℝ) + 1) * (X : ℝ) ^ ((25 : ℝ) / 32) * Real.log (X : ℝ)
        ≤ C_pi * (Real.log (4 : ℝ) + 1) * (X : ℝ) ^ ((25 : ℝ) / 32) * (16 * (X : ℝ) ^ ((1 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_left hlogX_le (by positivity)
      _ = (1 / 4 : ℝ) * (B * ((X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ ((1 : ℝ) / 16))) := by
          dsimp only [B]; ring
      _ ≤ (1 / 4 : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_left hmul (by norm_num)
  have hpi41 : (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ (primeCountAP 4 1 (X : ℝ) : ℝ) := by
    have hgrh := hpi 4 1 X (by omega) (by decide) (by omega)
    have htot4 : (Nat.totient 4 : ℝ) = 2 := by
      rw [show Nat.totient 4 = 2 by decide]; norm_num
    rw [htot4] at hgrh
    have hlow := (abs_le.mp hgrh).1
    push_cast at hlow
    have hli := liMain_ge_div_log (by omega : 2 ≤ X)
    have hli2 : (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ liMain X / 2 := by
      have : (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ) = ((X : ℝ) / Real.log (X : ℝ)) / 2 := by ring
      linarith
    have hq : (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ) - (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring
    linarith
  have hS1_sub : (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ p % 4 = 1) ⊆
      (Finset.Icc 2 X).filter Nat.Prime := fun p hp => by
    simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hS1_card : ((Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card =
      primeCountAP 4 1 (X : ℝ) := by
    unfold primeCountAP
    rw [Nat.floor_natCast]
    congr 1
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp2, hpX⟩, hpr, hmod⟩; exact ⟨⟨by omega, hpX⟩, hpr, by simpa using hmod⟩
    · rintro ⟨⟨hp1, hpX⟩, hpr, hmod⟩; exact ⟨⟨hpr.two_le, hpX⟩, hpr, by simpa using hmod⟩
  have hsum_raw : (1 / 2 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ) ≤
      ∑ r ∈ (Finset.Icc 2 X).filter Nat.Prime, compWeightRaw r := by
    have hterm_ge : ∀ r ∈ (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        2 * (X : ℝ) ^ (-(1 : ℝ) / 4) ≤ compWeightRaw r := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      unfold compWeightRaw
      rw [if_neg (by omega : r ≠ 0), rhoCM_prime hr.2.1, if_pos hr.2.2]
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hq : (r : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hr_pos.le (by exact_mod_cast hr.1.2) (by norm_num)
      have h1 : (X : ℝ) ^ (-(1 : ℝ) / 4) = ((X : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg hX_pos.le]; ring_nf
      have h2 : (r : ℝ) ^ (-(1 : ℝ) / 4) = ((r : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg hr_pos.le]; ring_nf
      rw [h1, h2]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _) hq
    have hpow_comb : (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      rwa [Real.rpow_one] at h1
    calc (1 / 2 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)
        = ((1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) * (2 * (X : ℝ) ^ (-(1 : ℝ) / 4)) := by
            rw [← hpow_comb]; ring
      _ ≤ (primeCountAP 4 1 (X : ℝ) : ℝ) * (2 * (X : ℝ) ^ (-(1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hpi41 (by positivity)
      _ = ∑ _r ∈ (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
            (2 * (X : ℝ) ^ (-(1 : ℝ) / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hS1_card]
      _ ≤ ∑ r ∈ (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ p % 4 = 1), compWeightRaw r :=
            Finset.sum_le_sum hterm_ge
      _ ≤ ∑ r ∈ (Finset.Icc 2 X).filter Nat.Prime, compWeightRaw r :=
            Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ => compWeightRaw_nonneg _)
  set α : ℝ := mainTermA X / ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4))
  have hα_ge : (3 / 128000 : ℝ) / Real.log (X : ℝ) ≤ α := by
    have hC2_pos : 0 < C2Const := by linarith [C2Const_bounds.1]
    have hC2_ub : C2Const ≤ 1000 := C2Const_bounds.2
    have hden_le : (4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4) ≤
        (4000 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (0 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      nlinarith
    have hmain_lb := mainTermA_lower hX100k
    calc (3 / 128000 : ℝ) / Real.log (X : ℝ)
        = ((1 / 32 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)) /
            ((4000 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
            have hne : (X : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
            field_simp; ring
      _ ≤ mainTermA X / ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4)) :=
            div_le_div₀ (le_trans (by positivity) hmain_lb) hmain_lb
              (mul_pos (mul_pos (by norm_num) hC2_pos) (Real.rpow_pos_of_pos hX_pos _)) hden_le
  have hfactor : ∑ r ∈ (Finset.Icc 2 X).filter Nat.Prime, compSeq X r =
      α * ∑ r ∈ (Finset.Icc 2 X).filter Nat.Prime, compWeightRaw r := by
    rw [Finset.mul_sum]; rfl
  rw [hfactor]
  calc (1 / 100000 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2
      ≤ ((3 / 128000 : ℝ) / Real.log (X : ℝ)) *
          ((1 / 2 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)) := by
          have h1 : ((3 / 128000 : ℝ) / Real.log (X : ℝ)) *
              ((1 / 2 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)) =
              (3 / 256000 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2 := by ring
          rw [h1]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
          nlinarith
    _ ≤ α * ∑ r ∈ (Finset.Icc 2 X).filter Nat.Prime, compWeightRaw r :=
          mul_le_mul hα_ge hsum_raw (by positivity) (by
            have : (0 : ℝ) < (3 / 128000 : ℝ) / Real.log (X : ℝ) := by positivity
            linarith)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
