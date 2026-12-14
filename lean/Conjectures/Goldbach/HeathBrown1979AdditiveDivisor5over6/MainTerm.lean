import Mathlib

open Finset Filter ArithmeticFunction
open scoped Topology Moebius

namespace HBAdditiveDivisor

noncomputable section

private def hbHarmonic (n : ℕ) : ℝ := (harmonic n : ℚ)

private lemma hbHarmonic_succ (n : ℕ) :
    hbHarmonic (n + 1) = hbHarmonic n + 1 / ((n : ℝ) + 1) := by
  simp [hbHarmonic, harmonic_succ, one_div]

private lemma hbIcc_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext k
  simp only [mem_Icc, mem_insert]
  omega

private lemma hbHarmonic_sum (n : ℕ) :
    (∑ k ∈ Icc 1 n, 1 / (k : ℝ)) = hbHarmonic n := by
  induction n with
  | zero => simp [hbHarmonic]
  | succ n ih =>
    rw [hbIcc_succ, sum_insert (by simp), ih, hbHarmonic_succ]
    push_cast
    ring

private def hbWeight (x : ℝ) (q u : ℕ) : ℝ :=
  (x ^ 2 - (max q u : ℕ) ^ 2) / ((q : ℝ) * (u : ℝ))

private def hbBox (x : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n, hbWeight x q u

private lemma hbBox_eq (x : ℝ) (n : ℕ) :
    hbBox x n = x ^ 2 * (hbHarmonic n) ^ 2 -
      ((n : ℝ) * (n + 1)) * (hbHarmonic n - 1 / 2) := by
  induction n with
  | zero => simp [hbBox, hbHarmonic]
  | succ n ih =>
    let t : ℝ := (n : ℝ) + 1
    have ht : t ≠ 0 := by dsimp [t]; positivity
    have hmem : n + 1 ∉ Icc 1 n := by simp
    have row : (∑ k ∈ Icc 1 n, hbWeight x (n + 1) k) =
        ((x ^ 2 - t ^ 2) / t) * hbHarmonic n := by
      rw [← hbHarmonic_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ n + 1 := (mem_Icc.mp hk).2.trans (Nat.le_succ n)
      simp only [hbWeight, max_eq_left hk', Nat.cast_add, Nat.cast_one, t]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by
        have := (mem_Icc.mp hk).1
        omega)
      have ht0 : (n : ℝ) + 1 ≠ 0 := ht
      field_simp
    have col : (∑ k ∈ Icc 1 n, hbWeight x k (n + 1)) =
        ((x ^ 2 - t ^ 2) / t) * hbHarmonic n := by
      rw [← row]
      apply sum_congr rfl
      intro k hk
      simp only [hbWeight, max_comm k, mul_comm (k : ℝ)]
    have sq : hbWeight x (n + 1) (n + 1) = (x ^ 2 - t ^ 2) / t ^ 2 := by
      simp [hbWeight, t, pow_two]
    rw [hbBox, hbIcc_succ, sum_insert hmem, sum_insert hmem]
    simp_rw [sum_insert hmem, sum_add_distrib]
    rw [row, col, sq, ← hbBox, ih, hbHarmonic_succ]
    push_cast
    change _ = x ^ 2 * (hbHarmonic n + 1 / t) ^ 2 - t * (t + 1) *
      (hbHarmonic n + 1 / t - 1 / 2)
    dsimp [t] at ht ⊢
    field_simp
    ring

private def hbPolynomial (z : ℝ) : ℝ :=
  (z + Real.eulerMascheroniConstant) ^ 2 - (z + Real.eulerMascheroniConstant) + 1 / 2

private lemma hbHarmonic_error {x : ℝ} (hx : 1 ≤ x) :
    |hbHarmonic ⌊x⌋₊ - (Real.log x + Real.eulerMascheroniConstant)| ≤ 2 / x := by
  let n := ⌊x⌋₊
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hn : 1 ≤ n := (Nat.le_floor_iff hx0.le).mpr (by simpa using hx)
  have hn' : n ≠ 0 := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hn2 : x ≤ 2 * (n : ℝ) := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have l₁ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [Real.eulerMascheroniSeq', hn', ite_false] at l₁
  change Real.eulerMascheroniConstant < hbHarmonic n - Real.log n at l₁
  have l₂ := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  change hbHarmonic n - Real.log ((n : ℝ) + 1) < Real.eulerMascheroniConstant at l₂
  have l₃ := Real.log_le_sub_one_of_pos (div_pos hx0 hn0)
  rw [Real.log_div hx0.ne' hn0.ne'] at l₃
  have l₄ := Real.log_le_sub_one_of_pos (div_pos (show 0 < (n : ℝ) + 1 by positivity) hx0)
  rw [Real.log_div (by positivity) hx0.ne'] at l₄
  have hdiv₁ : x / n - 1 ≤ 2 / x := by
    calc
      x / n - 1 = (x - n) / n := by field_simp
      _ ≤ 1 / n := (div_le_div_iff_of_pos_right hn0).mpr (by linarith)
      _ ≤ 2 / x := (div_le_div_iff₀ hn0 hx0).mpr (by linarith)
  have hdiv₂ : ((n : ℝ) + 1) / x - 1 ≤ 2 / x := by
    have he : ((n : ℝ) + 1) / x - 1 = ((n : ℝ) + 1 - x) / x := by field_simp
    rw [he]
    exact (div_le_div_iff_of_pos_right hx0).mpr (by linarith)
  change |hbHarmonic n - (Real.log x + Real.eulerMascheroniConstant)| ≤ 2 / x
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma hbGamma_abs : |Real.eulerMascheroniConstant| ≤ 1 := by
  have h₁ := Real.one_half_lt_eulerMascheroniConstant
  have h₂ := Real.eulerMascheroniConstant_lt_two_thirds
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hbBox_error_large {x : ℝ} (hx : 1 ≤ x) :
    |hbBox x ⌊x⌋₊ - x ^ 2 * hbPolynomial (Real.log x)| ≤ 64 * x ^ (3 / 2 : ℝ) := by
  let N := ⌊x⌋₊
  let H := hbHarmonic N
  let L := Real.log x + Real.eulerMascheroniConstant
  let S := Real.sqrt x
  have hx0 : 0 < x := by linarith
  have hS : 1 ≤ S := by
    simpa [S] using Real.sqrt_le_sqrt hx
  have hn₁ : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hn₂ : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hn₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hdiff : |H - L| ≤ 2 / x := hbHarmonic_error hx
  have log_bound := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at log_bound
  have hL : |L| ≤ 3 * S := by
    calc
      _ ≤ |Real.log x| + |Real.eulerMascheroniConstant| := abs_add_le ..
      _ ≤ 3 * S := by
        rw [abs_of_nonneg (Real.log_nonneg hx)]
        linarith [hbGamma_abs]
  have hH : |H| ≤ 5 * S := by
    have hxinv : 2 / x ≤ 2 := (div_le_iff₀ hx0).mpr (by linarith)
    calc
      |H| = |(H - L) + L| := by ring_nf
      _ ≤ |H - L| + |L| := abs_add_le ..
      _ ≤ 5 * S := by linarith
  have hr : |H + L - 1| ≤ 9 * S := by
    calc
      _ ≤ |H + L| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ (|H| + |L|) + |(1 : ℝ)| := add_le_add_left (abs_add_le ..) _
      _ ≤ 9 * S := by norm_num; linarith
  have hh : |H - 1 / 2| ≤ 6 * S := by
    calc
      _ ≤ |H| + |(1 / 2 : ℝ)| := abs_sub _ _
      _ ≤ 6 * S := by norm_num; linarith
  have hN : |x ^ 2 - ((N : ℝ) * (N + 1))| ≤ x := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul hn₁ (show (N : ℝ) + 1 ≤ x + 1 by linarith) (by positivity) hx0.le]
    · nlinarith [mul_le_mul (show x - 1 ≤ (N : ℝ) by linarith) hn₂ hx0.le hn₀]
  have heq : hbBox x N - x ^ 2 * hbPolynomial (Real.log x) =
      x ^ 2 * (H - L) * (H + L - 1) + (x ^ 2 - (N : ℝ) * (N + 1)) * (H - 1 / 2) := by
    rw [hbBox_eq]
    simp only [hbPolynomial, H, L]
    ring
  have hp : x * S = x ^ (3 / 2 : ℝ) := by
    dsimp [S]
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    norm_num
  change |hbBox x N - _| ≤ _
  rw [heq]
  calc
    _ ≤ |x ^ 2 * (H - L) * (H + L - 1)| + |(x ^ 2 - (N : ℝ) * (N + 1)) * (H - 1 / 2)| :=
      abs_add_le ..
    _ ≤ x ^ 2 * (2 / x) * (9 * S) + x * (6 * S) := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg x)]
      gcongr
    _ ≤ 64 * x ^ (3 / 2 : ℝ) := by
      have he : x ^ 2 * (2 / x) = 2 * x := by field_simp
      rw [he, ← hp]
      nlinarith [mul_nonneg hx0.le (show 0 ≤ S by positivity)]

private lemma hbBox_error {x : ℝ} (hx : 0 < x) :
    |hbBox x ⌊x⌋₊ - x ^ 2 * hbPolynomial (Real.log x)| ≤ 64 * x ^ (3 / 2 : ℝ) := by
  by_cases hx' : 1 ≤ x
  · exact hbBox_error_large hx'
  have hx1 : x < 1 := lt_of_not_ge hx'
  have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
  let t := x ^ (1 / 4 : ℝ)
  let z := Real.log x + Real.eulerMascheroniConstant
  have ht : 0 ≤ t := by positivity
  have hto : t ≤ 1 := Real.rpow_le_one hx.le hx1.le (by norm_num)
  have hlog : |Real.log x| * t ≤ 4 := by
    have he := (Real.abs_log_mul_self_rpow_lt x (1 / 4) hx hx1.le (by norm_num)).le
    rw [abs_mul, abs_of_nonneg ht] at he
    norm_num at he
    exact he
  have hz : t * |z| ≤ 5 := calc
    _ ≤ t * (|Real.log x| + |Real.eulerMascheroniConstant|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) ht
    _ ≤ 5 := by
      rw [mul_add, mul_comm t |Real.log x|]
      nlinarith [mul_le_mul hto hbGamma_abs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  have hz' : t * |z - 1| ≤ 6 := calc
    _ ≤ t * (|z| + |(1 : ℝ)|) := mul_le_mul_of_nonneg_left (abs_sub ..) ht
    _ ≤ 6 := by rw [abs_one, mul_add, mul_one]; linarith
  have habs : t ^ 2 * |hbPolynomial (Real.log x)| ≤ 64 := by
    have hpoly : hbPolynomial (Real.log x) = z * (z - 1) + 1 / 2 := by
      simp only [hbPolynomial, z]
      ring
    rw [hpoly]
    calc
      _ ≤ t ^ 2 * (|z * (z - 1)| + |(1 / 2 : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le ..) (sq_nonneg _)
      _ = (t * |z|) * (t * |z - 1|) + t ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        ring
      _ ≤ 64 := by
        have hzz := mul_le_mul hz hz' (by positivity) (by norm_num : (0 : ℝ) ≤ 5)
        nlinarith [mul_le_mul hto hto ht (by norm_num : (0 : ℝ) ≤ 1)]
  have hp : x ^ 2 = x ^ (3 / 2 : ℝ) * t ^ 2 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    convert (Real.rpow_natCast x 2).symm using 2
    norm_num
  rw [hfloor, show hbBox x 0 = 0 by simp [hbBox], zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg x), hp, mul_assoc, mul_comm (64 : ℝ)]
  gcongr

private lemma hbMoebius_abs (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

/- The evaluation via the zeta L-series follows the proof in the divisor square summatory module. -/
private lemma hbMoebius_zeta : HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2)
    (6 / Real.pi ^ 2) := by
  have h : 1 < (2 : ℂ).re := by norm_num
  have hm := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h).LSeriesHasSum
  have he := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h, riemannZeta_two] at he
  have hc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have val : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hc)).mpr
    linear_combination (6 : ℂ) * he
  rw [val] at hm
  apply Complex.hasSum_ofReal.mp
  push_cast
  refine HasSum.congr_fun hm (fun n => ?_)
  rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0)]
  simp

private def hbCoprimeBox (x : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n, if q.Coprime u then hbWeight x q u else 0

private lemma hbCommonDivisor_sum {q u n : ℕ} (hq : q ∈ Icc 1 n)
    (_hu : u ∈ Icc 1 n) :
    (∑ d ∈ Icc 1 n, if d ∣ q ∧ d ∣ u then (μ d : ℝ) else 0) =
      if q.Coprime u then 1 else 0 := by
  have hg : q.gcd u ≠ 0 := by
    have hq' := (mem_Icc.mp hq).1
    exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
  have hs : (Icc 1 n).filter (fun d => d ∣ q ∧ d ∣ u) = (q.gcd u).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨Nat.dvd_gcd h₁ h₂, hg⟩
    · intro h
      have h₁ : d ∣ q := h.1.trans (Nat.gcd_dvd_left q u)
      have h₂ : d ∣ u := h.1.trans (Nat.gcd_dvd_right q u)
      have hq' : 0 < q := by have := (mem_Icc.mp hq).1; omega
      exact ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
        intro hd
        simp [hd, hq'.ne'] at h₁), (Nat.le_of_dvd hq' h₁).trans (mem_Icc.mp hq).2⟩, h₁, h₂⟩
  have h := congrArg (fun F : ArithmeticFunction ℝ => F (q.gcd u))
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  rw [coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  rw [← sum_filter, hs]
  simpa [Nat.Coprime] using h

private lemma hbFilter_multiples (d N : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    (∑ k ∈ (Icc 1 N).filter (fun k => d ∣ k), F k) =
      ∑ j ∈ Icc 1 (N / d), F (d * j) := by
  symm
  apply sum_bij (fun j _ => d * j)
  · intro j hj
    rcases mem_Icc.mp hj with ⟨hj₁, hj₂⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d j⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega))
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hj₂
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro k hk
    obtain ⟨hk, j, rfl⟩ := mem_filter.mp hk
    rcases mem_Icc.mp hk with ⟨hk₁, hk₂⟩
    have hj₁ : 1 ≤ j := by
      by_contra! hj
      have : j = 0 := by omega
      simp [this] at hk₁
    exact ⟨j, mem_Icc.mpr ⟨hj₁, (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hk₂)⟩, rfl⟩
  · intro j hj
    rfl

private lemma hbWeight_scale (x : ℝ) (d q u : ℕ) (hd : 0 < d) :
    hbWeight x (d * q) (d * u) = hbWeight (x / d) q u := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rcases le_total q u with h | h
  · have h' := Nat.mul_le_mul_left d h
    simp only [hbWeight, max_eq_right h, max_eq_right h', Nat.cast_mul]
    field_simp
  · have h' := Nat.mul_le_mul_left d h
    simp only [hbWeight, max_eq_left h, max_eq_left h', Nat.cast_mul]
    field_simp

private lemma hbCoprimeBox_eq (x : ℝ) (n : ℕ) :
    hbCoprimeBox x n = ∑ d ∈ Icc 1 n, (μ d : ℝ) * hbBox (x / d) (n / d) := by
  classical
  unfold hbCoprimeBox
  calc
    _ = ∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
        if d ∣ q ∧ d ∣ u then (μ d : ℝ) * hbWeight x q u else 0 := by
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro u hu
      have he : (∑ d ∈ Icc 1 n, if d ∣ q ∧ d ∣ u then (μ d : ℝ) * hbWeight x q u else 0) =
          (∑ d ∈ Icc 1 n, if d ∣ q ∧ d ∣ u then (μ d : ℝ) else 0) * hbWeight x q u := by
        rw [sum_mul]
        apply sum_congr rfl
        intro d hd
        split_ifs <;> simp
      rw [he, hbCommonDivisor_sum hq hu]
      split_ifs <;> simp
    _ = ∑ d ∈ Icc 1 n, ∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n,
        if d ∣ q ∧ d ∣ u then (μ d : ℝ) * hbWeight x q u else 0 := by
      trans ∑ q ∈ Icc 1 n, ∑ d ∈ Icc 1 n, ∑ u ∈ Icc 1 n,
        if d ∣ q ∧ d ∣ u then (μ d : ℝ) * hbWeight x q u else 0
      · exact sum_congr rfl (fun q _ => sum_comm)
      · exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hd' : 0 < d := by have := (mem_Icc.mp hd).1; omega
      have he : (∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n,
          if d ∣ q ∧ d ∣ u then (μ d : ℝ) * hbWeight x q u else 0) =
          ∑ q ∈ (Icc 1 n).filter (fun q => d ∣ q),
            ∑ u ∈ (Icc 1 n).filter (fun u => d ∣ u), (μ d : ℝ) * hbWeight x q u := by
        simp only [sum_filter]
        apply sum_congr rfl
        intro q hq
        by_cases hq' : d ∣ q <;> simp [hq']
      rw [he, hbFilter_multiples d n hd']
      simp_rw [hbFilter_multiples d n hd', hbWeight_scale x d _ _ hd', ← mul_sum, hbBox]

private lemma hbRpow_summable : Summable (fun n : ℕ => (n : ℝ) ^ (-3 / 2 : ℝ)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

private lemma hbMoebius_moment (a b c : ℝ) :
    Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2 *
      (a * (Real.log n) ^ 2 + b * Real.log n + c)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (f := fun n : ℕ => (16 * |a| + 4 * |b| + |c|) * (n : ℝ) ^ (-3 / 2 : ℝ))
    _ (hbRpow_summable.mul_left _)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  let t := (n : ℝ) ^ (1 / 4 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog : Real.log n ≤ 4 * t := by
    have h := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 4)
    change Real.log n ≤ t / (1 / 4) at h
    linarith
  have hpoly : |a * (Real.log n) ^ 2 + b * Real.log n + c| ≤
      (16 * |a| + 4 * |b| + |c|) * t ^ 2 := by
    calc
      _ ≤ |a * (Real.log n) ^ 2 + b * Real.log n| + |c| := abs_add_le ..
      _ ≤ (|a * (Real.log n) ^ 2| + |b * Real.log n|) + |c| := by
        exact add_le_add_left (abs_add_le ..) _
      _ = (|a| * (Real.log n) ^ 2 + |b| * Real.log n) + |c| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (Real.log n)), abs_of_nonneg hlog0]
      _ ≤ |a| * (4 * t) ^ 2 + |b| * (4 * t ^ 2) + |c| * t ^ 2 := by
        have hlog' : Real.log n ≤ 4 * t ^ 2 := by nlinarith
        have ht' : 1 ≤ t ^ 2 := by nlinarith
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) ht'
      _ = _ := by ring
  have hb : t ^ 2 = (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hn0.le]
    rw [← Real.rpow_natCast (n : ℝ) 2]
    rw [← Real.rpow_add hn0]
    norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  calc
    _ ≤ (1 / (n : ℝ) ^ 2) * ((16 * |a| + 4 * |b| + |c|) * t ^ 2) := by
      gcongr
      exact hbMoebius_abs n
    _ = _ := by rw [hb]; field_simp

private def hbM₁ : ℝ :=
  ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 * (-2 * Real.log n + 2 * Real.eulerMascheroniConstant - 1)

private def hbM₀ : ℝ :=
  ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 * hbPolynomial (-Real.log n)

private lemma hbMoebius_main_hasSum (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => (μ n : ℝ) * ((x / n) ^ 2 * hbPolynomial (Real.log (x / n))))
      (x ^ 2 * ((6 / Real.pi ^ 2) * (Real.log x) ^ 2 + hbM₁ * Real.log x + hbM₀)) := by
  have h₁ : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2 *
      (-2 * Real.log n + 2 * Real.eulerMascheroniConstant - 1)) := by
    convert hbMoebius_moment 0 (-2) (2 * Real.eulerMascheroniConstant - 1) using 2
    ring
  have h₀ : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2 * hbPolynomial (-Real.log n)) := by
    convert hbMoebius_moment 1 (1 - 2 * Real.eulerMascheroniConstant) (hbPolynomial 0) using 2
    simp only [hbPolynomial]
    ring
  have hs := (((hbMoebius_zeta.mul_right ((Real.log x) ^ 2)).add
    (h₁.hasSum.mul_right (Real.log x))).add h₀.hasSum).mul_left (x ^ 2)
  refine hs.congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.log_div hx.ne' hn']
  field_simp
  simp only [hbPolynomial]
  ring

private lemma hbCoprimeBox_error (x : ℝ) (hx : 0 < x) :
    |hbCoprimeBox x ⌊x⌋₊ -
      x ^ 2 * ((6 / Real.pi ^ 2) * (Real.log x) ^ 2 + hbM₁ * Real.log x + hbM₀)| ≤
      (64 * ∑' n : ℕ, (n : ℝ) ^ (-3 / 2 : ℝ)) * x ^ (3 / 2 : ℝ) := by
  let F (n : ℕ) := (μ n : ℝ) * hbBox (x / n) ⌊x / (n : ℝ)⌋₊
  let G (n : ℕ) := (μ n : ℝ) * ((x / n) ^ 2 * hbPolynomial (Real.log (x / n)))
  have hF0 : ∀ n ∉ Icc 1 ⌊x⌋₊, F n = 0 := by
    intro n hn
    by_cases hz : n = 0
    · simp [F, hz]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hz
    have hn' : ⌊x⌋₊ < n := lt_of_not_ge (fun h => hn (mem_Icc.mpr ⟨hn1, h⟩))
    simp [F, Nat.floor_div_natCast, Nat.div_eq_of_lt hn', hbBox]
  have hF : Summable F := summable_of_ne_finset_zero hF0
  have hG := hbMoebius_main_hasSum x hx
  have hE : ∀ n : ℕ, ‖F n - G n‖ ≤ (64 * x ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    intro n
    by_cases hz : n = 0
    · simp [F, G, hz]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    have hbox := hbBox_error (div_pos hx hn0)
    change |(μ n : ℝ) * hbBox (x / n) ⌊x / (n : ℝ)⌋₊ -
      (μ n : ℝ) * ((x / n) ^ 2 * hbPolynomial (Real.log (x / n)))| ≤ _
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ 1 * (64 * (x / n) ^ (3 / 2 : ℝ)) := by
        gcongr
        exact hbMoebius_abs _
      _ = _ := by
        rw [one_mul, Real.div_rpow hx.le hn0.le, neg_div, Real.rpow_neg hn0.le, div_eq_mul_inv, mul_assoc]
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg (F n - G n)) hE
    (hbRpow_summable.mul_left _)
  have heq : (∑' n : ℕ, F n) = hbCoprimeBox x ⌊x⌋₊ := by
    rw [tsum_eq_sum hF0, hbCoprimeBox_eq]
    simp only [F, Nat.floor_div_natCast]
  rw [← heq, ← hG.tsum_eq, ← hF.tsum_sub hG.summable, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : ℕ, ‖F n - G n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (64 * x ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (-3 / 2 : ℝ) :=
      hnorm.tsum_le_tsum hE (hbRpow_summable.mul_left _)
    _ = _ := by rw [hbRpow_summable.tsum_mul_left]; ring

private def hbTriangle (x : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ ((Icc 1 n ×ˢ Icc 1 n).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.1.Coprime p.2)),
    (x ^ 2 - (p.2 : ℝ) ^ 2) / ((p.2 : ℝ) * p.1)

private lemma hbTriangle_eq (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hbCoprimeBox x n = 2 * hbTriangle x n + (x ^ 2 - 1) := by
  let A (q u : ℕ) := if q < u ∧ q.Coprime u then hbWeight x q u else 0
  have hA : hbTriangle x n = ∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n, A q u := by
    rw [hbTriangle, sum_filter, sum_product]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro u hu
    dsimp only [A]
    split_ifs with h
    · rw [hbWeight, max_eq_right h.1.le, mul_comm (q : ℝ)]
    · rfl
  have decomp (q u : ℕ) : (if q.Coprime u then hbWeight x q u else 0) =
      A q u + A u q + (if q = 1 then if u = 1 then x ^ 2 - 1 else 0 else 0) := by
    rcases lt_trichotomy q u with h | rfl | h
    · simp only [A, h, true_and, Nat.not_lt.mpr h.le, false_and, ite_false, add_zero]
      by_cases hq : q = 1
      · have hu : u ≠ 1 := by omega
        simp only [hq, hu, ite_true, ite_false, add_zero]
      · simp only [hq, ite_false, add_zero]
    · simp [A, Nat.coprime_self]
      split_ifs with h
      · simp [h, hbWeight]
      · rfl
    · have hs : hbWeight x q u = hbWeight x u q := by
        simp [hbWeight, max_comm, mul_comm (q : ℝ)]
      simp only [A, h, true_and, Nat.not_lt.mpr h.le, false_and, ite_false, zero_add]
      simp only [hs, Nat.coprime_comm (m := u) (n := q)]
      by_cases hq : q = 1
      · have hu : u ≠ 1 := by omega
        simp only [hq, hu, ite_true, ite_false, add_zero]
      · simp only [hq, ite_false, add_zero]
  rw [hbCoprimeBox, hA]
  simp_rw [decomp, sum_add_distrib]
  have hswap : (∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n, A u q) =
      ∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n, A q u := sum_comm
  have hdiag : (∑ q ∈ Icc 1 n, ∑ u ∈ Icc 1 n,
      if q = 1 then if u = 1 then x ^ 2 - 1 else 0 else 0) = x ^ 2 - 1 := by
    have hi : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_refl _, hn⟩
    simp [hi]
  rw [hswap, hdiag]
  ring

private def hbMainConstant : ℝ := 32 * (∑' n : ℕ, (n : ℝ) ^ (-3 / 2 : ℝ)) + 1

private lemma hbMainConstant_pos : 0 < hbMainConstant := by
  have hs : (0 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 / 2 : ℝ) := tsum_nonneg (fun n => by positivity)
  unfold hbMainConstant
  linarith

private lemma hbTriangle_error (x : ℝ) (hx : 1 ≤ x) :
    |hbTriangle x ⌊x⌋₊ - x ^ 2 / 2 *
      ((6 / Real.pi ^ 2) * (Real.log x) ^ 2 + hbM₁ * Real.log x + hbM₀ - 1)| ≤
      hbMainConstant * x ^ (3 / 2 : ℝ) := by
  let z := (6 / Real.pi ^ 2) * (Real.log x) ^ 2 + hbM₁ * Real.log x + hbM₀
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr (by simpa using hx)
  have h := hbCoprimeBox_error x hx0
  rw [hbTriangle_eq x hn] at h
  change |2 * hbTriangle x ⌊x⌋₊ + (x ^ 2 - 1) - x ^ 2 * z| ≤ _ at h
  have he : hbTriangle x ⌊x⌋₊ - x ^ 2 / 2 * (z - 1) =
      (1 / 2 : ℝ) * (2 * hbTriangle x ⌊x⌋₊ + (x ^ 2 - 1) - x ^ 2 * z) + 1 / 2 := by ring
  change |hbTriangle x ⌊x⌋₊ - x ^ 2 / 2 * (z - 1)| ≤ _
  rw [he]
  calc
    _ ≤ |(1 / 2 : ℝ) * (2 * hbTriangle x ⌊x⌋₊ + (x ^ 2 - 1) - x ^ 2 * z)| + |(1 / 2 : ℝ)| :=
      abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hp : (1 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
      unfold hbMainConstant
      linarith

def hbDensity (g M : ℕ) : ℝ :=
  ∑ p ∈ ((Icc 1 (M.sqrt / g) ×ˢ Icc 1 (M.sqrt / g)).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.1.Coprime p.2)),
    ((M : ℝ) - ((g : ℝ) * p.2) ^ 2) / ((g : ℝ) * p.2 * p.1)

private def hbDensityLinear (g : ℕ) : ℝ :=
  (hbM₁ / 2 - (6 / Real.pi ^ 2) * Real.log g) / (2 * (g : ℝ))

private def hbDensityConstant (g : ℕ) : ℝ :=
  ((6 / Real.pi ^ 2) * (Real.log g) ^ 2 - hbM₁ * Real.log g + hbM₀ - 1) / (2 * (g : ℝ))

private lemma hbSquareRoot_floor (M : ℕ) : ⌊Real.sqrt (M : ℝ)⌋₊ = M.sqrt := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  have h₁ : ((M.sqrt : ℝ) ^ 2) ≤ M := by exact_mod_cast Nat.sqrt_le' M
  have h₂ : (M : ℝ) < ((M.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' M
  exact ⟨(Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr h₁,
    (Real.sqrt_lt (Nat.cast_nonneg _) (by positivity)).mpr h₂⟩

private lemma hbDensity_error {g M : ℕ} (hg : 0 < g) (hM : g ^ 2 ≤ M) :
    |hbDensity g M - (M : ℝ) * ((6 / Real.pi ^ 2) / (8 * (g : ℝ)) * (Real.log M) ^ 2 +
      hbDensityLinear g * Real.log M + hbDensityConstant g)| ≤
      ((g : ℝ) * hbMainConstant) * (M : ℝ) ^ (3 / 4 : ℝ) := by
  let x := Real.sqrt (M : ℝ) / (g : ℝ)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hM0 : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M from (pow_pos hg 2).trans_le hM)
  have hx1 : 1 ≤ x := by
    apply (le_div_iff₀ hg0).mpr
    rw [one_mul]
    exact (Real.le_sqrt hg0.le hM0.le).mpr (by exact_mod_cast hM)
  have hcut : ⌊x⌋₊ = M.sqrt / g := by dsimp [x]; rw [Nat.floor_div_natCast, hbSquareRoot_floor]
  have hxx : x ^ 2 = (M : ℝ) / (g : ℝ) ^ 2 := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt hM0.le]
  have hlog : Real.log x = Real.log (M : ℝ) / 2 - Real.log g := by
    dsimp [x]
    rw [Real.log_div (Real.sqrt_pos.2 hM0).ne' hg0.ne', Real.log_sqrt hM0.le]
  have hdensity : hbDensity g M = (g : ℝ) * hbTriangle x ⌊x⌋₊ := by
    rw [hbDensity, hbTriangle, hcut, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [hxx]
    field_simp
  have hmain : (M : ℝ) * ((6 / Real.pi ^ 2) / (8 * (g : ℝ)) * (Real.log M) ^ 2 +
      hbDensityLinear g * Real.log M + hbDensityConstant g) =
      (g : ℝ) * (x ^ 2 / 2 *
        ((6 / Real.pi ^ 2) * (Real.log x) ^ 2 + hbM₁ * Real.log x + hbM₀ - 1)) := by
    rw [hxx, hlog, hbDensityLinear, hbDensityConstant]
    have hpi := Real.pi_ne_zero
    field_simp
    ring
  rw [hdensity, hmain, ← mul_sub, abs_mul, abs_of_nonneg hg0.le]
  calc
    _ ≤ (g : ℝ) * (hbMainConstant * x ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hbTriangle_error x hx1) hg0.le
    _ ≤ _ := by
      have hxx' : x ≤ Real.sqrt (M : ℝ) := div_le_self (Real.sqrt_nonneg _) hg1
      have hh : (Real.sqrt (M : ℝ)) ^ (3 / 2 : ℝ) = (M : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le]
        norm_num
      rw [← hh, mul_assoc]
      gcongr
      exact hbMainConstant_pos.le

theorem hbDensity_asymptotic (f : ℕ) (_hf : 0 < f) :
    ∃ b₁ b₀ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |(∑ g ∈ f.divisors, hbDensity g M) - (M : ℝ) *
        ((6 / Real.pi ^ 2) / 8 * (∑ g ∈ f.divisors, (1 : ℝ) / g) * (Real.log M) ^ 2 +
          b₁ * Real.log M + b₀)| ≤ C * (M : ℝ) ^ (3 / 4 : ℝ) := by
  let b₁ := ∑ g ∈ f.divisors, hbDensityLinear g
  let b₀ := ∑ g ∈ f.divisors, hbDensityConstant g
  let A := (6 / Real.pi ^ 2) / 8 * (∑ g ∈ f.divisors, (1 : ℝ) / g)
  let B := ∑ g ∈ f.divisors, (g : ℝ) * hbMainConstant
  let E (M : ℕ) := |(∑ g ∈ f.divisors, hbDensity g M) - (M : ℝ) *
    (A * (Real.log M) ^ 2 + b₁ * Real.log M + b₀)|
  let S := ∑ m ∈ Icc 2 (f ^ 2), E m
  have hB : 0 ≤ B := sum_nonneg (fun g _ => mul_nonneg (Nat.cast_nonneg g) hbMainConstant_pos.le)
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨b₁, b₀, B + S + 1, by linarith, ?_⟩
  intro M hM
  change E M ≤ (B + S + 1) * (M : ℝ) ^ (3 / 4 : ℝ)
  by_cases hMf : f ^ 2 ≤ M
  · let V (g : ℕ) := (M : ℝ) * ((6 / Real.pi ^ 2) / (8 * (g : ℝ)) * (Real.log M) ^ 2 +
      hbDensityLinear g * Real.log M + hbDensityConstant g)
    have hsum : (∑ g ∈ f.divisors, V g) = (M : ℝ) * (A * (Real.log M) ^ 2 + b₁ * Real.log M + b₀) := by
      simp only [V, A, b₁, b₀, mul_sum, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro g hg
      have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hg).ne'
      have hpi := Real.pi_ne_zero
      field_simp
    have hE : E M = |∑ g ∈ f.divisors, (hbDensity g M - V g)| := by
      dsimp [E]
      rw [← hsum, sum_sub_distrib]
    rw [hE]
    calc
      _ ≤ ∑ g ∈ f.divisors, |hbDensity g M - V g| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (s := f.divisors) (f := fun g => hbDensity g M - V g))
      _ ≤ ∑ g ∈ f.divisors, ((g : ℝ) * hbMainConstant) * (M : ℝ) ^ (3 / 4 : ℝ) := by
        apply sum_le_sum
        intro g hg
        have hgf : g ≤ f := Nat.divisor_le hg
        exact hbDensity_error (Nat.pos_of_mem_divisors hg) ((Nat.pow_le_pow_left hgf 2).trans hMf)
      _ = B * (M : ℝ) ^ (3 / 4 : ℝ) := by rw [← sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hMS : M ∈ Icc 2 (f ^ 2) := mem_Icc.mpr ⟨hM, by omega⟩
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hp : (1 : ℝ) ≤ (M : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    calc
      E M ≤ S := single_le_sum (fun _ _ => abs_nonneg _) hMS
      _ ≤ _ := by
        have hBS : S ≤ B + S + 1 := by linarith
        exact hBS.trans (le_mul_of_one_le_right (by linarith) hp)

end
end HBAdditiveDivisor
