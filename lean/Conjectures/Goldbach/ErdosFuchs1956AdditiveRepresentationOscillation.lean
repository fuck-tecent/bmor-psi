import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Conjectures.Goldbach.ErdosFuchs1956Aux

-- Part 1: Elementary real, Finset, and algebraic helpers

private lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, u i * v i ≤
      Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, u i * v i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hu i hi) (hv i hi))
  have h2 : 0 ≤ ∑ i ∈ s, u i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  rw [← Real.sqrt_mul h2, ← Real.sqrt_sq h1]
  exact Real.sqrt_le_sqrt hcs

private lemma sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have iht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma rpow_quarter_eq_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hpow : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
    calc (Real.sqrt (Real.sqrt x)) ^ 4
        = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hs1.le]
      _ = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]; norm_num
  have hle : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos hs2
  linarith

private lemma one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_le_pow hx n
    have h1x : 0 ≤ 1 + x := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc 1 + ((n + 1 : ℕ) : ℝ) * x
        = 1 + (n : ℝ) * x + x := by push_cast; ring
      _ ≤ (1 + (n : ℝ) * x) * (1 + x) := by nlinarith [mul_nonneg hn0 (sq_nonneg x)]
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 + x) ^ (n + 1) := by ring

private lemma r_pow_le_div {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (hk : 1 ≤ k) :
    (1 - 1 / (N : ℝ)) ^ k ≤ (N : ℝ) / (k : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set r : ℝ := 1 - 1 / (N : ℝ)
  have hrpos : 0 < r := by
    dsimp only [r]
    have h1 : 1 / (N : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hN
    linarith
  have hinv : 1 + 1 / (N : ℝ) ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hrpos]
    dsimp only [r]
    have hmul : (1 + 1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) = 1 - 1 / (N : ℝ) ^ 2 := by ring
    have hle1 : (1 + 1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) ≤ 1 := by
      rw [hmul]; linarith [sq_nonneg (1 / (N : ℝ))]
    rw [← one_div, le_div_iff₀' (by positivity : 0 < 1 + 1 / (N : ℝ))]
    linarith
  have hpow : 1 + (k : ℝ) / (N : ℝ) ≤ (r⁻¹) ^ k := by
    calc 1 + (k : ℝ) / (N : ℝ)
        = 1 + (k : ℝ) * (1 / (N : ℝ)) := by ring
      _ ≤ (1 + 1 / (N : ℝ)) ^ k := one_add_mul_le_pow (by positivity) k
      _ ≤ (r⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
  have hkN : (k : ℝ) / (N : ℝ) ≤ (r ^ k)⁻¹ := by
    rw [← inv_pow]; linarith
  rw [le_inv_comm₀ (by positivity) (pow_pos hrpos k)] at hkN
  simpa [one_div, inv_div] using hkN

private lemma sum_inv_Ioc_le_log (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ j ∈ Finset.Ioc A B, (1 : ℝ) / (j : ℝ) ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Ioc A k := by simp
    rw [hIoc, Finset.sum_insert hnot]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        field_simp [hk1pos.ne']; push_cast; ring
      have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne', hdiv] at hlog
      linarith
    linarith

private lemma sum_inv_sq_Ioc_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ j ∈ Finset.Ioc A B, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  by_cases hAB : A ≤ B
  · induction B, hAB using Nat.le_induction with
    | base =>
      simp only [Finset.Ioc_self, Finset.sum_empty]
      positivity
    | succ k hk ih =>
      have htele :
          ∑ j ∈ Finset.Ioc A (k + 1), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
            1 / (A : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        clear ih
        induction k, hk using Nat.le_induction with
        | base =>
          have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
            ext j; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [h1, Finset.sum_singleton]
          simp
        | succ m hm ihm =>
          have hI : Finset.Ioc A (m + 2) = insert (m + 2) (Finset.Ioc A (m + 1)) := by
            ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hn : m + 2 ∉ Finset.Ioc A (m + 1) := by simp
          rw [hI, Finset.sum_insert hn, ihm]
          have hs : m + 2 - 1 = m + 1 := by omega
          rw [hs]
          ring
      have hle_sum :
          ∑ j ∈ Finset.Ioc A (k + 1), (1 : ℝ) / ((j : ℝ) ^ 2) ≤
            ∑ j ∈ Finset.Ioc A (k + 1), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjA : A < j := (Finset.mem_Ioc.mp hj).1
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hj1pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
        have hdiff : 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) = 1 / (((j - 1 : ℕ) : ℝ) * (j : ℝ)) := by
          field_simp [hjpos.ne', hj1pos.ne']
          have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
          linarith
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hj1pos hjpos)
        have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j)
        nlinarith
      have hnonneg : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
  · have hempty : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

private lemma geom_sum_real_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), q ^ n ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hne : q ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have heq : (q ^ (M + 1) - 1) / (q - 1) = (1 - q ^ (M + 1)) / (1 - q) := by
    field_simp [show q - 1 ≠ 0 by linarith, h1q.ne']; ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ h1q.le
  linarith [pow_nonneg hq0 (M + 1)]

private lemma sum_nat_mul_pow_identity {R : Type*} [CommRing R] (z : R) :
    ∀ M : ℕ, (1 - z) * (∑ n ∈ Finset.range (M + 1), (n : R) * z ^ n) =
      (∑ n ∈ Finset.Icc 1 M, z ^ n) - (M : R) * z ^ (M + 1)
  | 0 => by simp
  | M + 1 => by
    have ih := sum_nat_mul_pow_identity z M
    rw [Finset.sum_range_succ, mul_add, ih]
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot]
    push_cast
    ring

private lemma sum_nat_mul_pow_real_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (n : ℝ) * q ^ n ≤ 1 / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have hid := sum_nat_mul_pow_identity q M
  have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  have hsum_le : ∑ n ∈ Finset.Icc 1 M, q ^ n ≤ ∑ n ∈ Finset.range (M + 1), q ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hq0 k)
  have hge := geom_sum_real_le hq0 hq1 M
  have hprod : (1 - q) * ∑ n ∈ Finset.range (M + 1), (n : ℝ) * q ^ n ≤ 1 / (1 - q) := by
    have hnn : 0 ≤ (M : ℝ) * q ^ (M + 1) := mul_nonneg (Nat.cast_nonneg M) (pow_nonneg hq0 _)
    linarith
  have hdiv : ∑ n ∈ Finset.range (M + 1), (n : ℝ) * q ^ n ≤ (1 / (1 - q)) / (1 - q) :=
    (le_div_iff₀' h1q).mpr hprod
  have heq : (1 / (1 - q)) / (1 - q) = 1 / (1 - q) ^ 2 := by
    field_simp [h1q.ne']
  linarith

private lemma sum_sqrt_mul_pow_real_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), Real.sqrt (n : ℝ) * q ^ n ≤
      (1 / (1 - q)) * Real.sqrt (1 / (1 - q)) := by
  have h1q : 0 < 1 - q := by linarith
  let u : ℕ → ℝ := fun n => Real.sqrt (n : ℝ) * (Real.sqrt q) ^ n
  let v : ℕ → ℝ := fun n => (Real.sqrt q) ^ n
  have hterm : ∀ n ∈ Finset.range (M + 1), Real.sqrt (n : ℝ) * q ^ n = u n * v n := by
    intro n _
    dsimp only [u, v]
    have hsq : (Real.sqrt q) ^ n * (Real.sqrt q) ^ n = q ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt hq0]
    calc Real.sqrt (n : ℝ) * q ^ n
        = Real.sqrt (n : ℝ) * ((Real.sqrt q) ^ n * (Real.sqrt q) ^ n) := by rw [hsq]
      _ = (Real.sqrt (n : ℝ) * (Real.sqrt q) ^ n) * (Real.sqrt q) ^ n := by ring
  rw [Finset.sum_congr rfl hterm]
  have hcs := cauchy_schwarz_finset (Finset.range (M + 1)) u v
    (fun n _ => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
    (fun n _ => pow_nonneg (Real.sqrt_nonneg _) _)
  have hu2 : ∑ n ∈ Finset.range (M + 1), u n ^ 2 = ∑ n ∈ Finset.range (M + 1), (n : ℝ) * q ^ n := by
    apply Finset.sum_congr rfl; intro n _
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hq0]
  have hv2 : ∑ n ∈ Finset.range (M + 1), v n ^ 2 = ∑ n ∈ Finset.range (M + 1), q ^ n := by
    apply Finset.sum_congr rfl; intro n _
    dsimp only [v]
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hq0]
  rw [hu2, hv2] at hcs
  have h1 := sum_nat_mul_pow_real_le hq0 hq1 M
  have h2 := geom_sum_real_le hq0 hq1 M
  have hsq1 : Real.sqrt (1 / (1 - q) ^ 2) = 1 / (1 - q) := by
    rw [← one_div_pow, Real.sqrt_sq (by positivity)]
  calc ∑ n ∈ Finset.range (M + 1), u n * v n
      ≤ Real.sqrt (∑ n ∈ Finset.range (M + 1), (n : ℝ) * q ^ n) *
        Real.sqrt (∑ n ∈ Finset.range (M + 1), q ^ n) := hcs
    _ ≤ Real.sqrt (1 / (1 - q) ^ 2) * Real.sqrt (1 / (1 - q)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (1 / (1 - q)) * Real.sqrt (1 / (1 - q)) := by rw [hsq1]

-- Part 2: Finite roots-of-unity Parseval & Fejer kernel bounds

private lemma root_unity_orthog (Q : ℕ) (hQ : 0 < Q) (m n : ℕ) (hm : m < Q) (hn : n < Q) :
    ∑ j ∈ Finset.range Q,
      Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j =
        if m = n then (Q : ℂ) else 0 := by
  set w : ℂ := Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ)))
  by_cases hmn : m = n
  · subst hmn; simp [w]
  · simp only [hmn, ↓reduceIte]
    have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hwQ : w ^ Q = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg :
          (Q : ℂ) * (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) =
            (((m : ℤ) - (n : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hQne]
      rw [harg]
      simpa [Int.cast_sub, Int.cast_natCast] using
        Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ))
    have hwne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero
      have hrat : (((m : ℤ) - (n : ℤ)) : ℂ) / (Q : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc (((m : ℤ) - (n : ℤ)) : ℂ) / (Q : ℂ) * (2 * Real.pi * Complex.I)
            = (((m : ℤ) - (n : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have hceq : (((m : ℤ) - (n : ℤ)) : ℂ) = (k : ℂ) * (Q : ℂ) := (div_eq_iff hQne).mp hrat
      have hzeq : (m : ℤ) - (n : ℤ) = k * (Q : ℤ) := by exact_mod_cast hceq
      have hbound1 : -(Q : ℤ) < (m : ℤ) - (n : ℤ) := by omega
      have hbound2 : (m : ℤ) - (n : ℤ) < (Q : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at hzeq
      exact hmn (by omega)
    rw [geom_sum_eq hwne, hwQ, sub_self, zero_div]

private lemma parseval_roots_of_unity (Q : ℕ) (hQ : 0 < Q) (g : ℕ → ℂ) :
    ∑ j ∈ Finset.range Q,
      ‖∑ n ∈ Finset.range Q,
        g n * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ (j * n)‖ ^ 2 =
      (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖g n‖ ^ 2 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  have hconj_pow : ∀ a : ℕ,
      starRingEnd ℂ (ζ ^ a) = Complex.exp (-(a : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) := by
    intro a
    rw [show ζ ^ a = Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) by
      rw [← Complex.exp_nat_mul], ← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmul_zeta : ∀ j m n : ℕ,
      ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n)) =
        Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j := by
    intro j m n
    rw [hconj_pow (j * n),
      show ζ ^ (j * m) = Complex.exp (((j * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) by
        rw [← Complex.exp_nat_mul],
      ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [hnorm_sq]
  have hstep1 :
      ∑ j ∈ Finset.range Q,
        (∑ m ∈ Finset.range Q, g m * ζ ^ (j * m)) *
          starRingEnd ℂ (∑ n ∈ Finset.range Q, g n * ζ ^ (j * n)) =
      ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
        (g m * starRingEnd ℂ (g n)) *
          ∑ j ∈ Finset.range Q,
            Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j := by
    calc ∑ j ∈ Finset.range Q,
          (∑ m ∈ Finset.range Q, g m * ζ ^ (j * m)) *
            starRingEnd ℂ (∑ n ∈ Finset.range Q, g n * ζ ^ (j * n))
        = ∑ j ∈ Finset.range Q,
            ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
              (g m * starRingEnd ℂ (g n)) * (ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n))) := by
          apply Finset.sum_congr rfl; intro j _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _
          rw [map_mul]; ring
      _ = ∑ m ∈ Finset.range Q, ∑ j ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
            (g m * starRingEnd ℂ (g n)) * (ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n))) := by
          rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
            (g m * starRingEnd ℂ (g n)) * (ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n))) := by
          apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
            (g m * starRingEnd ℂ (g n)) *
              ∑ j ∈ Finset.range Q,
                Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j := by
          apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; rw [hmul_zeta]
  rw [hstep1]
  have hstep2 :
      ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
        (g m * starRingEnd ℂ (g n)) *
          ∑ j ∈ Finset.range Q,
            Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j =
      ∑ m ∈ Finset.range Q, (g m * starRingEnd ℂ (g m)) * (Q : ℂ) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm' : m < Q := Finset.mem_range.mp hm
    calc ∑ n ∈ Finset.range Q,
          (g m * starRingEnd ℂ (g n)) *
            ∑ j ∈ Finset.range Q,
              Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j
        = ∑ n ∈ Finset.range Q,
            if m = n then (g m * starRingEnd ℂ (g n)) * (Q : ℂ) else 0 := by
          apply Finset.sum_congr rfl; intro n hn
          rw [root_unity_orthog Q hQ m n hm' (Finset.mem_range.mp hn)]
          split_ifs <;> ring
      _ = (g m * starRingEnd ℂ (g m)) * (Q : ℂ) := by simp [hm]
  rw [hstep2, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _; ring

private lemma norm_zeta_pow (Q : ℕ) (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ k‖ = 1 := by
  rw [← Complex.exp_nat_mul]
  have harg : (k : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) =
      (((k : ℝ) * (2 * Real.pi) / (Q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma zeta_pow_sub_eq_conj (Q : ℕ) (hQ : 0 < Q) (j : ℕ) (hj : j ≤ Q) :
    Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ (Q - j) =
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j) := by
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ ((j : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) =
      -((j : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  have hdiff : ((Q - j : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) =
      2 * Real.pi * Complex.I + -((j : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) := by
    rw [Nat.cast_sub hj]
    field_simp [hQne]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

private lemma norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
      push_cast; ring
    have h2 : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I) =
        (θ : ℂ) * Complex.I := by push_cast; ring
    rw [h0, h2, Complex.exp_zero]
  have hsin : Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
      (-2 * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [h1, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_one_sub_zeta_ge (Q : ℕ) (hQ : 0 < Q) (j : ℕ) (hj : 2 * j ≤ Q) :
    4 * (j : ℝ) / (Q : ℝ) ≤ ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j‖ := by
  have hpow : Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j =
      Complex.exp ((((2 * Real.pi * (j : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow, norm_one_sub_exp_mul_I]
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set x : ℝ := Real.pi * (j : ℝ) / (Q : ℝ)
  have hdiv : 2 * Real.pi * (j : ℝ) / (Q : ℝ) / 2 = x := by dsimp only [x]; ring
  rw [hdiv]
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hxle : x ≤ Real.pi / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    have h2j : 2 * (j : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hx0 hxle
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]
  have hcalc : 2 * (2 / Real.pi * x) = 4 * (j : ℝ) / (Q : ℝ) := by
    dsimp only [x]; field_simp [Real.pi_ne_zero, hQpos.ne']; ring
  linarith

private lemma norm_one_sub_mul_sq (r : ℝ) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖(1 : ℂ) - (r : ℂ) * w‖ ^ 2 = (1 - r) ^ 2 + r * ‖(1 : ℂ) - w‖ ^ 2 := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hsq := congrArg (fun t => t ^ 2) hw
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    linarith
  have h1 : ‖(1 : ℂ) - (r : ℂ) * w‖ ^ 2 = (1 - r * w.re) ^ 2 + (-(r * w.im)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have h2 : ‖(1 : ℂ) - w‖ ^ 2 = (1 - w.re) ^ 2 + (-w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]
    ring
  rw [h1, h2]
  linear_combination r * (r - 1) * hw2

private lemma norm_one_sub_r_ge_sub {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r ≤ 1) (w : ℂ) (hw : ‖w‖ = 1) :
    1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * w‖ := by
  have h := norm_one_sub_mul_sq r w hw
  have hsq : (1 - r) ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * w‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg ‖(1 : ℂ) - w‖]
  nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * w)]

private lemma norm_one_sub_r_ge_half {r : ℝ} (hr : 1 / 2 ≤ r) (w : ℂ) (hw : ‖w‖ = 1) :
    (1 / 2 : ℝ) * ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ) - (r : ℂ) * w‖ := by
  have h := norm_one_sub_mul_sq r w hw
  have hsq : ((1 / 2 : ℝ) * ‖(1 : ℂ) - w‖) ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * w‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg (1 - r), sq_nonneg ‖(1 : ℂ) - w‖]
  nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * w), norm_nonneg ((1 : ℂ) - w)]

private def fejerPoly (h : ℕ) (z : ℂ) : ℂ := ∑ t ∈ Finset.range h, z ^ t

private lemma fejerPoly_conj (h : ℕ) (w : ℂ) :
    fejerPoly h (starRingEnd ℂ w) = starRingEnd ℂ (fejerPoly h w) := by
  unfold fejerPoly
  rw [map_sum]
  apply Finset.sum_congr rfl; intro t _; rw [map_pow]

private lemma norm_fejerPoly_le (h : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖fejerPoly h w‖ ≤ (h : ℝ) := by
  unfold fejerPoly
  calc ‖∑ t ∈ Finset.range h, w ^ t‖
      ≤ ∑ t ∈ Finset.range h, ‖w ^ t‖ := norm_sum_le _ _
    _ = ∑ _t ∈ Finset.range h, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro t _; rw [norm_pow, hw, one_pow]
    _ = (h : ℝ) := by simp

private lemma norm_fejerPoly_le_div (h : ℕ) (w : ℂ) (hw : ‖w‖ = 1) (hwne : w ≠ 1) :
    ‖fejerPoly h w‖ ≤ 2 / ‖(1 : ℂ) - w‖ := by
  unfold fejerPoly
  rw [geom_sum_eq hwne, norm_div]
  have hnum : ‖w ^ h - 1‖ ≤ 2 := by
    calc ‖w ^ h - 1‖ ≤ ‖w ^ h‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num
  have hden : ‖w - 1‖ = ‖(1 : ℂ) - w‖ := norm_sub_rev w 1
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

private lemma sum_fejer_sq_roots (Q h : ℕ) (hQ : 0 < Q) (hhQ : h ≤ Q) :
    ∑ j ∈ Finset.range Q, ‖fejerPoly h (Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j)‖ ^ 2 =
      (Q : ℝ) * (h : ℝ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  let g : ℕ → ℂ := fun n => if n < h then 1 else 0
  have hpar := parseval_roots_of_unity Q hQ g
  have h1 : ∀ j : ℕ,
      fejerPoly h (ζ ^ j) = ∑ n ∈ Finset.range Q, g n * ζ ^ (j * n) := by
    intro j
    unfold fejerPoly
    have hsub : Finset.range h ⊆ Finset.range Q := Finset.range_mono hhQ
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro n hn
      have hnh : n < h := Finset.mem_range.mp hn
      simp only [g, hnh, ↓reduceIte, one_mul, pow_mul]
    · intro n _ hn
      have hnh : ¬ n < h := by simpa [Finset.mem_range] using hn
      simp [g, hnh]
  have h2 : ∑ n ∈ Finset.range Q, ‖g n‖ ^ 2 = (h : ℝ) := by
    have hsub : Finset.range h ⊆ Finset.range Q := Finset.range_mono hhQ
    rw [← Finset.sum_subset hsub]
    · have : ∑ n ∈ Finset.range h, ‖g n‖ ^ 2 = ∑ _n ∈ Finset.range h, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro n hn
        have hnh : n < h := Finset.mem_range.mp hn
        simp [g, hnh]
      rw [this]; simp
    · intro n _ hn
      have hnh : ¬ n < h := by simpa [Finset.mem_range] using hn
      simp [g, hnh]
  calc ∑ j ∈ Finset.range Q, ‖fejerPoly h (ζ ^ j)‖ ^ 2
      = ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range Q, g n * ζ ^ (j * n)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro j _; rw [h1 j]
    _ = (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖g n‖ ^ 2 := hpar
    _ = (Q : ℝ) * (h : ℝ) := by rw [h2]

-- Pure-Parseval bound on ∑ ‖1 - r ζ^j‖^2 * ‖fejerPoly h (ζ^j)‖^4 ≤ 9 * Q * h

private def triCoeff (h k : ℕ) : ℝ :=
  (((Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k)).card : ℝ)

private lemma triCoeff_le_h (h k : ℕ) : triCoeff h k ≤ (h : ℝ) := by
  unfold triCoeff
  have hle : ((Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k)).card ≤ h := by
    calc ((Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k)).card
        ≤ (Finset.range h).card := by
          apply Finset.card_le_card_of_injOn Prod.fst
          · intro ab hab; exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
          · intro ab1 hab1 ab2 hab2 hfst
            have h1 := (Finset.mem_filter.mp hab1).2
            have h2 := (Finset.mem_filter.mp hab2).2
            ext; exact hfst; omega
      _ = h := Finset.card_range h
  exact_mod_cast hle

private lemma triCoeff_nonneg (h k : ℕ) : 0 ≤ triCoeff h k := by
  unfold triCoeff; positivity

private lemma triCoeff_eq_zero_of_ge (h k : ℕ) (hk : 2 * h ≤ k) : triCoeff h k = 0 := by
  unfold triCoeff
  have hempty : (Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ab hab
    rcases Finset.mem_product.mp hab with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma triCoeff_step_abs (h k : ℕ) :
    |triCoeff h (k + 1) - triCoeff h k| ≤ 1 := by
  have hcard : ∀ m : ℕ,
      ((Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = m)).card =
        ((Finset.range h).filter (fun a => a ≤ m ∧ m - a < h)).card := by
    intro m
    refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_filter] at hab ⊢
      rcases Finset.mem_product.mp hab.1 with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2
      exact ⟨Finset.mem_range.mpr h1, by omega, by omega⟩
    · intro ab1 hab1 ab2 hab2 hfst
      have h1 := (Finset.mem_filter.mp hab1).2
      have h2 := (Finset.mem_filter.mp hab2).2
      ext; exact hfst; omega
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(a, m - a), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨Finset.mem_range.mp ha.1, ha.2.2⟩, by omega⟩
  have hval : ∀ m : ℕ,
      ((Finset.range h).filter (fun a => a ≤ m ∧ m - a < h)).card =
        if m + 1 ≤ h then m + 1 else if m < 2 * h then 2 * h - 1 - m else 0 := by
    intro m
    have heq : (Finset.range h).filter (fun a => a ≤ m ∧ m - a < h) =
        Finset.Icc (if m + 1 ≤ h then 0 else m + 1 - h) (min (h - 1) m) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      split_ifs <;> omega
    by_cases hh0 : h = 0
    · subst hh0; simp
    · rw [heq, Nat.card_Icc]
      split_ifs <;> omega
  unfold triCoeff
  rw [hcard (k + 1), hcard k, hval (k + 1), hval k]
  split_ifs with h1 h2 h3 h4 h5 h6
  · push_cast; rw [abs_le]; constructor <;> linarith
  · exfalso; omega
  · exfalso; omega
  · have hkh : k + 1 = h := by omega
    subst hkh
    have : 2 * (k + 1) - 1 - (k + 1) = k := by omega
    rw [this]; push_cast; rw [abs_le]; constructor <;> linarith
  · have hdiff : (2 * h - 1 - (k + 1) : ℕ) + 1 = 2 * h - 1 - k := by omega
    have hcast : ((2 * h - 1 - (k + 1) : ℕ) : ℝ) - ((2 * h - 1 - k : ℕ) : ℝ) = -1 := by
      have : ((2 * h - 1 - (k + 1) : ℕ) : ℝ) + 1 = ((2 * h - 1 - k : ℕ) : ℝ) := by
        exact_mod_cast hdiff
      linarith
    rw [hcast]; norm_num
  · exfalso; omega
  · exfalso; omega
  · have hkh : 2 * h - 1 - k = 0 ∨ 2 * h - 1 - k = 1 := by omega
    rcases hkh with heq | heq <;> (rw [heq]; norm_num)
  · simp

private lemma fejerPoly_sq_expand (h : ℕ) (w : ℂ) :
    (fejerPoly h w) ^ 2 = ∑ k ∈ Finset.range (2 * h), (triCoeff h k : ℂ) * w ^ k := by
  unfold fejerPoly
  rw [sq, Finset.sum_mul]
  have h1 :
      ∑ a ∈ Finset.range h, w ^ a * ∑ b ∈ Finset.range h, w ^ b =
        ∑ ab ∈ Finset.range h ×ˢ Finset.range h, w ^ (ab.1 + ab.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [pow_add]
  rw [h1]
  have h2 :
      ∑ ab ∈ Finset.range h ×ˢ Finset.range h, w ^ (ab.1 + ab.2) =
        ∑ k ∈ Finset.range (2 * h),
          ∑ ab ∈ (Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k),
            w ^ (ab.1 + ab.2) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℕ => ab.1 + ab.2)
    intro ab hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Finset.mem_range] at ha hb ⊢; omega
  rw [h2]
  apply Finset.sum_congr rfl; intro k _
  have h3 :
      ∑ ab ∈ (Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k),
        w ^ (ab.1 + ab.2) =
      ∑ _ab ∈ (Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = k), w ^ k := by
    apply Finset.sum_congr rfl; intro ab hab
    rw [(Finset.mem_filter.mp hab).2]
  rw [h3, Finset.sum_const, nsmul_eq_mul]
  unfold triCoeff; push_cast; rfl

private lemma sum_one_sub_mul_fejer_fourth (Q h : ℕ) (hQ : 0 < Q) (hh1 : 1 ≤ h) (hhQ : 2 * h + 1 ≤ Q)
    (r : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hrh : (1 - r) * (h : ℝ) ≤ 1) :
    ∑ j ∈ Finset.range Q,
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j‖ ^ 2 *
        ‖fejerPoly h (Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j)‖ ^ 4 ≤
      9 * (Q : ℝ) * (h : ℝ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  let coeff : ℕ → ℝ := fun k =>
    if k = 0 then triCoeff h 0
    else if k ≤ 2 * h then triCoeff h k - r * triCoeff h (k - 1)
    else 0
  let g : ℕ → ℂ := fun k => (coeff k : ℂ)
  have hpoly : ∀ w : ℂ,
      ((1 : ℂ) - (r : ℂ) * w) * (fejerPoly h w) ^ 2 =
        ∑ k ∈ Finset.range Q, g k * w ^ k := by
    intro w
    rw [fejerPoly_sq_expand h w, sub_mul, one_mul]
    have hmul :
        (r : ℂ) * w * ∑ k ∈ Finset.range (2 * h), (triCoeff h k : ℂ) * w ^ k =
          ∑ k ∈ Finset.Icc 1 (2 * h), (r : ℂ) * (triCoeff h (k - 1) : ℂ) * w ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [hmul]
    have hsub1 : Finset.range (2 * h) ⊆ Finset.range Q := Finset.range_mono (by omega)
    have hsub2 : Finset.Icc 1 (2 * h) ⊆ Finset.range Q := by
      intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    have hS1 :
        ∑ k ∈ Finset.range (2 * h), (triCoeff h k : ℂ) * w ^ k =
          ∑ k ∈ Finset.range Q, (if k < 2 * h then (triCoeff h k : ℂ) else 0) * w ^ k := by
      rw [← Finset.sum_subset hsub1]
      · apply Finset.sum_congr rfl; intro k hk
        have hlt : k < 2 * h := Finset.mem_range.mp hk
        simp [hlt]
      · intro k _ hk
        have hlt : ¬ k < 2 * h := by simpa [Finset.mem_range] using hk
        simp [hlt]
    have hS2 :
        ∑ k ∈ Finset.Icc 1 (2 * h), (r : ℂ) * (triCoeff h (k - 1) : ℂ) * w ^ k =
          ∑ k ∈ Finset.range Q,
            (if 1 ≤ k ∧ k ≤ 2 * h then (r : ℂ) * (triCoeff h (k - 1) : ℂ) else 0) * w ^ k := by
      rw [← Finset.sum_subset hsub2]
      · apply Finset.sum_congr rfl; intro k hk
        have hmem := Finset.mem_Icc.mp hk
        simp [hmem.1, hmem.2]
      · intro k _ hk
        have hmem : ¬ (1 ≤ k ∧ k ≤ 2 * h) := by simpa [Finset.mem_Icc] using hk
        simp [hmem]
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk0 : k = 0
    · subst hk0
      have h0lt : 0 < 2 * h := by omega
      simp [g, coeff, h0lt]
    · by_cases hk2h : k ≤ 2 * h
      · have hk1 : 1 ≤ k := by omega
        by_cases hklt : k < 2 * h
        · simp only [g, coeff, hk0, hk2h, hk1, hklt, ↓reduceIte, and_self, Complex.ofReal_sub,
            Complex.ofReal_mul]
          ring
        · have hkeq : k = 2 * h := by omega
          subst hkeq
          have htz : triCoeff h (2 * h) = 0 := triCoeff_eq_zero_of_ge h (2 * h) le_rfl
          simp only [g, coeff, hk0, hk2h, hk1, hklt, ↓reduceIte, and_self, htz,
            zero_sub, Complex.ofReal_neg, Complex.ofReal_mul]
          ring
      · have hnot2 : ¬ k < 2 * h := by omega
        simp [g, coeff, hk0, hk2h, hnot2]
  have hpar := parseval_roots_of_unity Q hQ g
  have hlhs :
      ∑ j ∈ Finset.range Q, ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 4 =
        ∑ j ∈ Finset.range Q, ‖∑ k ∈ Finset.range Q, g k * ζ ^ (j * k)‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro j _
    have hrew : ∑ k ∈ Finset.range Q, g k * ζ ^ (j * k) =
        ((1 : ℂ) - (r : ℂ) * ζ ^ j) * (fejerPoly h (ζ ^ j)) ^ 2 := by
      rw [hpoly (ζ ^ j)]
      apply Finset.sum_congr rfl; intro k _; rw [pow_mul]
    rw [hrew, norm_mul, norm_pow, mul_pow, ← pow_mul]
  rw [hlhs, hpar]
  have hcoeff_bound : ∑ k ∈ Finset.range Q, ‖g k‖ ^ 2 ≤ 9 * (h : ℝ) := by
    have hsub : Finset.range (2 * h + 1) ⊆ Finset.range Q := Finset.range_mono hhQ
    rw [← Finset.sum_subset hsub]
    · have hpt : ∀ k ∈ Finset.range (2 * h + 1), ‖g k‖ ^ 2 ≤ if k = 0 then 1 else 4 := by
        intro k hk
        have hkle : k ≤ 2 * h := by rw [Finset.mem_range] at hk; omega
        simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [coeff, ↓reduceIte]
          have ht0 : triCoeff h 0 = 1 := by
            unfold triCoeff
            have hset : (Finset.range h ×ˢ Finset.range h).filter (fun ab => ab.1 + ab.2 = 0) = {(0, 0)} := by
              ext ab
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton, Prod.ext_iff]
              omega
            rw [hset, Finset.card_singleton, Nat.cast_one]
          rw [ht0]; norm_num
        · simp only [coeff, hk0, hkle, ↓reduceIte]
          have hstep : |triCoeff h k - triCoeff h (k - 1)| ≤ 1 := by
            have hk' : k = (k - 1) + 1 := by omega
            rw [hk', Nat.add_sub_cancel]
            exact triCoeff_step_abs h (k - 1)
          have hle_h : triCoeff h (k - 1) ≤ (h : ℝ) := triCoeff_le_h h (k - 1)
          have hnn_h : 0 ≤ triCoeff h (k - 1) := triCoeff_nonneg h (k - 1)
          have habs : |triCoeff h k - r * triCoeff h (k - 1)| ≤ 2 := by
            have hdecomp : triCoeff h k - r * triCoeff h (k - 1) =
                (triCoeff h k - triCoeff h (k - 1)) + (1 - r) * triCoeff h (k - 1) := by ring
            rw [hdecomp]
            calc |(triCoeff h k - triCoeff h (k - 1)) + (1 - r) * triCoeff h (k - 1)|
                ≤ |triCoeff h k - triCoeff h (k - 1)| + |(1 - r) * triCoeff h (k - 1)| :=
                  abs_add_le _ _
              _ ≤ 1 + (1 - r) * (h : ℝ) := by
                  rw [abs_of_nonneg (mul_nonneg (by linarith) hnn_h)]
                  nlinarith
              _ ≤ 2 := by linarith
          have habs' := abs_le.mp habs
          nlinarith
      calc ∑ k ∈ Finset.range (2 * h + 1), ‖g k‖ ^ 2
          ≤ ∑ k ∈ Finset.range (2 * h + 1), (if k = 0 then (1 : ℝ) else 4) :=
            Finset.sum_le_sum hpt
        _ ≤ 8 * (h : ℝ) + 1 := by
            have h0in : 0 ∈ Finset.range (2 * h + 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ h0in]
            simp only [↓reduceIte]
            have her : ∑ k ∈ (Finset.range (2 * h + 1)).erase 0, (if k = 0 then (1 : ℝ) else 4) =
                ((Finset.range (2 * h + 1)).erase 0).card * 4 := by
              calc ∑ k ∈ (Finset.range (2 * h + 1)).erase 0, (if k = 0 then (1 : ℝ) else 4)
                  = ∑ _k ∈ (Finset.range (2 * h + 1)).erase 0, (4 : ℝ) := by
                    apply Finset.sum_congr rfl; intro k hk
                    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
                    simp [hk0]
                _ = _ := by simp
            rw [her, Finset.card_erase_of_mem h0in, Finset.card_range]
            have : (2 * h + 1 - 1 : ℕ) = 2 * h := by omega
            rw [this]; push_cast; linarith
        _ ≤ 9 * (h : ℝ) := by
            have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
            linarith
    · intro k _ hk
      have hgt : ¬ k ≤ 2 * h := by rw [Finset.mem_range] at hk; omega
      have hk0 : k ≠ 0 := by omega
      simp [g, coeff, hk0, hgt]
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  nlinarith

-- Pole bound: ∑ ‖fejerPoly h (ζ^j)‖^2 / ‖1 - r ζ^j‖ ≤ Q * h^2 * (4 + Real.log N)

private lemma sum_fejer_sq_div_one_sub (Q2 N h : ℕ) (hN : 4 ≤ N) (hh2 : 2 ≤ h) (hhN : h ≤ N)
    (hQ2 : 2 * N ≤ Q2) :
    let Q := 2 * Q2
    let r : ℝ := 1 - 1 / (N : ℝ)
    ∑ j ∈ Finset.range Q,
      ‖fejerPoly h (Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j)‖ ^ 2 /
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j‖ ≤
      (Q : ℝ) * (h : ℝ) ^ 2 * (4 + Real.log (N : ℝ)) := by
  intro Q r
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  have hQpos : 0 < Q := by omega
  have hQreal : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hhreal : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hr_half : 1 / 2 ≤ r := by
    dsimp only [r]
    have : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
    linarith
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [one_div_pos.mpr hNreal]
  let term : ℕ → ℝ := fun j => ‖fejerPoly h (ζ ^ j)‖ ^ 2 / ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖
  have hterm_nn : ∀ j, 0 ≤ term j := fun j => div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hsymm : ∀ j, j ≤ Q → term (Q - j) = term j := by
    intro j hj
    dsimp only [term]
    rw [zeta_pow_sub_eq_conj Q hQpos j hj, fejerPoly_conj]
    have h1 : ‖starRingEnd ℂ (fejerPoly h (ζ ^ j))‖ = ‖fejerPoly h (ζ ^ j)‖ :=
      Complex.norm_conj _
    have h2 : (1 : ℂ) - (r : ℂ) * starRingEnd ℂ (ζ ^ j) =
        starRingEnd ℂ ((1 : ℂ) - (r : ℂ) * ζ ^ j) := by
      simp [Complex.conj_ofReal]
    rw [h1, h2, Complex.norm_conj]
  have hsplit_symm :
      ∑ j ∈ Finset.range Q, term j ≤ term 0 + 2 * ∑ j ∈ Finset.Icc 1 Q2, term j := by
    have hunion : Finset.range Q = {0} ∪ (Finset.Icc 1 Q2 ∪ Finset.Ioo Q2 Q) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_Ioo]
      omega
    have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 Q2 ∪ Finset.Ioo Q2 Q) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_singleton] at hj1; subst hj1
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hj2; omega
    have hd2 : Disjoint (Finset.Icc 1 Q2) (Finset.Ioo Q2 Q) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1; simp only [Finset.mem_Ioo] at hj2; omega
    rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    have hupper : ∑ j ∈ Finset.Ioo Q2 Q, term j ≤ ∑ j ∈ Finset.Icc 1 Q2, term j := by
      have hbij : ∑ j ∈ Finset.Ioo Q2 Q, term j = ∑ j ∈ Finset.Ico 1 Q2, term j := by
        refine Finset.sum_bij (fun j _ => Q - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ioo] at hj; rw [Finset.mem_Ico]; omega
        · intro a ha b hb hab; rw [Finset.mem_Ioo] at ha hb; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨Q - k, Finset.mem_Ioo.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Ioo] at hj
          have := hsymm (Q - j) (by omega)
          have heq : Q - (Q - j) = j := by omega
          rw [heq] at this; exact this
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
        rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega) (fun j _ _ => hterm_nn j)
    linarith
  have hterm0 : term 0 ≤ (Q : ℝ) * (h : ℝ) ^ 2 := by
    dsimp only [term]
    have hL0 : ‖fejerPoly h (ζ ^ 0)‖ ≤ (h : ℝ) := norm_fejerPoly_le h (ζ ^ 0) (norm_zeta_pow Q 0)
    have hden0 : 1 / (N : ℝ) ≤ ‖(1 : ℂ) - (r : ℂ) * ζ ^ 0‖ := by
      have := norm_one_sub_r_ge_sub (by linarith) hr_lt1.le (ζ ^ 0) (norm_zeta_pow Q 0)
      dsimp only [r] at this; linarith
    have h1 : ‖fejerPoly h (ζ ^ 0)‖ ^ 2 / ‖(1 : ℂ) - (r : ℂ) * ζ ^ 0‖ ≤ (h : ℝ) ^ 2 / (1 / (N : ℝ)) :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hL0 2) (by positivity) hden0
    have h2 : (h : ℝ) ^ 2 / (1 / (N : ℝ)) = (N : ℝ) * (h : ℝ) ^ 2 := by
      field_simp [hNreal.ne']
    have hNQ : (N : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : N ≤ Q)
    nlinarith [sq_nonneg (h : ℝ)]
  -- Split Icc 1 Q2 at A = Q / N and B = Q / h
  let A : ℕ := Q / N
  let B : ℕ := Q / h
  have hA1 : 1 ≤ A := by
    have : 4 ≤ Q / N := (Nat.le_div_iff_mul_le (by omega : 0 < N)).mpr (by omega)
    omega
  have hAB : A ≤ B := Nat.div_le_div_left hhN (by omega)
  have hBQ2 : B ≤ Q2 := by
    dsimp only [B, Q]
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < h)).mpr (by nlinarith)
  have hIcc_split : Finset.Icc 1 Q2 = (Finset.Icc 1 A ∪ Finset.Ioc A B) ∪ Finset.Ioc B Q2 := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdAB : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Icc] at h1; simp only [Finset.mem_Ioc] at h2; omega
  have hdBC : Disjoint (Finset.Icc 1 A ∪ Finset.Ioc A B) (Finset.Ioc B Q2) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1
    simp only [Finset.mem_Ioc] at h2; omega
  have hpiece1 : ∑ j ∈ Finset.Icc 1 A, term j ≤ (Q : ℝ) * (h : ℝ) ^ 2 := by
    have hpt : ∀ j ∈ Finset.Icc 1 A, term j ≤ (N : ℝ) * (h : ℝ) ^ 2 := by
      intro j _
      dsimp only [term]
      have hL := norm_fejerPoly_le h (ζ ^ j) (norm_zeta_pow Q j)
      have hden : 1 / (N : ℝ) ≤ ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ := by
        have := norm_one_sub_r_ge_sub (by linarith) hr_lt1.le (ζ ^ j) (norm_zeta_pow Q j)
        dsimp only [r] at this; linarith
      have h1 : ‖fejerPoly h (ζ ^ j)‖ ^ 2 / ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ ≤ (h : ℝ) ^ 2 / (1 / (N : ℝ)) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hL 2) (by positivity) hden
      have h2 : (h : ℝ) ^ 2 / (1 / (N : ℝ)) = (N : ℝ) * (h : ℝ) ^ 2 := by field_simp [hNreal.ne']
      linarith
    calc ∑ j ∈ Finset.Icc 1 A, term j
        ≤ ∑ _j ∈ Finset.Icc 1 A, (N : ℝ) * (h : ℝ) ^ 2 := Finset.sum_le_sum hpt
      _ = (A : ℝ) * ((N : ℝ) * (h : ℝ) ^ 2) := by simp [Nat.card_Icc]
      _ ≤ (Q : ℝ) * (h : ℝ) ^ 2 := by
          have hAN : (A : ℝ) * (N : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self Q N
          nlinarith [sq_nonneg (h : ℝ)]
  have hpiece2 : ∑ j ∈ Finset.Ioc A B, term j ≤ (1 / 2 : ℝ) * (Q : ℝ) * (h : ℝ) ^ 2 * Real.log (N : ℝ) := by
    have hpt : ∀ j ∈ Finset.Ioc A B, term j ≤ (1 / 2 : ℝ) * (Q : ℝ) * (h : ℝ) ^ 2 * (1 / (j : ℝ)) := by
      intro j hj
      have hjmem := Finset.mem_Ioc.mp hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      dsimp only [term]
      have hL := norm_fejerPoly_le h (ζ ^ j) (norm_zeta_pow Q j)
      have hden1 : 4 * (j : ℝ) / (Q : ℝ) ≤ ‖(1 : ℂ) - ζ ^ j‖ :=
        norm_one_sub_zeta_ge Q hQpos j (by omega)
      have hden2 := norm_one_sub_r_ge_half hr_half (ζ ^ j) (norm_zeta_pow Q j)
      have hden : 2 * (j : ℝ) / (Q : ℝ) ≤ ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ := by
        have hhalf : (1 / 2 : ℝ) * (4 * (j : ℝ) / (Q : ℝ)) = 2 * (j : ℝ) / (Q : ℝ) := by ring
        linarith
      have h1 := div_le_div₀ (sq_nonneg (h : ℝ)) (pow_le_pow_left₀ (norm_nonneg _) hL 2)
        (by positivity : 0 < 2 * (j : ℝ) / (Q : ℝ)) hden
      have h2 : (h : ℝ) ^ 2 / (2 * (j : ℝ) / (Q : ℝ)) = (1 / 2 : ℝ) * (Q : ℝ) * (h : ℝ) ^ 2 * (1 / (j : ℝ)) := by
        field_simp [hQreal.ne', hjpos.ne']
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    have hlog := sum_inv_Ioc_le_log A B hA1 hAB
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hBA : (B : ℝ) / (A : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hApos]
      have hB_le : (B : ℝ) * (h : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.div_mul_le_self Q h
      have hA_ge : (Q : ℝ) < ((A + 1 : ℕ) : ℝ) * (N : ℝ) := by
        have hlt1 := Nat.lt_div_mul_add (a := Q) (b := N) (by omega)
        have h' : Q < (A + 1) * N := by
          dsimp only [A]
          have : Q / N * N + N = (Q / N + 1) * N := by ring
          omega
        exact_mod_cast h'
      have hA_ge2 : (Q : ℝ) ≤ 2 * (A : ℝ) * (N : ℝ) := by
        have hA2 : 2 ≤ A := by
          have : 4 ≤ Q / N := (Nat.le_div_iff_mul_le (by omega : 0 < N)).mpr (by omega)
          omega
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        have hA1le : ((A + 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by push_cast; linarith
        nlinarith
      have hh2r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
      nlinarith
    have hlog_le : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ Real.log (N : ℝ) := by
      rw [← Real.log_div hBpos.ne' hApos.ne']
      exact Real.log_le_log (div_pos hBpos hApos) hBA
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (Q : ℝ) * (h : ℝ) ^ 2 := by positivity
    nlinarith
  have hpiece3 : ∑ j ∈ Finset.Ioc B Q2, term j ≤ (1 / 4 : ℝ) * (Q : ℝ) * (h : ℝ) ^ 2 := by
    have hpt : ∀ j ∈ Finset.Ioc B Q2, term j ≤ ((h : ℝ) * (Q : ℝ) ^ 2 / 8) * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      have hjmem := Finset.mem_Ioc.mp hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hjB : (Q : ℝ) < (j : ℝ) * (h : ℝ) := by
        have hlt : Q < (B + 1) * h := by
          have hlt1 := Nat.lt_div_mul_add (a := Q) (b := h) (by omega)
          dsimp only [B]
          have : Q / h * h + h = (Q / h + 1) * h := by ring
          omega
        have hle : B + 1 ≤ j := by omega
        have : Q < j * h := lt_of_lt_of_le hlt (Nat.mul_le_mul_right h hle)
        exact_mod_cast this
      dsimp only [term]
      have hden1 : 4 * (j : ℝ) / (Q : ℝ) ≤ ‖(1 : ℂ) - ζ ^ j‖ :=
        norm_one_sub_zeta_ge Q hQpos j (by omega)
      have hden1_pos : 0 < 4 * (j : ℝ) / (Q : ℝ) := by positivity
      have hne1 : ζ ^ j ≠ 1 := by
        intro heq
        rw [heq, sub_self, norm_zero] at hden1
        linarith
      have hL1 := norm_fejerPoly_le_div h (ζ ^ j) (norm_zeta_pow Q j) hne1
      have hL2 : ‖fejerPoly h (ζ ^ j)‖ ≤ (Q : ℝ) / (2 * (j : ℝ)) := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hden1_pos hden1
        have h2 : 2 / (4 * (j : ℝ) / (Q : ℝ)) = (Q : ℝ) / (2 * (j : ℝ)) := by
          field_simp [hQreal.ne', hjpos.ne']; ring
        linarith
      have hden2 := norm_one_sub_r_ge_half hr_half (ζ ^ j) (norm_zeta_pow Q j)
      have hden : 2 * (j : ℝ) / (Q : ℝ) ≤ ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ := by
        have hhalf : (1 / 2 : ℝ) * (4 * (j : ℝ) / (Q : ℝ)) = 2 * (j : ℝ) / (Q : ℝ) := by ring
        linarith
      have hbound1 :
          ‖fejerPoly h (ζ ^ j)‖ ^ 2 / ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ ≤
            ((Q : ℝ) / (2 * (j : ℝ))) ^ 2 / (2 * (j : ℝ) / (Q : ℝ)) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hL2 2)
          (by positivity) hden
      have hsimp : ((Q : ℝ) / (2 * (j : ℝ))) ^ 2 / (2 * (j : ℝ) / (Q : ℝ)) =
          ((Q : ℝ) / (8 * (j : ℝ))) * ((Q : ℝ) ^ 2 / (j : ℝ) ^ 2) := by
        field_simp [hQreal.ne', hjpos.ne']; ring
      have hQh : (Q : ℝ) / (8 * (j : ℝ)) ≤ (h : ℝ) / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2 : ((Q : ℝ) / (8 * (j : ℝ))) * ((Q : ℝ) ^ 2 / (j : ℝ) ^ 2) ≤
          ((h : ℝ) * (Q : ℝ) ^ 2 / 8) * (1 / (j : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hQh (by positivity : 0 ≤ (Q : ℝ) ^ 2 / (j : ℝ) ^ 2)
        have heq : (h : ℝ) / 8 * ((Q : ℝ) ^ 2 / (j : ℝ) ^ 2) =
            ((h : ℝ) * (Q : ℝ) ^ 2 / 8) * (1 / (j : ℝ) ^ 2) := by ring
        linarith
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    have hinvsq := sum_inv_sq_Ioc_le B Q2 (by omega)
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hBge : (Q : ℝ) ≤ 2 * (B : ℝ) * (h : ℝ) := by
      have hB2 : 2 ≤ B := by
        have : 4 ≤ Q / h := (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr (by omega)
        omega
      have hlt : Q < (B + 1) * h := by
        have hlt1 := Nat.lt_div_mul_add (a := Q) (b := h) (by omega)
        dsimp only [B]
        have : Q / h * h + h = (Q / h + 1) * h := by ring
        omega
      have hltR : (Q : ℝ) < ((B + 1 : ℕ) : ℝ) * (h : ℝ) := by exact_mod_cast hlt
      have hB2r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      have hB1le : ((B + 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by push_cast; linarith
      nlinarith
    have hinvB : 1 / (B : ℝ) ≤ 2 * (h : ℝ) / (Q : ℝ) := by
      rw [div_le_div_iff₀ hBpos hQreal]; nlinarith
    have hfac_nn : 0 ≤ (h : ℝ) * (Q : ℝ) ^ 2 / 8 := by positivity
    calc ∑ j ∈ Finset.Ioc B Q2, term j
        ≤ ((h : ℝ) * (Q : ℝ) ^ 2 / 8) * (1 / (B : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hinvsq hfac_nn; linarith
      _ ≤ ((h : ℝ) * (Q : ℝ) ^ 2 / 8) * (2 * (h : ℝ) / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hinvB hfac_nn
      _ = (1 / 4 : ℝ) * (Q : ℝ) * (h : ℝ) ^ 2 := by
          field_simp [hQreal.ne']; ring
  rw [hIcc_split, Finset.sum_union hdBC, Finset.sum_union hdAB] at hsplit_symm
  have hQh2_nn : 0 ≤ (Q : ℝ) * (h : ℝ) ^ 2 := by positivity
  linarith

-- Part 3: Additive representation counts & polynomial identities

private lemma fejer_parseval_lower_bound (S : Finset ℕ) (M h Q : ℕ)
    (hS : ∀ a ∈ S, a ≤ M) (hQ : 0 < Q) (hMQ : M + h < Q) (r : ℝ) (hr0 : 0 ≤ r) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
    let F : ℂ → ℂ := fun z => ∑ a ∈ S, z ^ a
    (Q : ℝ) * (h : ℝ) * (∑ a ∈ S, r ^ (2 * a)) ≤
      ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 2 := by
  intro ζ F
  let c : ℕ → ℝ := fun m => ∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), r ^ a
  let g : ℕ → ℂ := fun m => (c m : ℂ)
  have hprod_eq : ∀ j : ℕ,
      F ((r : ℂ) * ζ ^ j) * fejerPoly h (ζ ^ j) = ∑ m ∈ Finset.range Q, g m * ζ ^ (j * m) := by
    intro j
    dsimp only [F]
    unfold fejerPoly
    rw [Finset.sum_mul]
    have h1 :
        ∑ a ∈ S, ((r : ℂ) * ζ ^ j) ^ a * ∑ t ∈ Finset.range h, (ζ ^ j) ^ t =
          ∑ atp ∈ S ×ˢ Finset.range h, ((r ^ atp.1 : ℝ) : ℂ) * ζ ^ (j * (atp.1 + atp.2)) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [mul_pow, ← pow_mul, ← pow_mul, Complex.ofReal_pow, mul_assoc, ← pow_add, ← mul_add]
    rw [h1]
    have h2 :
        ∑ atp ∈ S ×ˢ Finset.range h, ((r ^ atp.1 : ℝ) : ℂ) * ζ ^ (j * (atp.1 + atp.2)) =
          ∑ m ∈ Finset.range Q,
            ∑ atp ∈ (S ×ˢ Finset.range h).filter (fun atp => atp.1 + atp.2 = m),
              ((r ^ atp.1 : ℝ) : ℂ) * ζ ^ (j * (atp.1 + atp.2)) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to (g := fun atp : ℕ × ℕ => atp.1 + atp.2)
      intro atp hatp
      rcases Finset.mem_product.mp hatp with ⟨ha, ht⟩
      have haM := hS atp.1 ha
      have hth := Finset.mem_range.mp ht
      exact Finset.mem_range.mpr (by omega)
    rw [h2]
    apply Finset.sum_congr rfl; intro m _
    have hfib :
        ∑ atp ∈ (S ×ˢ Finset.range h).filter (fun atp => atp.1 + atp.2 = m),
          ((r ^ atp.1 : ℝ) : ℂ) * ζ ^ (j * (atp.1 + atp.2)) =
        (∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), ((r ^ a : ℝ) : ℂ)) * ζ ^ (j * m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun atp _ => atp.1) ?_ ?_ ?_ ?_
      · intro atp hatp
        rw [Finset.mem_filter] at hatp ⊢
        rcases Finset.mem_product.mp hatp.1 with ⟨ha, ht⟩
        rw [Finset.mem_range] at ht
        exact ⟨ha, by omega, by omega⟩
      · intro x hx y hy hfst
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy2 := (Finset.mem_filter.mp hy).2
        ext; exact hfst; omega
      · intro a ha
        rw [Finset.mem_filter] at ha
        refine ⟨(a, m - a), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨ha.1, by omega⟩, by omega⟩
      · intro atp hatp
        rw [(Finset.mem_filter.mp hatp).2]
    rw [hfib]
    dsimp only [g, c]
    rw [Complex.ofReal_sum]
  have hpar := parseval_roots_of_unity Q hQ g
  have hlhs :
      ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 2 =
        (Q : ℝ) * ∑ m ∈ Finset.range Q, (c m) ^ 2 := by
    have hrew :
        ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 2 =
          ∑ j ∈ Finset.range Q, ‖∑ m ∈ Finset.range Q, g m * ζ ^ (j * m)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro j _
      rw [← hprod_eq j, norm_mul, mul_pow]
    rw [hrew, hpar]
    congr 1
    apply Finset.sum_congr rfl; intro m _
    simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs]
  have hdiag :
      (h : ℝ) * ∑ a ∈ S, r ^ (2 * a) ≤ ∑ m ∈ Finset.range Q, (c m) ^ 2 := by
    have hstep1 :
        ∑ m ∈ Finset.range Q, ∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), r ^ (2 * a) ≤
          ∑ m ∈ Finset.range Q, (c m) ^ 2 := by
      apply Finset.sum_le_sum; intro m _
      have hsq := sum_sq_le_sq_sum (S.filter (fun a => a ≤ m ∧ m < a + h)) (fun a => r ^ a)
        (fun a _ => pow_nonneg hr0 a)
      have hpow :
          ∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), (r ^ a) ^ 2 =
            ∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), r ^ (2 * a) := by
        apply Finset.sum_congr rfl; intro a _
        rw [← pow_mul, mul_comm a 2]
      rw [← hpow]
      exact hsq
    have hstep2 :
        ∑ m ∈ Finset.range Q, ∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), r ^ (2 * a) =
          (h : ℝ) * ∑ a ∈ S, r ^ (2 * a) := by
      calc ∑ m ∈ Finset.range Q, ∑ a ∈ S.filter (fun a => a ≤ m ∧ m < a + h), r ^ (2 * a)
          = ∑ m ∈ Finset.range Q, ∑ a ∈ S, if a ≤ m ∧ m < a + h then r ^ (2 * a) else 0 := by
            apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_filter]
        _ = ∑ a ∈ S, ∑ m ∈ Finset.range Q, if a ≤ m ∧ m < a + h then r ^ (2 * a) else 0 := by
            rw [Finset.sum_comm]
        _ = ∑ a ∈ S, (h : ℝ) * r ^ (2 * a) := by
            apply Finset.sum_congr rfl; intro a ha
            have haM := hS a ha
            rw [← Finset.sum_filter]
            have hf : (Finset.range Q).filter (fun m => a ≤ m ∧ m < a + h) = Finset.Ico a (a + h) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hf, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        _ = (h : ℝ) * ∑ a ∈ S, r ^ (2 * a) := by rw [Finset.mul_sum]
    linarith
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  nlinarith

private lemma abel_sum_R_exact (R : ℕ → ℝ) (z : ℂ) :
    ∀ M : ℕ,
      ((R 0 : ℂ) + ∑ n ∈ Finset.Icc 1 M, ((R n - R (n - 1) : ℝ) : ℂ) * z ^ n) =
        (1 - z) * (∑ n ∈ Finset.range (M + 1), (R n : ℂ) * z ^ n) + (R M : ℂ) * z ^ (M + 1)
  | 0 => by simp; ring
  | M + 1 => by
    have ih := abel_sum_R_exact R z M
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Complex.ofReal_sub] at ih ⊢
    linear_combination ih

private lemma F_sq_decomposition (A : Set ℕ) [DecidablePred (· ∈ A)] (c : ℝ) (M : ℕ)
    (z : ℂ) (hz : z ≠ 1) :
    let RA : ℕ → ℕ := fun n =>
      ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n)).card
    let E : ℕ → ℝ := fun n => (RA n : ℝ) - c * (n : ℝ)
    let S : Finset ℕ := (Finset.range (M + 1)).filter (· ∈ A)
    let rS : ℕ → ℕ := fun n => ((S ×ˢ S).filter (fun ab => ab.1 + ab.2 = n)).card
    (∑ a ∈ S, z ^ a) ^ 2 =
      (c : ℂ) * z / (1 - z) +
      (1 - z) * (∑ n ∈ Finset.range (M + 1), (E n : ℂ) * z ^ n) +
      (-(c : ℂ) * z ^ (M + 1) / (1 - z) + (E M : ℂ) * z ^ (M + 1)) +
      (∑ n ∈ Finset.Icc (M + 1) (2 * M), (rS n : ℂ) * z ^ n) := by
  intro RA E S rS
  have hrA_def : ∀ n : ℕ, n ≤ M →
      rS n = ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
        (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 = n)).card := by
    intro n hn
    dsimp only [rS, S]
    congr 1; ext ab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, ha1⟩, ⟨h2, ha2⟩⟩, hsum⟩
      exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, ha1, ha2, hsum⟩
    · rintro ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ha1, ha2, hsum⟩
      exact ⟨⟨⟨by omega, ha1⟩, ⟨by omega, ha2⟩⟩, hsum⟩
  have hRA_zero : RA 0 = rS 0 := by
    rw [hrA_def 0 (Nat.zero_le M)]
    dsimp only [RA]
    refine congrArg Finset.card ?_
    ext ab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor <;> (rintro ⟨h, ha1, ha2, hsum⟩; exact ⟨h, ha1, ha2, by omega⟩)
  have hRA_step : ∀ n : ℕ, 1 ≤ n → n ≤ M → RA n = RA (n - 1) + rS n := by
    intro n hn1 hnM
    rw [hrA_def n hnM]
    dsimp only [RA]
    have hsplit :
        (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n) =
        ((Finset.Icc 0 (n - 1) ×ˢ Finset.Icc 0 (n - 1)).filter
          (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n - 1)) ∪
        ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
          (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 = n)) := by
      ext ab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ha1, ha2, hle⟩
        by_cases heq : ab.1 + ab.2 = n
        · right; exact ⟨⟨⟨Nat.zero_le _, h1⟩, ⟨Nat.zero_le _, h2⟩⟩, ha1, ha2, heq⟩
        · left; exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, ha1, ha2, by omega⟩
      · rintro (⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ha1, ha2, hle⟩ | ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ha1, ha2, heq⟩)
        · exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, ha1, ha2, by omega⟩
        · exact ⟨⟨⟨Nat.zero_le _, h1⟩, ⟨Nat.zero_le _, h2⟩⟩, ha1, ha2, by omega⟩
    have hdisj : Disjoint
        ((Finset.Icc 0 (n - 1) ×ˢ Finset.Icc 0 (n - 1)).filter
          (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n - 1))
        ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
          (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 = n)) := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hFsq : (∑ a ∈ S, z ^ a) ^ 2 = ∑ n ∈ Finset.range (2 * M + 1), (rS n : ℂ) * z ^ n := by
    rw [sq, Finset.sum_mul]
    have h1 :
        ∑ a ∈ S, z ^ a * ∑ b ∈ S, z ^ b = ∑ ab ∈ S ×ˢ S, z ^ (ab.1 + ab.2) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; rw [pow_add]
    rw [h1]
    have h2 :
        ∑ ab ∈ S ×ˢ S, z ^ (ab.1 + ab.2) =
          ∑ n ∈ Finset.range (2 * M + 1),
            ∑ ab ∈ (S ×ˢ S).filter (fun ab => ab.1 + ab.2 = n), z ^ (ab.1 + ab.2) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℕ => ab.1 + ab.2)
      intro ab hab
      rcases Finset.mem_product.mp hab with ⟨h1, h2⟩
      have ha := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hb := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      exact Finset.mem_range.mpr (by omega)
    rw [h2]
    apply Finset.sum_congr rfl; intro n _
    have h3 :
        ∑ ab ∈ (S ×ˢ S).filter (fun ab => ab.1 + ab.2 = n), z ^ (ab.1 + ab.2) =
          ∑ _ab ∈ (S ×ˢ S).filter (fun ab => ab.1 + ab.2 = n), z ^ n := by
      apply Finset.sum_congr rfl; intro ab hab; rw [(Finset.mem_filter.mp hab).2]
    rw [h3, Finset.sum_const, nsmul_eq_mul]
  have hsplit_F :
      ∑ n ∈ Finset.range (2 * M + 1), (rS n : ℂ) * z ^ n =
        (∑ n ∈ Finset.range (M + 1), (rS n : ℂ) * z ^ n) +
        (∑ n ∈ Finset.Icc (M + 1) (2 * M), (rS n : ℂ) * z ^ n) := by
    have hun : Finset.range (2 * M + 1) = Finset.range (M + 1) ∪ Finset.Icc (M + 1) (2 * M) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (M + 1)) (Finset.Icc (M + 1) (2 * M)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Icc] at h2; omega
    rw [hun, Finset.sum_union hdisj]
  have hhead :
      ∑ n ∈ Finset.range (M + 1), (rS n : ℂ) * z ^ n =
        ((RA 0 : ℝ) : ℂ) + ∑ n ∈ Finset.Icc 1 M, (((RA n : ℝ) - (RA (n - 1) : ℝ) : ℝ) : ℂ) * z ^ n := by
    have h0in : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0in]
    have her : (Finset.range (M + 1)).erase 0 = Finset.Icc 1 M := by
      ext n; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [her, hRA_zero, pow_zero, mul_one, Complex.ofReal_natCast]
    congr 1
    apply Finset.sum_congr rfl; intro n hn
    have hmem := Finset.mem_Icc.mp hn
    have hst := hRA_step n hmem.1 hmem.2
    have hcast : ((RA n : ℝ) - (RA (n - 1) : ℝ)) = (rS n : ℝ) := by
      have : (RA n : ℝ) = (RA (n - 1) : ℝ) + (rS n : ℝ) := by exact_mod_cast hst
      linarith
    rw [hcast, Complex.ofReal_natCast]
  have habel := abel_sum_R_exact (fun n => (RA n : ℝ)) z M
  have hRA_split :
      ∑ n ∈ Finset.range (M + 1), ((RA n : ℝ) : ℂ) * z ^ n =
        (c : ℂ) * (∑ n ∈ Finset.range (M + 1), (n : ℂ) * z ^ n) +
        (∑ n ∈ Finset.range (M + 1), (E n : ℂ) * z ^ n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    dsimp only [E]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hlin := sum_nat_mul_pow_identity z M
  have hgeom_Icc : ∑ n ∈ Finset.Icc 1 M, z ^ n = (z - z ^ (M + 1)) / (1 - z) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M, z ^ n = z * ∑ k ∈ Finset.range M, z ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), Nat.add_sub_cancel k 1⟩
      · intro n hn; rw [Finset.mem_Icc] at hn
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
    rw [h1, geom_sum_eq hz]
    have hne1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hne2 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    field_simp [hne1, hne2]
    ring
  have hEM : ((RA M : ℝ) : ℂ) = (c : ℂ) * (M : ℂ) + (E M : ℂ) := by
    dsimp only [E]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [hFsq, hsplit_F, hhead, habel, hRA_split, mul_add, ← mul_assoc, mul_comm (1 - z) (c : ℂ),
    mul_assoc, hlin, hgeom_Icc, hEM]
  have hne2 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [hne2]
  ring

-- Part 4: Modular bounds and main theorem

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  linarith

private lemma log_eight_gt_one : 1 < Real.log (8 : ℝ) := by
  have h2 := log_two_ge_half
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
  push_cast
  linarith

private lemma fr2_lower_bound (A : Set ℕ) [DecidablePred (· ∈ A)]
    (c ε C0 : ℝ) (hc : 0 < c) (hε_pos : 0 < ε) (hε_c4 : ε ≤ c / 4) (hC0_ge1 : 1 ≤ C0)
    (N0 N h M : ℕ) (hN100 : 100 ≤ N) (hh1 : 1 ≤ h) (hN0_le_M : N0 ≤ M)
    (hE_init : ∀ n : ℕ, n < N0 → |((((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
      (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n)).card : ℝ) - c * (n : ℝ))| ≤ C0)
    (hE_le_en : ∀ n : ℕ, N0 ≤ n → |((((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
      (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n)).card : ℝ) - c * (n : ℝ))| ≤ ε * (n : ℝ))
    (hE_all : ∀ n : ℕ, |((((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
      (fun ab => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n)).card : ℝ) - c * (n : ℝ))| ≤ (c + 1) * (n : ℝ) + C0)
    (hN_big : 64 * ((N0 : ℝ) * C0 + 1) ≤ c * (N : ℝ))
    (hrM_tail : (c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) * (1 - 1 / (N : ℝ)) ^ M ≤ 1 / (h : ℝ)) :
    (Real.sqrt c / 4) * Real.sqrt (N : ℝ) ≤
      ∑ a ∈ (Finset.range (M + 1)).filter (· ∈ A), (1 - 1 / (N : ℝ)) ^ (2 * a) := by
  let RA : ℕ → ℕ := fun n =>
    ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
      (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n)).card
  let E : ℕ → ℝ := fun n => (RA n : ℝ) - c * (n : ℝ)
  let S : Finset ℕ := (Finset.range (M + 1)).filter (· ∈ A)
  let rS : ℕ → ℕ := fun n => ((S ×ˢ S).filter (fun ab => ab.1 + ab.2 = n)).card
  set r : ℝ := 1 - 1 / (N : ℝ)
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hr9 : (9 / 10 : ℝ) ≤ r := by
    dsimp only [r]
    have : 1 / (N : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN100)
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [one_div_pos.mpr hNreal]
  have h1r2_ge : 1 / (N : ℝ) ≤ 1 - r ^ 2 := by
    have hfac : 1 - r ^ 2 = (1 / (N : ℝ)) * (1 + r) := by dsimp only [r]; ring
    rw [hfac]
    have h1 : (1 / (N : ℝ)) * 1 ≤ (1 / (N : ℝ)) * (1 + r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h1r2_le : 1 - r ^ 2 ≤ 2 / (N : ℝ) := by
    have hfac : 1 - r ^ 2 = (1 / (N : ℝ)) * (1 + r) := by dsimp only [r]; ring
    rw [hfac]
    have h1 : (1 / (N : ℝ)) * (1 + r) ≤ (1 / (N : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 / (N : ℝ)) * 2 = 2 / (N : ℝ) := by ring
    linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by linarith [one_div_pos.mpr hNreal]
  have hFr2_nn : 0 ≤ ∑ a ∈ S, r ^ (2 * a) := Finset.sum_nonneg (fun a _ => pow_nonneg hr_pos.le _)
  have hr2_ne1 : ((r ^ 2 : ℝ) : ℂ) ≠ 1 := by
    intro heq
    have : r ^ 2 = 1 := by exact_mod_cast heq
    nlinarith
  have hreal_sq : (∑ a ∈ S, r ^ (2 * a)) ^ 2 =
      c * r ^ 2 / (1 - r ^ 2) +
      (1 - r ^ 2) * (∑ n ∈ Finset.range (M + 1), E n * (r ^ 2) ^ n) +
      (-c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2) + E M * (r ^ 2) ^ (M + 1)) +
      (∑ n ∈ Finset.Icc (M + 1) (2 * M), (rS n : ℝ) * (r ^ 2) ^ n) := by
    have hdecomp_r2 := F_sq_decomposition A c M ((r ^ 2 : ℝ) : ℂ) hr2_ne1
    apply Complex.ofReal_injective
    push_cast
    simpa only [S, rS, RA, E, Complex.ofReal_pow, Complex.ofReal_sum, ← pow_mul] using hdecomp_r2
  have hTM_nn : 0 ≤ ∑ n ∈ Finset.Icc (M + 1) (2 * M), (rS n : ℝ) * (r ^ 2) ^ n :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg r) n))
  have hE_sum_abs :
      |(1 - r ^ 2) * ∑ n ∈ Finset.range (M + 1), E n * (r ^ 2) ^ n| ≤
        (1 - r ^ 2) * ((N0 : ℝ) * C0) + ε / (1 - r ^ 2) := by
    have h1 : |∑ n ∈ Finset.range (M + 1), E n * (r ^ 2) ^ n| ≤
        ∑ n ∈ Finset.range (M + 1), |E n| * (r ^ 2) ^ n := by
      calc |∑ n ∈ Finset.range (M + 1), E n * (r ^ 2) ^ n|
          ≤ ∑ n ∈ Finset.range (M + 1), |E n * (r ^ 2) ^ n| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Finset.range (M + 1), |E n| * (r ^ 2) ^ n := by
            apply Finset.sum_congr rfl; intro n _
            rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg r) n)]
    have h2 : ∑ n ∈ Finset.range (M + 1), |E n| * (r ^ 2) ^ n ≤
        (N0 : ℝ) * C0 + ε * ∑ n ∈ Finset.range (M + 1), (n : ℝ) * (r ^ 2) ^ n := by
      have hpt : ∀ n ∈ Finset.range (M + 1),
          |E n| * (r ^ 2) ^ n ≤ (if n < N0 then C0 else 0) + ε * ((n : ℝ) * (r ^ 2) ^ n) := by
        intro n _
        by_cases hn : n < N0
        · simp only [hn, ↓reduceIte]
          have h1' : |E n| ≤ C0 := hE_init n hn
          have hrle1 : (r ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg r) (by nlinarith)
          have hprod : |E n| * (r ^ 2) ^ n ≤ C0 * 1 :=
            mul_le_mul h1' hrle1 (pow_nonneg (sq_nonneg r) n) (by linarith)
          have hnn : 0 ≤ ε * ((n : ℝ) * (r ^ 2) ^ n) := by positivity
          linarith
        · simp only [hn, ↓reduceIte, zero_add]
          have h1' : |E n| ≤ ε * (n : ℝ) := hE_le_en n (by omega)
          have := mul_le_mul_of_nonneg_right h1' (pow_nonneg (sq_nonneg r) n)
          linarith
      calc ∑ n ∈ Finset.range (M + 1), |E n| * (r ^ 2) ^ n
          ≤ ∑ n ∈ Finset.range (M + 1), ((if n < N0 then C0 else 0) + ε * ((n : ℝ) * (r ^ 2) ^ n)) :=
            Finset.sum_le_sum hpt
        _ = (∑ n ∈ Finset.range (M + 1), if n < N0 then C0 else 0) +
            ε * ∑ n ∈ Finset.range (M + 1), (n : ℝ) * (r ^ 2) ^ n := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (N0 : ℝ) * C0 + ε * ∑ n ∈ Finset.range (M + 1), (n : ℝ) * (r ^ 2) ^ n := by
            have hsub : Finset.range N0 ⊆ Finset.range (M + 1) := Finset.range_mono (by omega)
            have hfin : ∑ n ∈ Finset.range (M + 1), (if n < N0 then C0 else 0) = (N0 : ℝ) * C0 := by
              rw [← Finset.sum_subset hsub]
              · have : ∑ n ∈ Finset.range N0, (if n < N0 then C0 else 0) =
                    ∑ _n ∈ Finset.range N0, C0 := by
                  apply Finset.sum_congr rfl; intro n hn; simp [Finset.mem_range.mp hn]
                rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              · intro n _ hn; simp [show ¬ n < N0 by simpa [Finset.mem_range] using hn]
            rw [hfin]
    have h3 := sum_nat_mul_pow_real_le (sq_nonneg r) (by nlinarith) M
    rw [abs_mul, abs_of_nonneg h1r2_pos.le]
    have h23 : ∑ n ∈ Finset.range (M + 1), |E n| * (r ^ 2) ^ n ≤
        (N0 : ℝ) * C0 + ε * (1 / (1 - r ^ 2) ^ 2) :=
      le_trans h2 (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hε_pos.le))
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h23) h1r2_pos.le
    have hcancel : (1 - r ^ 2) * (ε * (1 / (1 - r ^ 2) ^ 2)) = ε / (1 - r ^ 2) := by
      field_simp [h1r2_pos.ne']
    rw [mul_add, hcancel] at hmul
    exact hmul
  have htail_r2 :
      |-c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2) + E M * (r ^ 2) ^ (M + 1)| ≤ 1 := by
    have hr2M : (r ^ 2) ^ (M + 1) ≤ r ^ M := by
      have : (r ^ 2) ^ (M + 1) = r ^ M * r ^ (M + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [this]
      nlinarith [pow_le_one₀ hr_pos.le hr_lt1.le (n := M + 2), pow_nonneg hr_pos.le M]
    have h1 : |-c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2) + E M * (r ^ 2) ^ (M + 1)| ≤
        (c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) * r ^ M := by
      calc |-c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2) + E M * (r ^ 2) ^ (M + 1)|
          ≤ |-c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2)| + |E M * (r ^ 2) ^ (M + 1)| := abs_add_le _ _
        _ = c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2) + |E M| * (r ^ 2) ^ (M + 1) := by
            rw [abs_div, abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg (pow_nonneg (sq_nonneg r) _),
              abs_of_pos h1r2_pos, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg r) _)]
        _ ≤ c * r ^ M * (N : ℝ) + ((c + 1) * (M : ℝ) + C0) * r ^ M := by
            have ha : c * (r ^ 2) ^ (M + 1) / (1 - r ^ 2) ≤ c * r ^ M * (N : ℝ) := by
              rw [div_le_iff₀ h1r2_pos]
              have hcr : c * (r ^ 2) ^ (M + 1) ≤ c * r ^ M := mul_le_mul_of_nonneg_left hr2M hc.le
              have hN1 : 1 ≤ (N : ℝ) * (1 - r ^ 2) := by
                have := (div_le_iff₀ hNreal).mp h1r2_ge
                linarith
              have h1' : c * r ^ M * 1 ≤ c * r ^ M * ((N : ℝ) * (1 - r ^ 2)) :=
                mul_le_mul_of_nonneg_left hN1 (by positivity)
              linarith
            have hEM_bd : |E M| ≤ (c + 1) * (M : ℝ) + C0 := hE_all M
            have hb : |E M| * (r ^ 2) ^ (M + 1) ≤ ((c + 1) * (M : ℝ) + C0) * r ^ M :=
              mul_le_mul hEM_bd hr2M (pow_nonneg (sq_nonneg r) _) (by positivity)
            linarith
        _ = (c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) * r ^ M := by ring
    have h3 : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hh1) hh_pos.le
    linarith
  have hmain_ge : c * r ^ 2 / (1 - r ^ 2) - ε / (1 - r ^ 2) ≥ (c / 8) * (N : ℝ) := by
    have hr2_ge : (1 / 2 : ℝ) ≤ r ^ 2 := by nlinarith
    have hnum : c / 4 ≤ c * r ^ 2 - ε := by nlinarith
    have hdiv : (c / 4) / (2 / (N : ℝ)) ≤ (c * r ^ 2 - ε) / (1 - r ^ 2) :=
      div_le_div₀ (by linarith) hnum h1r2_pos h1r2_le
    have hcalc1 : (c * r ^ 2 - ε) / (1 - r ^ 2) = c * r ^ 2 / (1 - r ^ 2) - ε / (1 - r ^ 2) :=
      sub_div _ _ _
    have hcalc2 : (c / 4) / (2 / (N : ℝ)) = (c / 8) * (N : ℝ) := by field_simp [hNreal.ne']; ring
    linarith
  have hsmall_err : (1 - r ^ 2) * ((N0 : ℝ) * C0) + 1 ≤ (c / 16) * (N : ℝ) := by
    have hNC_nn : 0 ≤ (N0 : ℝ) * C0 := mul_nonneg (Nat.cast_nonneg N0) (by linarith)
    have h1 : (1 - r ^ 2) * ((N0 : ℝ) * C0) ≤ (2 / (N : ℝ)) * ((N0 : ℝ) * C0) :=
      mul_le_mul_of_nonneg_right h1r2_le hNC_nn
    have h2 : (2 / (N : ℝ)) * ((N0 : ℝ) * C0) ≤ (N0 : ℝ) * C0 := by
      have h2N : 2 / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNreal]; exact_mod_cast (by omega : 2 ≤ N)
      exact mul_le_of_le_one_left hNC_nn h2N
    linarith
  have hsq_ge : (c / 16) * (N : ℝ) ≤ (∑ a ∈ S, r ^ (2 * a)) ^ 2 := by
    have hE1 := (abs_le.mp hE_sum_abs).1
    have hT1 := (abs_le.mp htail_r2).1
    linarith
  have hsq_rhs : ((Real.sqrt c / 4) * Real.sqrt (N : ℝ)) ^ 2 = (c / 16) * (N : ℝ) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hNreal.le]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq_ge
  rw [← hsq_rhs, Real.sqrt_sq (by positivity), Real.sqrt_sq hFr2_nn] at hsqrt
  exact hsqrt

private lemma em_parseval_bound (E : ℕ → ℝ) (ε C0 : ℝ) (hε_pos : 0 < ε) (_hC0_ge1 : 1 ≤ C0)
    (N0 K M Q : ℕ) (hK10 : 10 ≤ K) (hN0_le_K : N0 ≤ K) (hN0_ge8 : 8 ≤ N0)
    (hK4_le_M : K ^ 4 ≤ M) (hM_lt_Q : M + 1 ≤ Q) (hQpos : 0 < Q)
    (hE_init : ∀ n < N0, |E n| ≤ C0)
    (hE_small : ∀ n, N0 ≤ n → |E n| < ε * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)))
    (hK_big : 64 * ((N0 : ℝ) * C0 ^ 2) ≤ ε ^ 2 * (K : ℝ)) :
    let N : ℕ := K ^ 4
    let r : ℝ := 1 - 1 / (N : ℝ)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
    ∑ j ∈ Finset.range Q,
      ‖∑ n ∈ Finset.range (M + 1), (E n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖ ^ 2 ≤
      (Q : ℝ) * ((3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ))) := by
  intro N r ζ
  have hN100 : 100 ≤ N := by
    dsimp only [N]; have : 10 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hK10 4; omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hQreal : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hN_eq_K4 : (N : ℝ) = (K : ℝ) ^ 4 := by dsimp only [N]; push_cast; rfl
  have hsqrtN : Real.sqrt (N : ℝ) = (K : ℝ) ^ 2 := by
    rw [hN_eq_K4, show (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hssN : Real.sqrt (Real.sqrt (N : ℝ)) = (K : ℝ) := by
    rw [hsqrtN, Real.sqrt_sq hKreal.le]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_pos this
  have hlogN_le4K : Real.log (N : ℝ) ≤ 4 * (K : ℝ) := by
    have := log_le_four_mul_sqrt_sqrt hNreal
    rwa [hssN] at this
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : 1 / (N : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN100)
    linarith
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [one_div_pos.mpr hNreal]
  have h1r2_ge : 1 / (N : ℝ) ≤ 1 - r ^ 2 := by
    have hfac : 1 - r ^ 2 = (1 / (N : ℝ)) * (1 + r) := by dsimp only [r]; ring
    rw [hfac]
    have h1 : (1 / (N : ℝ)) * 1 ≤ (1 / (N : ℝ)) * (1 + r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by linarith [one_div_pos.mpr hNreal]
  let gE : ℕ → ℂ := fun n => if n ≤ M then (E n : ℂ) * (r : ℂ) ^ n else 0
  have hpar := parseval_roots_of_unity Q hQpos gE
  have hEM_eq : ∀ j : ℕ,
      (∑ n ∈ Finset.range (M + 1), (E n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n) =
        ∑ n ∈ Finset.range Q, gE n * ζ ^ (j * n) := by
    intro j
    have hsub : Finset.range (M + 1) ⊆ Finset.range Q := Finset.range_mono hM_lt_Q
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro n hn
      have hnM : n ≤ M := by rw [Finset.mem_range] at hn; omega
      simp only [gE, hnM, ↓reduceIte, mul_pow, ← pow_mul, mul_assoc]
    · intro n _ hn
      have hnM : ¬ n ≤ M := by rw [Finset.mem_range] at hn; omega
      simp [gE, hnM]
  have hsum_eq :
      ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range (M + 1), (E n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖ ^ 2 =
        (Q : ℝ) * ∑ n ∈ Finset.range (M + 1), (E n) ^ 2 * (r ^ 2) ^ n := by
    have h1 :
        ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range (M + 1), (E n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖ ^ 2 =
          ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range Q, gE n * ζ ^ (j * n)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro j _; rw [hEM_eq j]
    rw [h1, hpar]
    congr 1
    have hsub : Finset.range (M + 1) ⊆ Finset.range Q := Finset.range_mono hM_lt_Q
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro n hn
      have hnM : n ≤ M := by rw [Finset.mem_range] at hn; omega
      simp only [gE, hnM, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hr_pos.le, mul_pow, sq_abs]
      rw [← pow_mul, mul_comm n 2, pow_mul]
    · intro n _ hn
      have hnM : ¬ n ≤ M := by rw [Finset.mem_range] at hn; omega
      simp [gE, hnM]
  rw [hsum_eq]
  apply mul_le_mul_of_nonneg_left _ hQreal.le
  let N1 : ℕ := K ^ 2
  have hN0_le_N1 : N0 ≤ N1 := by
    have h2 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
    omega
  have hN1_le_M : N1 ≤ M := by
    have : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hptE : ∀ n ∈ Finset.range (M + 1),
      (E n) ^ 2 * (r ^ 2) ^ n ≤
        (if n < N0 then C0 ^ 2 else if n < N1 then ε ^ 2 * (K : ℝ) else 0) +
        (2 * ε ^ 2 / Real.log (N : ℝ)) * (Real.sqrt (n : ℝ) * (r ^ 2) ^ n) := by
    intro n _
    have hr2_le1 : (r ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg r) (by nlinarith)
    have htail_nn : 0 ≤ (2 * ε ^ 2 / Real.log (N : ℝ)) * (Real.sqrt (n : ℝ) * (r ^ 2) ^ n) := by
      positivity
    by_cases hn0 : n < N0
    · simp only [hn0, ↓reduceIte]
      have h1 := hE_init n hn0
      have hsq : (E n) ^ 2 ≤ C0 ^ 2 := by
        rw [← sq_abs (E n)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hprod : (E n) ^ 2 * (r ^ 2) ^ n ≤ C0 ^ 2 * 1 :=
        mul_le_mul hsq hr2_le1 (pow_nonneg (sq_nonneg r) n) (sq_nonneg C0)
      linarith
    · simp only [hn0, ↓reduceIte]
      have hsm := hE_small n (by omega)
      have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
      have hlog1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le log_eight_gt_one (Real.log_le_log (by norm_num) hn8)
      have hEsq : (E n) ^ 2 ≤ ε ^ 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg (E n)) hsm.le 2
        rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (by linarith : 0 ≤ Real.log (n : ℝ))] at hsq
        exact hsq
      by_cases hn1 : n < N1
      · simp only [hn1, ↓reduceIte]
        have hle_K : Real.sqrt (n : ℝ) ≤ (K : ℝ) := by
          have : (n : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast (show n ≤ K ^ 2 by omega)
          calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((K : ℝ) ^ 2) := Real.sqrt_le_sqrt this
            _ = (K : ℝ) := Real.sqrt_sq hKreal.le
        have hdiv1 : ε ^ 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ ε ^ 2 * (K : ℝ) := by
          have h1 : ε ^ 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ ε ^ 2 * Real.sqrt (n : ℝ) :=
            div_le_self (by positivity) hlog1.le
          have h2 := mul_le_mul_of_nonneg_left hle_K (sq_nonneg ε)
          linarith
        nlinarith
      · simp only [hn1, ↓reduceIte, zero_add]
        have hlog_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
          have hn_ge : Real.sqrt (N : ℝ) ≤ (n : ℝ) := by
            rw [hsqrtN]; exact_mod_cast (show K ^ 2 ≤ n by omega)
          have hlog_sq : Real.log (Real.sqrt (N : ℝ)) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (Real.sqrt_pos.mpr hNreal) hn_ge
          rw [Real.log_sqrt hNreal.le] at hlog_sq
          exact hlog_sq
        have hdiv : ε ^ 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤
            (2 * ε ^ 2 / Real.log (N : ℝ)) * Real.sqrt (n : ℝ) := by
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ ε ^ 2 * Real.sqrt (n : ℝ))
            (by linarith : 0 < Real.log (N : ℝ) / 2) hlog_ge
          have h2 : ε ^ 2 * Real.sqrt (n : ℝ) / (Real.log (N : ℝ) / 2) =
              (2 * ε ^ 2 / Real.log (N : ℝ)) * Real.sqrt (n : ℝ) := by
            field_simp [hlogN_pos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_right (le_trans hEsq hdiv) (pow_nonneg (sq_nonneg r) n)
        linarith
  have hsum_split := Finset.sum_le_sum hptE
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_split
  have hhead_le :
      ∑ n ∈ Finset.range (M + 1), (if n < N0 then C0 ^ 2 else if n < N1 then ε ^ 2 * (K : ℝ) else 0) ≤
        (N0 : ℝ) * C0 ^ 2 + ε ^ 2 * (K : ℝ) ^ 3 := by
    have hsub : Finset.range N1 ⊆ Finset.range (M + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · have hpt2 : ∀ n ∈ Finset.range N1,
          (if n < N0 then C0 ^ 2 else if n < N1 then ε ^ 2 * (K : ℝ) else 0) ≤
            (if n < N0 then C0 ^ 2 else 0) + ε ^ 2 * (K : ℝ) := by
        intro n hn
        have hn1 : n < N1 := Finset.mem_range.mp hn
        by_cases hn0 : n < N0
        · simp only [hn0, ↓reduceIte]
          have hnn : 0 ≤ ε ^ 2 * (K : ℝ) := by positivity
          linarith
        · simp only [hn0, hn1, ↓reduceIte, zero_add]; exact le_rfl
      calc ∑ n ∈ Finset.range N1,
            (if n < N0 then C0 ^ 2 else if n < N1 then ε ^ 2 * (K : ℝ) else 0)
          ≤ ∑ n ∈ Finset.range N1, ((if n < N0 then C0 ^ 2 else 0) + ε ^ 2 * (K : ℝ)) :=
            Finset.sum_le_sum hpt2
        _ = (∑ n ∈ Finset.range N1, if n < N0 then C0 ^ 2 else 0) +
            (N1 : ℝ) * (ε ^ 2 * (K : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (N0 : ℝ) * C0 ^ 2 + ε ^ 2 * (K : ℝ) ^ 3 := by
            have hsub0 : Finset.range N0 ⊆ Finset.range N1 := Finset.range_mono hN0_le_N1
            have h0 : ∑ n ∈ Finset.range N1, (if n < N0 then C0 ^ 2 else 0) = (N0 : ℝ) * C0 ^ 2 := by
              rw [← Finset.sum_subset hsub0]
              · have : ∑ n ∈ Finset.range N0, (if n < N0 then C0 ^ 2 else 0) =
                    ∑ _n ∈ Finset.range N0, C0 ^ 2 := by
                  apply Finset.sum_congr rfl; intro n hn; simp [Finset.mem_range.mp hn]
                rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              · intro n _ hn; simp [show ¬ n < N0 by simpa [Finset.mem_range] using hn]
            rw [h0]; dsimp only [N1]; push_cast; ring
    · intro n _ hn
      have h1 : ¬ n < N1 := by simpa [Finset.mem_range] using hn
      have h0 : ¬ n < N0 := by omega
      simp [h0, h1]
  have hhead_small :
      (N0 : ℝ) * C0 ^ 2 + ε ^ 2 * (K : ℝ) ^ 3 ≤
        (ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)) := by
    have hNsqrt : (N : ℝ) * Real.sqrt (N : ℝ) = (K : ℝ) ^ 4 * (K : ℝ) ^ 2 := by
      rw [hsqrtN, hN_eq_K4]
    rw [hNsqrt]
    have hK10r : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
    have hK5 : (K : ℝ) ≤ (K : ℝ) ^ 5 := by
      simpa using pow_le_pow_right₀ hK1 (show 1 ≤ 5 by omega)
    have hpart1 : (N0 : ℝ) * C0 ^ 2 ≤ (ε ^ 2 * (K : ℝ) ^ 5) / 8 := by
      have hεK5 := mul_le_mul_of_nonneg_left hK5 (sq_nonneg ε)
      have hnn : 0 ≤ ε ^ 2 * (K : ℝ) ^ 5 := by positivity
      linarith
    have hpart2 : ε ^ 2 * (K : ℝ) ^ 3 ≤ (ε ^ 2 * (K : ℝ) ^ 5) / 8 := by
      have hK2 : (8 : ℝ) ≤ (K : ℝ) ^ 2 := by
        have := mul_le_mul hK10r hK10r (by norm_num) (by linarith)
        linarith [show (K : ℝ) * (K : ℝ) = (K : ℝ) ^ 2 by ring]
      have h8K3 : 8 * (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 5 := by
        have := mul_le_mul_of_nonneg_right hK2 (pow_nonneg hKreal.le 3)
        linarith [show (K : ℝ) ^ 2 * (K : ℝ) ^ 3 = (K : ℝ) ^ 5 by ring]
      have := mul_le_mul_of_nonneg_left h8K3 (sq_nonneg ε)
      linarith
    have hrew : (ε ^ 2 / (4 * (K : ℝ))) * ((K : ℝ) ^ 4 * (K : ℝ) ^ 2) =
        (ε ^ 2 * (K : ℝ) ^ 5) / 4 := by field_simp [hKreal.ne']
    have hcomb : (ε ^ 2 / (4 * (K : ℝ))) * ((K : ℝ) ^ 4 * (K : ℝ) ^ 2) ≤
        (ε ^ 2 / Real.log (N : ℝ)) * ((K : ℝ) ^ 4 * (K : ℝ) ^ 2) := by
      have : ε ^ 2 / (4 * (K : ℝ)) ≤ ε ^ 2 / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg ε) hlogN_pos hlogN_le4K
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have hsqrt_sum :
      ∑ n ∈ Finset.range (M + 1), Real.sqrt (n : ℝ) * (r ^ 2) ^ n ≤
        (N : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 := sum_sqrt_mul_pow_real_le (sq_nonneg r) (by nlinarith) M
    have hinv : 1 / (1 - r ^ 2) ≤ (N : ℝ) := by
      rw [div_le_iff₀ h1r2_pos]
      have := (div_le_iff₀ hNreal).mp h1r2_ge
      linarith
    have h2 := mul_le_mul hinv (Real.sqrt_le_sqrt hinv) (Real.sqrt_nonneg _) hNreal.le
    linarith
  have hmul_tail := mul_le_mul_of_nonneg_left hsqrt_sum (by positivity : 0 ≤ 2 * ε ^ 2 / Real.log (N : ℝ))
  have hadd : (ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)) +
      (2 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)) =
      (3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
  linarith

private lemma tail_choice_bound (c C0 : ℝ) (hc : 0 < c) (hC0 : 1 ≤ C0)
    (N h : ℕ) (hN : 4 ≤ N) (hh : 1 ≤ h) :
    ∃ M : ℕ, N ≤ M ∧
      ((M : ℝ) * ((2 * c + 1) * (2 * (M : ℝ)) + C0) + c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) *
        (1 - 1 / (N : ℝ)) ^ M ≤ 1 / (h : ℝ) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  let B0 : ℕ := max (N + 10) (⌈100 * (N : ℝ) ^ 4 * (2 * c + C0 + 2) * (h : ℝ)⌉₊ + 10)
  have hkM : ∃ kM : ℕ, N + 10 ≤ kM ∧
      100 * (N : ℝ) ^ 4 * (2 * c + C0 + 2) * (h : ℝ) ≤ (kM : ℝ) :=
    ⟨B0, le_max_left _ _, le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈100 * (N : ℝ) ^ 4 * (2 * c + C0 + 2) * (h : ℝ)⌉₊ ≤ B0 by omega))⟩
  rcases hkM with ⟨kM, hkMN, hkM_big⟩
  refine ⟨4 * kM, by omega, ?_⟩
  set r : ℝ := 1 - 1 / (N : ℝ)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
    linarith
  have hkM1 : 1 ≤ kM := by omega
  have hkM_pos : (0 : ℝ) < (kM : ℝ) := by exact_mod_cast (by omega : 0 < kM)
  have hrk := r_pow_le_div (by omega : 2 ≤ N) kM hkM1
  have hrM : r ^ (4 * kM) ≤ ((N : ℝ) / (kM : ℝ)) ^ 4 := by
    have : r ^ (4 * kM) = (r ^ kM) ^ 4 := by rw [← pow_mul, mul_comm]
    rw [this]
    exact pow_le_pow_left₀ (pow_nonneg hr_pos.le kM) hrk 4
  have hM_eq : ((4 * kM : ℕ) : ℝ) = 4 * (kM : ℝ) := by push_cast; ring
  have hNk : (N : ℝ) ≤ (kM : ℝ) := by exact_mod_cast (show N ≤ kM by omega)
  have hk1 : (1 : ℝ) ≤ (kM : ℝ) := by exact_mod_cast hkM1
  have hpref :
      ((4 * kM : ℕ) : ℝ) * ((2 * c + 1) * (2 * ((4 * kM : ℕ) : ℝ)) + C0) + c * (N : ℝ) +
        ((c + 1) * ((4 * kM : ℕ) : ℝ) + C0) ≤ 50 * (2 * c + C0 + 2) * (kM : ℝ) ^ 2 := by
    rw [hM_eq]
    have hkk : (kM : ℝ) ≤ (kM : ℝ) ^ 2 := by nlinarith
    have h1k2 : (1 : ℝ) ≤ (kM : ℝ) ^ 2 := by nlinarith
    have hC0k : C0 * (kM : ℝ) ≤ C0 * (kM : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hkk (by linarith)
    have hC01 : C0 ≤ C0 * (kM : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1k2 (by linarith : 0 ≤ C0); linarith
    have hcN : c * (N : ℝ) ≤ c * (kM : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (le_trans hNk hkk) hc.le
    have hc1k : (c + 1) * (kM : ℝ) ≤ (c + 1) * (kM : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hkk (by linarith)
    have hpos_k2 : 0 ≤ (kM : ℝ) ^ 2 := sq_nonneg _
    have hcoeff : (69 * c + 5 * C0 + 36) * (kM : ℝ) ^ 2 ≤ (100 * c + 50 * C0 + 100) * (kM : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hpos_k2
    linarith
  have hprod :
      50 * (2 * c + C0 + 2) * (kM : ℝ) ^ 2 * ((N : ℝ) / (kM : ℝ)) ^ 4 =
        50 * (2 * c + C0 + 2) * (N : ℝ) ^ 4 / (kM : ℝ) ^ 2 := by
    field_simp [hkM_pos.ne']
  have hdiv_le : 50 * (2 * c + C0 + 2) * (N : ℝ) ^ 4 / (kM : ℝ) ^ 2 ≤ 1 / (h : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hkM_pos 2) hh_pos]
    nlinarith [sq_nonneg (kM : ℝ)]
  have hrM_nn : 0 ≤ r ^ (4 * kM) := pow_nonneg hr_pos.le (4 * kM)
  calc (((4 * kM : ℕ) : ℝ) * ((2 * c + 1) * (2 * ((4 * kM : ℕ) : ℝ)) + C0) + c * (N : ℝ) +
        ((c + 1) * ((4 * kM : ℕ) : ℝ) + C0)) * r ^ (4 * kM)
      ≤ (50 * (2 * c + C0 + 2) * (kM : ℝ) ^ 2) * ((N : ℝ) / (kM : ℝ)) ^ 4 :=
        mul_le_mul hpref hrM hrM_nn (by positivity)
    _ = 50 * (2 * c + C0 + 2) * (N : ℝ) ^ 4 / (kM : ℝ) ^ 2 := hprod
    _ ≤ 1 / (h : ℝ) := hdiv_le

private lemma erdos_fuchs_main (A : Set ℕ) [DecidablePred (· ∈ A)] (c : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M0 : ℕ, ∃ N : ℕ, N ≥ M0 ∧ N ≥ 2 ∧
      |(((((Finset.Icc 0 N) ×ˢ (Finset.Icc 0 N)).filter
          (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)).card : ℝ)
        - c * (N : ℝ))| ≥ ε * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ)) := by
  let RA : ℕ → ℕ := fun n =>
    ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter
      (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ n)).card
  let E : ℕ → ℝ := fun n => (RA n : ℝ) - c * (n : ℝ)
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let δ : ℝ := Real.sqrt c / (24 * c)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let ε : ℝ := min (min (c / 4) 1) ((Real.sqrt c / 12) / Real.sqrt (54 / δ))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    apply lt_min (lt_min (by linarith) (by norm_num))
    apply div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  have hε_le_c4 : ε ≤ c / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_spec : ε * Real.sqrt (54 / δ) ≤ Real.sqrt c / 12 := by
    have h1 : ε ≤ (Real.sqrt c / 12) / Real.sqrt (54 / δ) := min_le_right _ _
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp h1
  refine ⟨ε, hε_pos, ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨M0, hM0⟩
  let N0 : ℕ := max M0 8
  have hN0_ge8 : 8 ≤ N0 := le_max_right M0 8
  have hE_small : ∀ n : ℕ, N0 ≤ n →
      |E n| < ε * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
    intro n hn
    have h1 := hM0 n (le_trans (le_max_left M0 8) hn) (by omega)
    rw [rpow_quarter_eq_sqrt_sqrt (Nat.cast_nonneg n)] at h1
    exact h1
  let C0 : ℝ := 1 + ∑ n ∈ Finset.range N0, |E n|
  have hC0_ge1 : 1 ≤ C0 := by
    dsimp only [C0]
    linarith [Finset.sum_nonneg (s := Finset.range N0) (fun n _ => abs_nonneg (E n))]
  have hE_init : ∀ n : ℕ, n < N0 → |E n| ≤ C0 := by
    intro n hn
    dsimp only [C0]
    have hmem : n ∈ Finset.range N0 := Finset.mem_range.mpr hn
    have hle : |E n| ≤ ∑ k ∈ Finset.range N0, |E k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (E k)) hmem
    linarith
  have hE_le_en : ∀ n : ℕ, N0 ≤ n → |E n| ≤ ε * (n : ℝ) := by
    intro n hn
    have hsm := hE_small n hn
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
    have hlog1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le log_eight_gt_one (Real.log_le_log (by norm_num) hn8)
    have hsqlog1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1.le
    have hdiv_le : ε * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) ≤
        ε * Real.sqrt (Real.sqrt (n : ℝ)) :=
      div_le_self (by positivity) hsqlog1
    have hss_le : Real.sqrt (Real.sqrt (n : ℝ)) ≤ (n : ℝ) := by
      have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      have h2 : Real.sqrt (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      linarith
    have := mul_le_mul_of_nonneg_left hss_le hε_pos.le
    linarith
  have hE_all_bound : ∀ n : ℕ, |E n| ≤ (c + 1) * (n : ℝ) + C0 := by
    intro n
    by_cases hn : n < N0
    · have := hE_init n hn
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have := hE_le_en n (by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hRA_bound : ∀ n : ℕ, (RA n : ℝ) ≤ (2 * c + 1) * (n : ℝ) + C0 := by
    intro n
    have h := hE_all_bound n
    dsimp only [E] at h
    have := (abs_le.mp h).2
    linarith
  -- Choose K as an abstract natural number satisfying all threshold inequalities
  have hK_ex : ∃ K : ℕ, 10 ≤ K ∧ N0 ≤ K ∧
      16 ≤ δ * (K : ℝ) ∧ 4 * δ ≤ (K : ℝ) ∧ 24 ≤ Real.sqrt c * (K : ℝ) ∧
      64 * ((N0 : ℝ) * C0 ^ 2) ≤ ε ^ 2 * (K : ℝ) ∧
      64 * ((N0 : ℝ) * C0 + 1) ≤ c * (K : ℝ) := by
    let K0 : ℕ := max (max (max (max (N0 + 10) (⌈16 / δ⌉₊ + 1)) (⌈4 * δ⌉₊ + 1))
      (⌈24 / Real.sqrt c⌉₊ + 1))
      (max (⌈64 * ((N0 : ℝ) * C0 ^ 2) / ε ^ 2⌉₊ + 1) (⌈64 * ((N0 : ℝ) * C0 + 1) / c⌉₊ + 1))
    refine ⟨K0, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 16 / δ ≤ (K0 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈16 / δ⌉₊ ≤ K0 by omega))
      have h2 := (div_le_iff₀ hδ_pos).mp h1
      linarith
    · exact le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 * δ⌉₊ ≤ K0 by omega))
    · have h1 : 24 / Real.sqrt c ≤ (K0 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈24 / Real.sqrt c⌉₊ ≤ K0 by omega))
      have h2 := (div_le_iff₀ hsqrtc_pos).mp h1
      linarith
    · have h1 : 64 * ((N0 : ℝ) * C0 ^ 2) / ε ^ 2 ≤ (K0 : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈64 * ((N0 : ℝ) * C0 ^ 2) / ε ^ 2⌉₊ ≤ K0 by omega))
      have h2 := (div_le_iff₀ (pow_pos hε_pos 2)).mp h1
      linarith
    · have h1 : 64 * ((N0 : ℝ) * C0 + 1) / c ≤ (K0 : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈64 * ((N0 : ℝ) * C0 + 1) / c⌉₊ ≤ K0 by omega))
      have h2 := (div_le_iff₀ hc).mp h1
      linarith
  rcases hK_ex with ⟨K, hK10, hN0_le_K, hKδ1, hKδ2, hKsc, hKε, hKc⟩
  set N : ℕ := K ^ 4
  have hN_ge10000 : 10000 ≤ N := by
    have : 10 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hK10 4; omega
  have hN_ge100 : 100 ≤ N := by omega
  have hN_ge_K : K ≤ N := Nat.le_self_pow (by norm_num) K
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hN_eq_K4 : (N : ℝ) = (K : ℝ) ^ 4 := by dsimp only [N]; push_cast; rfl
  have hsqrtN : Real.sqrt (N : ℝ) = (K : ℝ) ^ 2 := by
    rw [hN_eq_K4, show (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hssN : Real.sqrt (Real.sqrt (N : ℝ)) = (K : ℝ) := by
    rw [hsqrtN, Real.sqrt_sq hKreal.le]
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
    have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (N : ℝ) := by
      have : 2 ^ 8 ≤ N := by omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) h256
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_two_ge_half]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_le4K : Real.log (N : ℝ) ≤ 4 * (K : ℝ) := by
    have := log_le_four_mul_sqrt_sqrt hNreal
    rwa [hssN] at this
  set hReal : ℝ := δ * Real.sqrt (N : ℝ) / Real.log (N : ℝ)
  have hhReal_ge4 : 4 ≤ hReal := by
    dsimp only [hReal]
    rw [le_div_iff₀ hlogN_pos, hsqrtN]
    have h1 : 16 * (K : ℝ) ≤ δ * (K : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKδ1 hKreal.le; linarith
    linarith
  have hhReal_leN : hReal ≤ (N : ℝ) := by
    dsimp only [hReal]
    rw [div_le_iff₀ hlogN_pos, hsqrtN]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hδK : δ ≤ (K : ℝ) := by linarith
    have h1a : δ * (K : ℝ) ^ 2 ≤ (K : ℝ) * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hδK (sq_nonneg (K : ℝ))
    have h1b : (K : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
      have : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hK1 (pow_nonneg hKreal.le 3)
        linarith [show (K : ℝ) ^ 3 * (K : ℝ) = (K : ℝ) ^ 4 by ring]
      linarith [show (K : ℝ) * (K : ℝ) ^ 2 = (K : ℝ) ^ 3 by ring]
    have h1' : δ * (K : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
      rw [hN_eq_K4]; linarith [pow_nonneg hKreal.le 4]
    have h2 : 4 * (N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogN_ge4 hNreal.le; linarith
    exact le_trans h1' h2
  let h : ℕ := ⌊hReal⌋₊
  have hh_le_hReal : (h : ℝ) ≤ hReal := Nat.floor_le (by linarith)
  have hh_gt : hReal - 1 < (h : ℝ) := by linarith [Nat.lt_floor_add_one hReal]
  have hh_ge2 : 2 ≤ h := by
    have : (2 : ℝ) ≤ (h : ℝ) := by linarith
    exact_mod_cast this
  have hh_ge_half : hReal / 2 ≤ (h : ℝ) := by linarith
  have hh_le_N : h ≤ N := by
    have : (h : ℝ) ≤ (N : ℝ) := le_trans hh_le_hReal hhReal_leN
    exact_mod_cast this
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  set r : ℝ := 1 - 1 / (N : ℝ)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : 1 / (N : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN_ge100)
    linarith
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [one_div_pos.mpr hNreal]
  obtain ⟨M, hN_le_M, hrM_small⟩ := tail_choice_bound c C0 hc hC0_ge1 N h (by omega) (by omega)
  let Q2 : ℕ := 2 * M + 2 * h + 2 * N + 10
  let Q : ℕ := 2 * Q2
  have hQpos : 0 < Q := by omega
  have hQreal : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  let S : Finset ℕ := (Finset.range (M + 1)).filter (· ∈ A)
  let rS : ℕ → ℕ := fun n => ((S ×ˢ S).filter (fun ab => ab.1 + ab.2 = n)).card
  let F : ℂ → ℂ := fun z => ∑ a ∈ S, z ^ a
  -- Step A: Lower bound on F(r^2)
  have hFr2_ge : (Real.sqrt c / 4) * Real.sqrt (N : ℝ) ≤ ∑ a ∈ S, r ^ (2 * a) := by
    have hN_big : 64 * ((N0 : ℝ) * C0 + 1) ≤ c * (N : ℝ) := by
      have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_K
      exact le_trans hKc (mul_le_mul_of_nonneg_left hKN hc.le)
    have hrM_tail : (c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) * r ^ M ≤ 1 / (h : ℝ) := by
      have hnn : 0 ≤ (M : ℝ) * ((2 * c + 1) * (2 * (M : ℝ)) + C0) * r ^ M := by positivity
      linarith
    exact fr2_lower_bound A c ε C0 hc hε_pos hε_le_c4 hC0_ge1 N0 N h M hN_ge100 (by omega)
      (by omega) hE_init hE_le_en hE_all_bound hN_big hrM_tail
  -- Step B: Lower bound on weighted Parseval sum
  have hLHS :
      (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 4) * Real.sqrt (N : ℝ)) ≤
        ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 2 := by
    have h1 := fejer_parseval_lower_bound S M h Q
      (fun a ha => by have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega)
      hQpos (by omega) r hr_pos.le
    exact le_trans (mul_le_mul_of_nonneg_left hFr2_ge (by positivity : 0 ≤ (Q : ℝ) * (h : ℝ))) h1
  -- Step C: Pointwise decomposition on the circle |z| = r
  let EM : ℂ → ℂ := fun z => ∑ n ∈ Finset.range (M + 1), (E n : ℂ) * z ^ n
  let TailP : ℂ → ℂ := fun z => -(c : ℂ) * z ^ (M + 1) / (1 - z) + (E M : ℂ) * z ^ (M + 1)
  let TM : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc (M + 1) (2 * M), (rS n : ℂ) * z ^ n
  have htail_pt : ∀ j ∈ Finset.range Q,
      ‖TailP ((r : ℂ) * ζ ^ j) + TM ((r : ℂ) * ζ ^ j)‖ ≤ 1 / (h : ℝ) := by
    intro j _
    set z : ℂ := (r : ℂ) * ζ ^ j
    have hz_norm : ‖z‖ = r := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_zeta_pow, mul_one]
    have h1z : 1 / (N : ℝ) ≤ ‖(1 : ℂ) - z‖ := by
      have := norm_one_sub_r_ge_sub hr_pos.le hr_lt1.le (ζ ^ j) (norm_zeta_pow Q j)
      dsimp only [z, r] at this ⊢; linarith
    have hTailP_le : ‖TailP z‖ ≤ (c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) * r ^ M := by
      dsimp only [TailP]
      calc ‖-(c : ℂ) * z ^ (M + 1) / (1 - z) + (E M : ℂ) * z ^ (M + 1)‖
          ≤ ‖-(c : ℂ) * z ^ (M + 1) / (1 - z)‖ + ‖(E M : ℂ) * z ^ (M + 1)‖ := norm_add_le _ _
        _ = c * r ^ (M + 1) / ‖(1 : ℂ) - z‖ + |E M| * r ^ (M + 1) := by
            rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le,
              norm_pow, hz_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm]
        _ ≤ c * r ^ M / (1 / (N : ℝ)) + ((c + 1) * (M : ℝ) + C0) * r ^ M := by
            have hrM1 : r ^ (M + 1) ≤ r ^ M := by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_pos.le M) hr_lt1.le
            have ha := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrM1 hc.le) (by positivity) h1z
            have hb := mul_le_mul (hE_all_bound M) hrM1 (pow_nonneg hr_pos.le _) (by positivity)
            linarith
        _ = (c * (N : ℝ) + ((c + 1) * (M : ℝ) + C0)) * r ^ M := by
            field_simp [hNreal.ne']
    have hTM_le : ‖TM z‖ ≤ (M : ℝ) * ((2 * c + 1) * (2 * (M : ℝ)) + C0) * r ^ M := by
      dsimp only [TM]
      have hpt : ∀ n ∈ Finset.Icc (M + 1) (2 * M),
          ‖(rS n : ℂ) * z ^ n‖ ≤ ((2 * c + 1) * (2 * (M : ℝ)) + C0) * r ^ M := by
        intro n hn
        have hmem := Finset.mem_Icc.mp hn
        rw [norm_mul, Complex.norm_natCast, norm_pow, hz_norm]
        have hrS_le : rS n ≤ RA n := by
          dsimp only [rS, RA, S]
          apply Finset.card_le_card
          intro ab hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab ⊢
          exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, hab.1.1.2, hab.1.2.2, by omega⟩
        have hrS_R : (rS n : ℝ) ≤ (2 * c + 1) * (2 * (M : ℝ)) + C0 := by
          have h1 : (rS n : ℝ) ≤ (RA n : ℝ) := by exact_mod_cast hrS_le
          have h2 := hRA_bound n
          have hn2M : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hmem.2
          have h3 := mul_le_mul_of_nonneg_left hn2M (by linarith : 0 ≤ 2 * c + 1)
          linarith
        have hrn : r ^ n ≤ r ^ M := pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
        exact mul_le_mul hrS_R hrn (pow_nonneg hr_pos.le n) (by positivity)
      calc ‖∑ n ∈ Finset.Icc (M + 1) (2 * M), (rS n : ℂ) * z ^ n‖
          ≤ ∑ n ∈ Finset.Icc (M + 1) (2 * M), ‖(rS n : ℂ) * z ^ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (M + 1) (2 * M), ((2 * c + 1) * (2 * (M : ℝ)) + C0) * r ^ M :=
            Finset.sum_le_sum hpt
        _ = (M : ℝ) * (((2 * c + 1) * (2 * (M : ℝ)) + C0) * r ^ M) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : 2 * M + 1 - (M + 1) = M := by omega
            rw [this]
        _ = (M : ℝ) * ((2 * c + 1) * (2 * (M : ℝ)) + C0) * r ^ M := by ring
    calc ‖TailP z + TM z‖ ≤ ‖TailP z‖ + ‖TM z‖ := norm_add_le _ _
      _ ≤ 1 / (h : ℝ) := by linarith
  have hpt_decomp : ∀ j ∈ Finset.range Q,
      ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 2 ≤
        c * (‖fejerPoly h (ζ ^ j)‖ ^ 2 / ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖) +
        (‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) * ‖EM ((r : ℂ) * ζ ^ j)‖ +
        (1 / (h : ℝ)) * ‖fejerPoly h (ζ ^ j)‖ ^ 2 := by
    intro j hj
    set z : ℂ := (r : ℂ) * ζ ^ j
    have hz_norm : ‖z‖ = r := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_zeta_pow, mul_one]
    have hz_ne1 : z ≠ 1 := by
      intro h1; have := congrArg norm h1; rw [hz_norm, norm_one] at this; linarith
    have hdec := F_sq_decomposition A c M z hz_ne1
    have hFnorm : ‖F z‖ ^ 2 = ‖F z ^ 2‖ := (norm_pow (F z) 2).symm
    have hF_le : ‖F z‖ ^ 2 ≤
        c / ‖(1 : ℂ) - z‖ + ‖(1 : ℂ) - z‖ * ‖EM z‖ + 1 / (h : ℝ) := by
      rw [hFnorm]
      have hdec' : F z ^ 2 = (c : ℂ) * z / (1 - z) + (1 - z) * EM z + (TailP z + TM z) := by
        dsimp only [F, EM, TailP, TM]; linear_combination hdec
      rw [hdec']
      have hpole : ‖(c : ℂ) * z / (1 - z)‖ ≤ c / ‖(1 : ℂ) - z‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hz_norm]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le hr_lt1.le) (norm_nonneg _)
      calc ‖(c : ℂ) * z / (1 - z) + (1 - z) * EM z + (TailP z + TM z)‖
          ≤ ‖(c : ℂ) * z / (1 - z) + (1 - z) * EM z‖ + ‖TailP z + TM z‖ := norm_add_le _ _
        _ ≤ ‖(c : ℂ) * z / (1 - z)‖ + ‖(1 - z) * EM z‖ + ‖TailP z + TM z‖ := by
            linarith [norm_add_le ((c : ℂ) * z / (1 - z)) ((1 - z) * EM z)]
        _ ≤ c / ‖(1 : ℂ) - z‖ + ‖(1 : ℂ) - z‖ * ‖EM z‖ + 1 / (h : ℝ) := by
            rw [norm_mul]; linarith [htail_pt j hj]
    have hmul := mul_le_mul_of_nonneg_right hF_le (sq_nonneg ‖fejerPoly h (ζ ^ j)‖)
    have hrew : (c / ‖(1 : ℂ) - z‖ + ‖(1 : ℂ) - z‖ * ‖EM z‖ + 1 / (h : ℝ)) *
          ‖fejerPoly h (ζ ^ j)‖ ^ 2 =
        c * (‖fejerPoly h (ζ ^ j)‖ ^ 2 / ‖(1 : ℂ) - z‖) +
        (‖(1 : ℂ) - z‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) * ‖EM z‖ +
        (1 / (h : ℝ)) * ‖fejerPoly h (ζ ^ j)‖ ^ 2 := by ring
    linarith
  have hRHS_sum := Finset.sum_le_sum hpt_decomp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hRHS_sum
  -- Term 1 bound
  have hTerm1 :
      c * (∑ j ∈ Finset.range Q, ‖fejerPoly h (ζ ^ j)‖ ^ 2 / ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖) ≤
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
    have h1 := sum_fejer_sq_div_one_sub Q2 N h (by omega) hh_ge2 hh_le_N (by omega)
    have h2 : 4 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have h3 : (Q : ℝ) * (h : ℝ) ^ 2 * (4 + Real.log (N : ℝ)) ≤
        2 * (Q : ℝ) * (h : ℝ) ^ 2 * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hQreal.le (sq_nonneg (h : ℝ)))
      linarith
    have hhlog : (h : ℝ) * Real.log (N : ℝ) ≤ δ * Real.sqrt (N : ℝ) :=
      (le_div_iff₀ hlogN_pos).mp hh_le_hReal
    have hcδ : 2 * c * δ = Real.sqrt c / 12 := by
      dsimp only [δ]; field_simp [hc.ne']; ring
    have h4 : c * (2 * (Q : ℝ) * (h : ℝ) ^ 2 * Real.log (N : ℝ)) ≤
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
      have hmul : 2 * c * ((h : ℝ) * Real.log (N : ℝ)) ≤ 2 * c * (δ * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hhlog (by linarith)
      have hQh_nn : 0 ≤ (Q : ℝ) * (h : ℝ) := by positivity
      calc c * (2 * (Q : ℝ) * (h : ℝ) ^ 2 * Real.log (N : ℝ))
          = (Q : ℝ) * (h : ℝ) * (2 * c * ((h : ℝ) * Real.log (N : ℝ))) := by ring
        _ ≤ (Q : ℝ) * (h : ℝ) * (2 * c * (δ * Real.sqrt (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul hQh_nn
        _ = (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
            rw [← mul_assoc (2 * c) δ, hcδ]
    have h1' := mul_le_mul_of_nonneg_left (le_trans h1 h3) hc.le
    linarith
  -- Term 2 bound
  have hTerm2 :
      (∑ j ∈ Finset.range Q,
          (‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) * ‖EM ((r : ℂ) * ζ ^ j)‖) ≤
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
    have hcs := cauchy_schwarz_finset (Finset.range Q)
      (fun j => ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2)
      (fun j => ‖EM ((r : ℂ) * ζ ^ j)‖)
      (fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (fun j _ => norm_nonneg _)
    have hfac1 :
        ∑ j ∈ Finset.range Q, (‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) ^ 2 ≤
          9 * (Q : ℝ) * (h : ℝ) := by
      have hrew :
          ∑ j ∈ Finset.range Q, (‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) ^ 2 =
            ∑ j ∈ Finset.range Q, ‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ ^ 2 * ‖fejerPoly h (ζ ^ j)‖ ^ 4 := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hrew]
      have hrh : (1 - r) * (h : ℝ) ≤ 1 := by
        dsimp only [r]
        have : 1 - (1 - 1 / (N : ℝ)) = 1 / (N : ℝ) := by ring
        rw [this, one_div_mul_eq_div, div_le_one hNreal]
        exact_mod_cast hh_le_N
      exact sum_one_sub_mul_fejer_fourth Q h hQpos (by omega) (by omega) r hr_pos.le hr_lt1.le hrh
    have hfac2 :
        ∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ^ 2 ≤
          (Q : ℝ) * ((3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ))) :=
      em_parseval_bound E ε C0 hε_pos hC0_ge1 N0 K M Q hK10 hN0_le_K hN0_ge8
        hN_le_M (by omega) hQpos hE_init hE_small hKε
    have hprod_sqrt :
        Real.sqrt (9 * (Q : ℝ) * (h : ℝ)) *
          Real.sqrt ((Q : ℝ) * ((3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)))) ≤
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
      have hinside :
          9 * (Q : ℝ) * (h : ℝ) *
            ((Q : ℝ) * ((3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)))) ≤
          ((Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ))) ^ 2 := by
        have hh_lb : (δ / 2) * Real.sqrt (N : ℝ) ≤ (h : ℝ) * Real.log (N : ℝ) := by
          have h1 : hReal / 2 * Real.log (N : ℝ) ≤ (h : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hh_ge_half hlogN_pos.le
          have h2 : hReal / 2 * Real.log (N : ℝ) = (δ / 2) * Real.sqrt (N : ℝ) := by
            dsimp only [hReal]; field_simp [hlogN_pos.ne']
          linarith
        have hdiv_le : (N : ℝ) * Real.sqrt (N : ℝ) / ((h : ℝ) * Real.log (N : ℝ)) ≤
            (2 / δ) * (N : ℝ) := by
          rw [div_le_iff₀ (mul_pos hh_pos hlogN_pos)]
          have h1 : (2 / δ) * (N : ℝ) * ((δ / 2) * Real.sqrt (N : ℝ)) = (N : ℝ) * Real.sqrt (N : ℝ) := by
            field_simp [hδ_pos.ne']
          have h2 := mul_le_mul_of_nonneg_left hh_lb (by positivity : 0 ≤ (2 / δ) * (N : ℝ))
          linarith
        have hε_sq : ε ^ 2 * (54 / δ) ≤ (Real.sqrt c / 12) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hε_le_spec 2
          rwa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 54 / δ)] at hsq
        have hstep1 :
            9 * (Q : ℝ) * (h : ℝ) *
              ((Q : ℝ) * ((3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)))) =
            ((Q : ℝ) * (h : ℝ)) ^ 2 * (27 * ε ^ 2 * ((N : ℝ) * Real.sqrt (N : ℝ) / ((h : ℝ) * Real.log (N : ℝ)))) := by
          field_simp [hh_pos.ne', hlogN_pos.ne']; ring
        have hstep2 :
            27 * ε ^ 2 * ((N : ℝ) * Real.sqrt (N : ℝ) / ((h : ℝ) * Real.log (N : ℝ))) ≤
              ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) ^ 2 := by
          calc 27 * ε ^ 2 * ((N : ℝ) * Real.sqrt (N : ℝ) / ((h : ℝ) * Real.log (N : ℝ)))
              ≤ 27 * ε ^ 2 * ((2 / δ) * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = (ε ^ 2 * (54 / δ)) * (N : ℝ) := by ring
            _ ≤ (Real.sqrt c / 12) ^ 2 * (N : ℝ) :=
                mul_le_mul_of_nonneg_right hε_sq hNreal.le
            _ = ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hNreal.le]
        rw [hstep1]
        calc ((Q : ℝ) * (h : ℝ)) ^ 2 * (27 * ε ^ 2 * ((N : ℝ) * Real.sqrt (N : ℝ) / ((h : ℝ) * Real.log (N : ℝ))))
            ≤ ((Q : ℝ) * (h : ℝ)) ^ 2 * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
          _ = ((Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ))) ^ 2 := (mul_pow _ _ 2).symm
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt _ ≤ Real.sqrt (((Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hinside
        _ = (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) :=
            Real.sqrt_sq (by positivity)
    calc ∑ j ∈ Finset.range Q,
            (‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) * ‖EM ((r : ℂ) * ζ ^ j)‖
        ≤ Real.sqrt (∑ j ∈ Finset.range Q, (‖(1 : ℂ) - (r : ℂ) * ζ ^ j‖ * ‖fejerPoly h (ζ ^ j)‖ ^ 2) ^ 2) *
          Real.sqrt (∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ^ 2) := hcs
      _ ≤ Real.sqrt (9 * (Q : ℝ) * (h : ℝ)) *
          Real.sqrt ((Q : ℝ) * ((3 * ε ^ 2 / Real.log (N : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)))) :=
          mul_le_mul (Real.sqrt_le_sqrt hfac1) (Real.sqrt_le_sqrt hfac2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := hprod_sqrt
  -- Term 3 bound
  have hTerm3 :
      (1 / (h : ℝ)) * (∑ j ∈ Finset.range Q, ‖fejerPoly h (ζ ^ j)‖ ^ 2) <
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
    rw [sum_fejer_sq_roots Q h hQpos (by omega)]
    have hcancel : (1 / (h : ℝ)) * ((Q : ℝ) * (h : ℝ)) = (Q : ℝ) := by
      field_simp [hh_pos.ne']
    rw [hcancel]
    have h1lt : 1 < (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
      rw [hsqrtN]
      have hh2r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge2
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      have hsc2 : 2 ≤ (Real.sqrt c / 12) * (K : ℝ) := by linarith
      have hscK2 : 2 ≤ (Real.sqrt c / 12) * (K : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hK1 (by positivity : 0 ≤ (Real.sqrt c / 12) * (K : ℝ))
        linarith [show (Real.sqrt c / 12) * (K : ℝ) * (K : ℝ) = (Real.sqrt c / 12) * (K : ℝ) ^ 2 by ring]
      have hprod := mul_le_mul hh2r hscK2 (by norm_num) (by linarith)
      linarith
    have := mul_lt_mul_of_pos_left h1lt hQreal
    linarith
  have hcomb :
      (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 4) * Real.sqrt (N : ℝ)) <
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) +
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) +
        (Q : ℝ) * (h : ℝ) * ((Real.sqrt c / 12) * Real.sqrt (N : ℝ)) := by
    linarith
  linarith

end Conjectures.Goldbach.ErdosFuchs1956Aux

theorem Conjectures.Goldbach.ErdosFuchs1956AdditiveRepresentationOscillation : (letI := Classical.propDecidable;
∀ A : Set ℕ, ∀ c : ℝ, c > 0 →
  ∃ ε : ℝ, ε > 0 ∧ ∀ M : ℕ, ∃ N : ℕ, N ≥ M ∧ N ≥ 2 ∧
    |(((((Finset.Icc 0 N) ×ˢ (Finset.Icc 0 N)).filter
        (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)).card : ℝ)
      - c * (N : ℝ))| ≥ ε * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ))) := by
  intro A c hc
  rcases @Conjectures.Goldbach.ErdosFuchs1956Aux.erdos_fuchs_main A
      (fun x => Classical.propDecidable (x ∈ A)) c hc with ⟨ε, hε, hM⟩
  refine ⟨ε, hε, fun M => ?_⟩
  rcases hM M with ⟨N, hNM, hN2, hge⟩
  refine ⟨N, hNM, hN2, ?_⟩
  have hfilt :
      ∀ (d1 d2 : DecidablePred (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)),
        (@Finset.filter _ _ d1 (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).card =
        (@Finset.filter _ _ d2 (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).card := by
    intro d1 d2; congr 1; ext ab; simp only [Finset.mem_filter]
  refine le_trans hge (le_of_eq ?_)
  apply congrArg abs
  apply congrArg (fun x : ℝ => x - c * (N : ℝ))
  apply congrArg (fun n : ℕ => (n : ℝ))
  exact hfilt _ _
