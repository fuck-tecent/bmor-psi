import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Conjectures.Goldbach.R32ErdosFuchsAux

private lemma one_sub_mul_le_pow_aux {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc 1 - ((k + 1 : ℕ) : ℝ) * x
        = 1 - (k : ℝ) * x - x := by push_cast; ring
      _ ≤ (1 - (k : ℝ) * x) * (1 - x) := by nlinarith [mul_nonneg hk0 (sq_nonneg x)]
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (k + 1) := by ring

private lemma one_add_mul_le_pow_aux {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 + x := by linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc 1 + ((k + 1 : ℕ) : ℝ) * x
        = 1 + (k : ℝ) * x + x := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * x) * (1 + x) := by nlinarith [mul_nonneg hk0 (sq_nonneg x)]
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 + x) ^ (k + 1) := by ring

private lemma sum_inv_sq_le_two_sub (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    have hsum :
        ∑ i ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / ((i : ℝ) ^ 2) =
          (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / ((i : ℝ) ^ 2)) +
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hdisj : k + 1 ∉ Finset.Icc 1 k := by simp
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert hdisj, add_comm]
    rw [hsum]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hstep :
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      have hsub :
          1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        field_simp
        push_cast
        ring
      rw [hsub]
      apply one_div_le_one_div_of_le (mul_pos hkpos hk1pos)
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    linarith

private lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, u i * v i ≤
      Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, u i * v i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hu i hi) (hv i hi))
  have h2 : 0 ≤ ∑ i ∈ s, u i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  rw [← Real.sqrt_mul h2]
  rw [← Real.sqrt_sq h1]
  exact Real.sqrt_le_sqrt hcs

private lemma abel_summation_log (M : ℕ) (hM : 2 ≤ M) (z : ℂ) :
    (1 - z) * (∑ n ∈ Finset.Icc 1 M, (Real.log (n : ℝ) : ℂ) * z ^ n) =
      (∑ n ∈ Finset.Icc 2 M,
        (((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * z ^ n) -
      (Real.log (M : ℝ) : ℂ) * z ^ (M + 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    have h22 : Finset.Icc 2 2 = {2} := by decide
    rw [h12, h22]
    simp
    ring
  | succ k hk ih =>
    have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : k + 1 ∉ Finset.Icc 1 k := by simp
    have hn2 : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [h1, Finset.sum_insert hn1, mul_add, ih, h2, Finset.sum_insert hn2]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    push_cast
    ring

private lemma root_unity_orthog (Q : ℕ) (hQ : 0 < Q) (m n : ℕ) (hm : m < Q) (hn : n < Q) :
    ∑ j ∈ Finset.range Q,
      Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j =
        if m = n then (Q : ℂ) else 0 := by
  set w : ℂ := Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ)))
  by_cases hmn : m = n
  · subst hmn
    simp [w]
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
        apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact_mod_cast Real.pi_ne_zero
        · exact Complex.I_ne_zero
      have hrat :
          (((m : ℤ) - (n : ℤ)) : ℂ) / (Q : ℂ) = (k : ℂ) := by
        have h1 : (((m : ℤ) - (n : ℤ)) : ℂ) / (Q : ℂ) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (((m : ℤ) - (n : ℤ)) : ℂ) / (Q : ℂ) * (2 * Real.pi * Complex.I)
              = (((m : ℤ) - (n : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        exact mul_right_cancel₀ h2pi h1
      have hceq : (((m : ℤ) - (n : ℤ)) : ℂ) = (k : ℂ) * (Q : ℂ) := by
        exact (div_eq_iff hQne).mp hrat
      have hzeq : (m : ℤ) - (n : ℤ) = k * (Q : ℤ) := by
        exact_mod_cast hceq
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
      rw [← Complex.exp_nat_mul]]
    rw [← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmul_zeta : ∀ j m n : ℕ,
      ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n)) =
        Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j := by
    intro j m n
    rw [hconj_pow (j * n)]
    rw [show ζ ^ (j * m) = Complex.exp (((j * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ))) by
      rw [← Complex.exp_nat_mul]]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    intro z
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
          apply Finset.sum_congr rfl
          intro j _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          rw [map_mul]
          ring
      _ = ∑ m ∈ Finset.range Q, ∑ j ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
            (g m * starRingEnd ℂ (g n)) * (ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n))) := by
          rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
            (g m * starRingEnd ℂ (g n)) * (ζ ^ (j * m) * starRingEnd ℂ (ζ ^ (j * n))) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
            (g m * starRingEnd ℂ (g n)) *
              ∑ j ∈ Finset.range Q,
                Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [hmul_zeta]
  rw [hstep1]
  have hstep2 :
      ∑ m ∈ Finset.range Q, ∑ n ∈ Finset.range Q,
        (g m * starRingEnd ℂ (g n)) *
          ∑ j ∈ Finset.range Q,
            Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j =
      ∑ m ∈ Finset.range Q, (g m * starRingEnd ℂ (g m)) * (Q : ℂ) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m < Q := Finset.mem_range.mp hm
    calc ∑ n ∈ Finset.range Q,
          (g m * starRingEnd ℂ (g n)) *
            ∑ j ∈ Finset.range Q,
              Complex.exp (((m : ℤ) - (n : ℤ)) * (2 * Real.pi * Complex.I / (Q : ℂ))) ^ j
        = ∑ n ∈ Finset.range Q,
            if m = n then (g m * starRingEnd ℂ (g n)) * (Q : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn' : n < Q := Finset.mem_range.mp hn
          rw [root_unity_orthog Q hQ m n hm' hn']
          split_ifs <;> ring
      _ = (g m * starRingEnd ℂ (g m)) * (Q : ℂ) := by
          simp [hm]
  rw [hstep2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

private lemma norm_zeta_pow (Q : ℕ) (_hQ : 0 < Q) (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ k‖ = 1 := by
  rw [← Complex.exp_nat_mul]
  have harg :
      (k : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) =
        (((k : ℝ) * (2 * Real.pi) / (Q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma inv_one_sub_roots_bound (Q : ℕ) (hQ : 0 < Q) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hrQ : r ^ Q ≤ 1 / 2) :
    ∑ j ∈ Finset.range Q,
      ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j‖⁻¹ ^ 2 ≤
        (Q : ℝ) * (3 / (1 - r ^ 2)) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hζQ : ζ ^ Q = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (Q : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hQne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hgeom : ∀ j : ℕ,
      ∑ n ∈ Finset.range Q, (r : ℂ) ^ n * ζ ^ (j * n) =
        (1 - (r : ℂ) ^ Q) / (1 - (r : ℂ) * ζ ^ j) := by
    intro j
    have hrewrite :
        ∑ n ∈ Finset.range Q, (r : ℂ) ^ n * ζ ^ (j * n) =
          ∑ n ∈ Finset.range Q, ((r : ℂ) * ζ ^ j) ^ n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [mul_pow, pow_mul]
    rw [hrewrite]
    have hne : (r : ℂ) * ζ ^ j ≠ 1 := by
      intro heq
      have hnorm := congrArg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_zeta_pow Q hQ j,
        mul_one, norm_one] at hnorm
      linarith
    rw [geom_sum_eq hne]
    have hpow : ((r : ℂ) * ζ ^ j) ^ Q = (r : ℂ) ^ Q := by
      rw [mul_pow, ← pow_mul, mul_comm j Q, pow_mul, hζQ, one_pow, mul_one]
    rw [hpow]
    have h1ne : (r : ℂ) * ζ ^ j - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2ne : 1 - (r : ℂ) * ζ ^ j ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h1ne, h2ne]
    ring
  have hparseval := parseval_roots_of_unity Q hQ (fun n => (r : ℂ) ^ n)
  have h1rQ_pos : 0 < 1 - r ^ Q := by linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hlhs :
      ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range Q, (r : ℂ) ^ n * ζ ^ (j * n)‖ ^ 2 =
        (1 - r ^ Q) ^ 2 *
          ∑ j ∈ Finset.range Q, ‖1 - (r : ℂ) * ζ ^ j‖⁻¹ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hgeom j, norm_div]
    have hnum : ‖(1 : ℂ) - (r : ℂ) ^ Q‖ = 1 - r ^ Q := by
      rw [show (1 : ℂ) - (r : ℂ) ^ Q = ((1 - r ^ Q : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_of_nonneg h1rQ_pos.le]
    rw [hnum, div_eq_mul_inv, mul_pow]
  have hrhs :
      ∑ n ∈ Finset.range Q, ‖(r : ℂ) ^ n‖ ^ 2 = (1 - r ^ (2 * Q)) / (1 - r ^ 2) := by
    have hterm : ∑ n ∈ Finset.range Q, ‖(r : ℂ) ^ n‖ ^ 2 = ∑ n ∈ Finset.range Q, (r ^ 2) ^ n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← pow_mul, mul_comm n 2, pow_mul]
    rw [hterm, geom_sum_eq (by nlinarith : r ^ 2 ≠ 1)]
    have hpow : (r ^ 2) ^ Q = r ^ (2 * Q) := by rw [← pow_mul]
    rw [hpow]
    field_simp [show r ^ 2 - 1 ≠ 0 by nlinarith, show 1 - r ^ 2 ≠ 0 by nlinarith]
    ring
  rw [hlhs, hrhs] at hparseval
  have hfactor : 1 - r ^ (2 * Q) = (1 - r ^ Q) * (1 + r ^ Q) := by
    have : r ^ (2 * Q) = (r ^ Q) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this]; ring
  have hexact :
      ∑ j ∈ Finset.range Q, ‖1 - (r : ℂ) * ζ ^ j‖⁻¹ ^ 2 =
        (Q : ℝ) * ((1 + r ^ Q) / ((1 - r ^ Q) * (1 - r ^ 2))) := by
    have hsqpos : (1 - r ^ Q) ^ 2 ≠ 0 := pow_ne_zero 2 h1rQ_pos.ne'
    have h1 :
        ∑ j ∈ Finset.range Q, ‖1 - (r : ℂ) * ζ ^ j‖⁻¹ ^ 2 =
          ((Q : ℝ) * ((1 - r ^ (2 * Q)) / (1 - r ^ 2))) / (1 - r ^ Q) ^ 2 :=
      eq_div_of_mul_eq hsqpos (by linarith)
    rw [h1, hfactor]
    field_simp [h1rQ_pos.ne', h1r2_pos.ne']
  rw [hexact]
  have hratio : (1 + r ^ Q) / (1 - r ^ Q) ≤ 3 := by
    rw [div_le_iff₀ h1rQ_pos]
    linarith
  have hQnn : (0 : ℝ) ≤ (Q : ℝ) := by positivity
  calc (Q : ℝ) * ((1 + r ^ Q) / ((1 - r ^ Q) * (1 - r ^ 2)))
      = (Q : ℝ) * (((1 + r ^ Q) / (1 - r ^ Q)) / (1 - r ^ 2)) := by rw [div_div]
    _ ≤ (Q : ℝ) * (3 / (1 - r ^ 2)) := by
        gcongr

private lemma sum_sq_eq_sum_rTilde {R : Type*} [CommRing R]
    (S : Finset ℕ) (M : ℕ) (hS : ∀ a ∈ S, a ≤ M) (z : R) :
    (∑ a ∈ S, z ^ a) ^ 2 =
      ∑ n ∈ Finset.Icc 0 (2 * M),
        (((S ×ˢ S).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : R) * z ^ n := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ S ×ˢ S, x.1 + x.2 ∈ Finset.Icc 0 (2 * M) := by
    intro x hx
    rw [Finset.mem_product] at hx
    rw [Finset.mem_Icc]
    have h1 := hS x.1 hx.1
    have h2 := hS x.2 hx.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro n _
  calc ∑ x ∈ (S ×ˢ S).filter (fun x : ℕ × ℕ => x.1 + x.2 = n), z ^ x.1 * z ^ x.2
      = ∑ x ∈ (S ×ˢ S).filter (fun x : ℕ × ℕ => x.1 + x.2 = n), z ^ n := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [← pow_add, hx.2]
    _ = (((S ×ˢ S).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : R) * z ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma exists_large_M (K : ℕ) (r c C : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ M : ℕ, K ≤ M ∧ 2 ≤ M ∧
      r ^ (2 * (M + 1)) ≤ 1 / 4 ∧
      (M : ℝ) * (2 * c * (M : ℝ) + C) * r ^ M ≤ 1 ∧
      (M : ℝ) ^ 2 * r ^ (2 * M) ≤ 1 := by
  set δ : ℝ := (1 - r) / r
  have hδ : 0 < δ := div_pos (by linarith) hr0
  have h1δ : 1 + δ = r⁻¹ := by
    simp only [δ]
    field_simp [hr0.ne']
    ring
  set m : ℕ := max (K + 1) (Nat.ceil ((9 + 3 * (6 * c + C)) / δ ^ 3) + 1)
  have hm1 : 1 ≤ m := by omega
  have hmK : K + 1 ≤ m := le_max_left _ _
  have hm_real : (9 + 3 * (6 * c + C)) / δ ^ 3 ≤ (m : ℝ) := by
    have hle : (Nat.ceil ((9 + 3 * (6 * c + C)) / δ ^ 3) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _))
    exact le_trans (Nat.le_ceil _) hle
  have hm_mul : 9 + 3 * (6 * c + C) ≤ (m : ℝ) * δ ^ 3 := by
    exact (div_le_iff₀ (pow_pos hδ 3)).mp hm_real
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpow_le : r ^ (3 * m) ≤ 1 / ((m : ℝ) ^ 3 * δ ^ 3) := by
    have hbern : (m : ℝ) * δ ≤ (1 + δ) ^ m := by
      have := one_add_mul_le_pow_aux hδ.le m
      linarith
    have hcube : (m : ℝ) ^ 3 * δ ^ 3 ≤ (1 + δ) ^ (3 * m) := by
      calc (m : ℝ) ^ 3 * δ ^ 3 = ((m : ℝ) * δ) ^ 3 := by ring
        _ ≤ ((1 + δ) ^ m) ^ 3 := pow_le_pow_left₀ (by positivity) hbern 3
        _ = (1 + δ) ^ (3 * m) := by rw [← pow_mul, mul_comm]
    have hrpow : r ^ (3 * m) = ((1 + δ) ^ (3 * m))⁻¹ := by
      rw [h1δ, inv_pow, inv_inv]
    rw [hrpow, one_div]
    exact inv_anti₀ (by positivity) hcube
  refine ⟨3 * m, by omega, by omega, ?_, ?_, ?_⟩
  · have hmono : r ^ (2 * (3 * m + 1)) ≤ r ^ (3 * m) :=
      pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have h4 : (4 : ℝ) ≤ (m : ℝ) ^ 3 * δ ^ 3 := by
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
        calc (m : ℝ) = (m : ℝ) * 1 * 1 := by ring
          _ ≤ (m : ℝ) * (m : ℝ) * (m : ℝ) := by gcongr
          _ = (m : ℝ) ^ 3 := by ring
      nlinarith [pow_pos hδ 3]
    calc r ^ (2 * (3 * m + 1))
        ≤ r ^ (3 * m) := hmono
      _ ≤ 1 / ((m : ℝ) ^ 3 * δ ^ 3) := hpow_le
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  · have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hcoeff : ((3 * m : ℕ) : ℝ) * (2 * c * ((3 * m : ℕ) : ℝ) + C) ≤
        3 * (6 * c + C) * (m : ℝ) ^ 2 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hm_le_sq hC]
    calc ((3 * m : ℕ) : ℝ) * (2 * c * ((3 * m : ℕ) : ℝ) + C) * r ^ (3 * m)
        ≤ (3 * (6 * c + C) * (m : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 3 * δ ^ 3)) := by
          apply mul_le_mul hcoeff hpow_le (by positivity) (by positivity)
      _ = (3 * (6 * c + C)) / ((m : ℝ) * δ ^ 3) := by
          field_simp [hmpos.ne', hδ.ne']
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
  · have hmono : r ^ (2 * (3 * m)) ≤ r ^ (3 * m) :=
      pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    calc ((3 * m : ℕ) : ℝ) ^ 2 * r ^ (2 * (3 * m))
        ≤ ((3 * m : ℕ) : ℝ) ^ 2 * (1 / ((m : ℝ) ^ 3 * δ ^ 3)) := by
          gcongr
          exact le_trans hmono hpow_le
      _ = 9 / ((m : ℝ) * δ ^ 3) := by
          push_cast
          field_simp [hmpos.ne', hδ.ne']
          ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith

private lemma sum_L_bound (M Q : ℕ) (hM2 : 2 ≤ M) (hQM : M + 1 < Q) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hrQ : r ^ Q ≤ 1 / 2) (hlog_M : (M : ℝ) ^ 2 * r ^ (2 * M) ≤ 1) :
    ∑ j ∈ Finset.range Q,
      ‖∑ n ∈ Finset.Icc 1 M,
        (Real.log (n : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j) ^ n‖ ≤
      (Q : ℝ) * (3 / Real.sqrt (1 - r ^ 2)) := by
  have hQpos : 0 < Q := by omega
  have hQreal : (0 : ℝ) < (Q : ℝ) := by positivity
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  let LM : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 M, (Real.log (n : ℝ) : ℂ) * z ^ n
  let gL : ℕ → ℂ := fun n =>
    if 2 ≤ n ∧ n ≤ M then
      (((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (r : ℂ) ^ n
    else if n = M + 1 then
      -(Real.log (M : ℝ) : ℂ) * (r : ℂ) ^ (M + 1)
    else 0
  have hL_eq : ∀ j : ℕ,
      (1 - (r : ℂ) * ζ ^ j) * LM ((r : ℂ) * ζ ^ j) =
        ∑ n ∈ Finset.range Q, gL n * ζ ^ (j * n) := by
    intro j
    rw [abel_summation_log M hM2 ((r : ℂ) * ζ ^ j)]
    have hsub : insert (M + 1) (Finset.Icc 2 M) ⊆ Finset.range Q := by
      intro n hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hnot : M + 1 ∉ Finset.Icc 2 M := by simp
      rw [Finset.sum_insert hnot]
      have hM1_term :
          gL (M + 1) * ζ ^ (j * (M + 1)) =
            -(Real.log (M : ℝ) : ℂ) * ((r : ℂ) * ζ ^ j) ^ (M + 1) := by
        have hcond : ¬ (2 ≤ M + 1 ∧ M + 1 ≤ M) := by omega
        simp only [gL, hcond, ↓reduceIte]
        rw [mul_pow, pow_mul]
        ring
      rw [hM1_term, sub_eq_add_neg, add_comm]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_Icc] at hn
        simp only [gL, hn, and_self, ↓reduceIte]
        rw [mul_pow, pow_mul]
        ring
    · intro n _ hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      have h1 : ¬ (2 ≤ n ∧ n ≤ M) := fun h => hn (Or.inr h)
      have h2 : n ≠ M + 1 := fun h => hn (Or.inl h)
      simp [gL, h1, h2]
  have hL2 :
      ∑ j ∈ Finset.range Q,
        (‖1 - (r : ℂ) * ζ ^ j‖ * ‖LM ((r : ℂ) * ζ ^ j)‖) ^ 2 ≤ (Q : ℝ) * 3 := by
    have hpar := parseval_roots_of_unity Q hQpos gL
    have hrewrite :
        ∑ j ∈ Finset.range Q,
          (‖1 - (r : ℂ) * ζ ^ j‖ * ‖LM ((r : ℂ) * ζ ^ j)‖) ^ 2 =
          (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖gL n‖ ^ 2 := by
      calc ∑ j ∈ Finset.range Q, (‖1 - (r : ℂ) * ζ ^ j‖ * ‖LM ((r : ℂ) * ζ ^ j)‖) ^ 2
          = ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range Q, gL n * ζ ^ (j * n)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← norm_mul, hL_eq j]
        _ = (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖gL n‖ ^ 2 := hpar
    rw [hrewrite]
    apply mul_le_mul_of_nonneg_left _ hQreal.le
    have hsub : insert (M + 1) (Finset.Icc 2 M) ⊆ Finset.range Q := by
      intro n hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hnot : M + 1 ∉ Finset.Icc 2 M := by simp
      rw [Finset.sum_insert hnot]
      have hM1_norm : ‖gL (M + 1)‖ ^ 2 ≤ 1 := by
        have hcond : ¬ (2 ≤ M + 1 ∧ M + 1 ≤ M) := by omega
        simp only [gL, hcond, ↓reduceIte]
        rw [norm_mul, norm_neg, Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, mul_pow, Real.norm_eq_abs, sq_abs]
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hlog_nn : 0 ≤ Real.log (M : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
        have hlog_le_M : Real.log (M : ℝ) ≤ (M : ℝ) := by
          have := Real.log_le_sub_one_of_pos hMpos
          linarith
        have hsq_le : Real.log (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le_M 2
        have hrpow : (r ^ (M + 1)) ^ 2 ≤ r ^ (2 * M) := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
        calc Real.log (M : ℝ) ^ 2 * (r ^ (M + 1)) ^ 2
            ≤ (M : ℝ) ^ 2 * r ^ (2 * M) :=
              mul_le_mul hsq_le hrpow (by positivity) (by positivity)
          _ ≤ 1 := hlog_M
      have hmid_norm : ∑ n ∈ Finset.Icc 2 M, ‖gL n‖ ^ 2 ≤ 2 := by
        have hterm : ∀ n ∈ Finset.Icc 2 M,
            ‖gL n‖ ^ 2 ≤ (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          simp only [gL, hn, and_self, ↓reduceIte]
          rw [norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, mul_pow, Real.norm_eq_abs, sq_abs]
          have hn1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlog_diff_nn : 0 ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
            have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
            linarith [Real.log_le_log hn1pos hle]
          have hlog_diff_le :
              Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
            rw [← Real.log_div hnpos.ne' hn1pos.ne']
            have hle := Real.log_le_sub_one_of_pos (div_pos hnpos hn1pos)
            have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
              have : n = (n - 1) + 1 := by omega
              exact_mod_cast this
            have heq : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
              rw [hcast]
              field_simp [hn1pos.ne']
              ring
            linarith
          have hsq_le :
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) ^ 2 ≤
                (1 / ((n - 1 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_diff_nn hlog_diff_le 2
          have hrle1 : (r ^ n) ^ 2 ≤ 1 := by
            have h1 : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
            have h0 : 0 ≤ r ^ n := by positivity
            nlinarith
          calc (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) ^ 2 * (r ^ n) ^ 2
              ≤ (1 / ((n - 1 : ℕ) : ℝ)) ^ 2 * 1 :=
                mul_le_mul hsq_le hrle1 (by positivity) (by positivity)
            _ = 1 / ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
        have hsum1 :
            ∑ n ∈ Finset.Icc 2 M, ‖gL n‖ ^ 2 ≤
              ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
        have hshift :
            ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) =
              ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_Icc] at hn ⊢
            omega
          · intro n1 hn1 n2 hn2 h
            rw [Finset.mem_Icc] at hn1 hn2
            omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n _
            rfl
        have hinv := sum_inv_sq_le_two_sub (M - 1) (by omega)
        have hposm : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
        have : 1 / ((M - 1 : ℕ) : ℝ) > 0 := by positivity
        linarith
      linarith
    · intro n _ hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      have h1 : ¬ (2 ≤ n ∧ n ≤ M) := fun h => hn (Or.inr h)
      have h2 : n ≠ M + 1 := fun h => hn (Or.inl h)
      simp [gL, h1, h2]
  have hinv_bound := inv_one_sub_roots_bound Q hQpos r hr0 hr1 hrQ
  have hcs := cauchy_schwarz_finset (Finset.range Q)
    (fun j => ‖1 - (r : ℂ) * ζ ^ j‖ * ‖LM ((r : ℂ) * ζ ^ j)‖)
    (fun j => ‖1 - (r : ℂ) * ζ ^ j‖⁻¹)
    (fun j _ => by positivity)
    (fun j _ => by positivity)
  have hcancel :
      ∑ j ∈ Finset.range Q,
        (‖1 - (r : ℂ) * ζ ^ j‖ * ‖LM ((r : ℂ) * ζ ^ j)‖) * ‖1 - (r : ℂ) * ζ ^ j‖⁻¹ =
        ∑ j ∈ Finset.range Q, ‖LM ((r : ℂ) * ζ ^ j)‖ := by
    apply Finset.sum_congr rfl
    intro j _
    have hne : ‖1 - (r : ℂ) * ζ ^ j‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro heq
      have h1 : (r : ℂ) * ζ ^ j = 1 := (sub_eq_zero.mp heq).symm
      have hnorm := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_zeta_pow Q hQpos j,
        mul_one, norm_one] at hnorm
      linarith
    field_simp [hne]
  rw [hcancel] at hcs
  calc ∑ j ∈ Finset.range Q, ‖LM ((r : ℂ) * ζ ^ j)‖
      ≤ Real.sqrt (∑ j ∈ Finset.range Q, (‖1 - (r : ℂ) * ζ ^ j‖ * ‖LM ((r : ℂ) * ζ ^ j)‖) ^ 2) *
          Real.sqrt (∑ j ∈ Finset.range Q, ‖1 - (r : ℂ) * ζ ^ j‖⁻¹ ^ 2) := hcs
    _ ≤ Real.sqrt ((Q : ℝ) * 3) * Real.sqrt ((Q : ℝ) * (3 / (1 - r ^ 2))) := by
        gcongr
    _ = (Q : ℝ) * (3 / Real.sqrt (1 - r ^ 2)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsqeq : (Q : ℝ) * 3 * ((Q : ℝ) * (3 / (1 - r ^ 2))) =
            ((Q : ℝ) * (3 / Real.sqrt (1 - r ^ 2))) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt h1r2.le]
          ring
        rw [hsqeq, Real.sqrt_sq (by positivity)]

private lemma sum_E_bound (M Q : ℕ) (hQM : M < Q) (r c C : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (_hC : 0 ≤ C) (rA : ℕ → ℕ)
    (hbound : ∀ n : ℕ, 1 ≤ n → |((rA n : ℕ) : ℝ) - c * Real.log (n : ℝ)| ≤ C) :
    ∑ j ∈ Finset.range Q,
      ‖(rA 0 : ℂ) + ∑ n ∈ Finset.Icc 1 M,
        (((rA n : ℝ) - c * Real.log (n : ℝ)) : ℂ) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j) ^ n‖ ≤
      (Q : ℝ) * (Real.sqrt ((rA 0 : ℝ) ^ 2 + C ^ 2) / Real.sqrt (1 - r ^ 2)) := by
  have hQpos : 0 < Q := by omega
  have hQreal : (0 : ℝ) < (Q : ℝ) := by positivity
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  let EM : ℂ → ℂ := fun z =>
    (rA 0 : ℂ) + ∑ n ∈ Finset.Icc 1 M, (((rA n : ℝ) - c * Real.log (n : ℝ)) : ℂ) * z ^ n
  let gE : ℕ → ℂ := fun n =>
    if n = 0 then (rA 0 : ℂ)
    else if n ≤ M then (((rA n : ℝ) - c * Real.log (n : ℝ)) : ℂ) * (r : ℂ) ^ n
    else 0
  have hE_eq : ∀ j : ℕ,
      EM ((r : ℂ) * ζ ^ j) = ∑ n ∈ Finset.range Q, gE n * ζ ^ (j * n) := by
    intro j
    have hsub : insert 0 (Finset.Icc 1 M) ⊆ Finset.range Q := by
      intro n hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hnot : 0 ∉ Finset.Icc 1 M := by simp
      rw [Finset.sum_insert hnot]
      simp only [EM, gE, ↓reduceIte, mul_zero, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, hn.2]
      rw [mul_pow, pow_mul]
      ring
    · intro n _ hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      have h0 : n ≠ 0 := fun h => hn (Or.inl h)
      have hM : ¬ (n ≤ M) := fun h => hn (Or.inr ⟨by omega, h⟩)
      simp [gE, h0, hM]
  have hE2 :
      ∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ^ 2 ≤
        (Q : ℝ) * (((rA 0 : ℝ) ^ 2 + C ^ 2) / (1 - r ^ 2)) := by
    have hpar := parseval_roots_of_unity Q hQpos gE
    have h1 :
        ∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ^ 2 =
          (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖gE n‖ ^ 2 := by
      calc ∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ^ 2
          = ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range Q, gE n * ζ ^ (j * n)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hE_eq j]
        _ = (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖gE n‖ ^ 2 := hpar
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hQreal.le
    have hsub : insert 0 (Finset.Icc 1 M) ⊆ Finset.range Q := by
      intro n hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hnot : 0 ∉ Finset.Icc 1 M := by simp
      rw [Finset.sum_insert hnot]
      have h0norm : ‖gE 0‖ ^ 2 = (rA 0 : ℝ) ^ 2 := by
        simp [gE]
      have hmid_le :
          ∑ n ∈ Finset.Icc 1 M, ‖gE n‖ ^ 2 ≤ C ^ 2 * (1 / (1 - r ^ 2)) := by
        have hterm : ∀ n ∈ Finset.Icc 1 M, ‖gE n‖ ^ 2 ≤ C ^ 2 * (r ^ 2) ^ n := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          have hn0 : n ≠ 0 := by omega
          simp only [gE, hn0, ↓reduceIte, hn.2]
          rw [show (((rA n : ℝ) : ℂ) - (c : ℂ) * (Real.log (n : ℝ) : ℂ)) =
            ((((rA n : ℝ) - c * Real.log (n : ℝ)) : ℝ) : ℂ) by push_cast; ring]
          rw [norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, mul_pow, Real.norm_eq_abs]
          have h1 : |(rA n : ℝ) - c * Real.log (n : ℝ)| ^ 2 ≤ C ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hbound n hn.1) 2
          have h2 : (r ^ n) ^ 2 = (r ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hsum1 := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at hsum1
        have hsub_range : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
          intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        have hgeom_le : ∑ n ∈ Finset.Icc 1 M, (r ^ 2) ^ n ≤ 1 / (1 - r ^ 2) := by
          calc ∑ n ∈ Finset.Icc 1 M, (r ^ 2) ^ n
              ≤ ∑ n ∈ Finset.range (M + 1), (r ^ 2) ^ n :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
            _ = ((r ^ 2) ^ (M + 1) - 1) / (r ^ 2 - 1) :=
                geom_sum_eq (by nlinarith : r ^ 2 ≠ 1) (M + 1)
            _ = (1 - (r ^ 2) ^ (M + 1)) / (1 - r ^ 2) := by
                field_simp [show r ^ 2 - 1 ≠ 0 by nlinarith, show 1 - r ^ 2 ≠ 0 by nlinarith]
                ring
            _ ≤ 1 / (1 - r ^ 2) := by
                apply div_le_div_of_nonneg_right _ h1r2.le
                have : 0 ≤ (r ^ 2) ^ (M + 1) := by positivity
                linarith
        exact le_trans hsum1 (mul_le_mul_of_nonneg_left hgeom_le (by positivity))
      rw [h0norm]
      have hrA0_le : (rA 0 : ℝ) ^ 2 ≤ (rA 0 : ℝ) ^ 2 / (1 - r ^ 2) := by
        rw [le_div_iff₀ h1r2]
        nlinarith
      calc (rA 0 : ℝ) ^ 2 + ∑ n ∈ Finset.Icc 1 M, ‖gE n‖ ^ 2
          ≤ (rA 0 : ℝ) ^ 2 / (1 - r ^ 2) + C ^ 2 * (1 / (1 - r ^ 2)) := by linarith
        _ = ((rA 0 : ℝ) ^ 2 + C ^ 2) / (1 - r ^ 2) := by ring
    · intro n _ hn
      rw [Finset.mem_insert, Finset.mem_Icc] at hn
      have h0 : n ≠ 0 := fun h => hn (Or.inl h)
      have hM : ¬ (n ≤ M) := fun h => hn (Or.inr ⟨by omega, h⟩)
      simp [gE, h0, hM]
  have hcs := cauchy_schwarz_finset (Finset.range Q)
    (fun j => ‖EM ((r : ℂ) * ζ ^ j)‖)
    (fun _ => (1 : ℝ))
    (fun j _ => norm_nonneg _)
    (fun _ _ => zero_le_one)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
  calc ∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖
      ≤ Real.sqrt (∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ^ 2) * Real.sqrt (Q : ℝ) := hcs
    _ ≤ Real.sqrt ((Q : ℝ) * (((rA 0 : ℝ) ^ 2 + C ^ 2) / (1 - r ^ 2))) * Real.sqrt (Q : ℝ) := by
        gcongr
    _ = (Q : ℝ) * (Real.sqrt ((rA 0 : ℝ) ^ 2 + C ^ 2) / Real.sqrt (1 - r ^ 2)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsqeq :
            (Q : ℝ) * (((rA 0 : ℝ) ^ 2 + C ^ 2) / (1 - r ^ 2)) * (Q : ℝ) =
              ((Q : ℝ) * (Real.sqrt ((rA 0 : ℝ) ^ 2 + C ^ 2) / Real.sqrt (1 - r ^ 2))) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h1r2.le]
          ring
        rw [hsqeq, Real.sqrt_sq (by positivity)]

private lemma sum_T_bound (M Q : ℕ) (hQpos : 0 < Q) (r c C : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hC : 0 ≤ C)
    (htail_M : (M : ℝ) * (2 * c * (M : ℝ) + C) * r ^ M ≤ 1)
    (rA rTilde : ℕ → ℕ) (hrTilde_le : ∀ n : ℕ, rTilde n ≤ rA n)
    (hbound : ∀ n : ℕ, 1 ≤ n → |((rA n : ℕ) : ℝ) - c * Real.log (n : ℝ)| ≤ C) :
    ∑ j ∈ Finset.range Q,
      ‖∑ n ∈ Finset.Icc (M + 1) (2 * M),
        (rTilde n : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ)) ^ j) ^ n‖ ≤
      (Q : ℝ) * (1 / Real.sqrt (1 - r ^ 2)) := by
  have hQreal : (0 : ℝ) < (Q : ℝ) := by positivity
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  have hT_pt : ∀ j : ℕ,
      ‖∑ n ∈ Finset.Icc (M + 1) (2 * M), (rTilde n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖ ≤ 1 := by
    intro j
    calc ‖∑ n ∈ Finset.Icc (M + 1) (2 * M), (rTilde n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖
        ≤ ∑ n ∈ Finset.Icc (M + 1) (2 * M), ‖(rTilde n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (M + 1) (2 * M), (2 * c * (M : ℝ) + C) * r ^ M := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Icc] at hn
          rw [norm_mul, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, norm_zeta_pow Q hQpos j, mul_one]
          have hn1 : 1 ≤ n := by omega
          have hrT_le : (rTilde n : ℝ) ≤ (rA n : ℝ) := by exact_mod_cast hrTilde_le n
          have hrA_le : (rA n : ℝ) ≤ c * Real.log (n : ℝ) + C := by
            have := (abs_le.mp (hbound n hn1)).2
            linarith
          have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
            have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have := Real.log_le_sub_one_of_pos hnpos
            linarith
          have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn.2
          have hcoeff : (rTilde n : ℝ) ≤ 2 * c * (M : ℝ) + C := by nlinarith
          have hpow : r ^ n ≤ r ^ M := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
          exact mul_le_mul hcoeff hpow (by positivity) (by positivity)
      _ = (M : ℝ) * (2 * c * (M : ℝ) + C) * r ^ M := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * M + 1 - (M + 1) = M by omega,
            nsmul_eq_mul]
          ring
      _ ≤ 1 := htail_M
  have h1_le : (1 : ℝ) ≤ 1 / Real.sqrt (1 - r ^ 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h1r2), one_mul]
    have : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
    simpa using this
  calc ∑ j ∈ Finset.range Q,
        ‖∑ n ∈ Finset.Icc (M + 1) (2 * M), (rTilde n : ℂ) * ((r : ℂ) * ζ ^ j) ^ n‖
      ≤ ∑ _j ∈ Finset.range Q, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hT_pt j)
    _ = (Q : ℝ) * 1 := by simp
    _ ≤ (Q : ℝ) * (1 / Real.sqrt (1 - r ^ 2)) := mul_le_mul_of_nonneg_left h1_le hQreal.le

end Conjectures.Goldbach.R32ErdosFuchsAux

open Conjectures.Goldbach.R32ErdosFuchsAux in
theorem Conjectures.Goldbach.R32ErdosFuchs : (by
    classical
    have rA : Set ℕ → ℕ → ℕ := fun A n =>
      ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
        x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = n)).card
    exact ∀ (A : Set ℕ) (c : ℝ), 0 < c →
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        |((rA A n : ℕ) : ℝ) - c * Real.log (n : ℝ)| ≤ C) := by
  dsimp only
  classical
  intro A c hc hEx
  rcases hEx with ⟨C, hC, hbound⟩
  let rA : ℕ → ℕ := fun n =>
    ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
      x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = n)).card
  have hbound' : ∀ n : ℕ, 1 ≤ n → |((rA n : ℕ) : ℝ) - c * Real.log (n : ℝ)| ≤ C := by
    intro n hn
    simpa [rA] using hbound n hn
  set B : ℝ := 3 * c + Real.sqrt ((rA 0 : ℝ) ^ 2 + C ^ 2) + 1
  have hBpos : 0 < B := by positivity
  set K : ℕ := Nat.ceil (Real.exp ((4 * B ^ 2 + C + 1) / c)) + 1
  have hK1 : 1 ≤ K := by omega
  have hKlog : 4 * B ^ 2 < c * Real.log (K : ℝ) - C := by
    have hexp_le : Real.exp ((4 * B ^ 2 + C + 1) / c) ≤ (K : ℝ) := by
      have h1 : (Nat.ceil (Real.exp ((4 * B ^ 2 + C + 1) / c)) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Nat.le_succ _)
      exact le_trans (Nat.le_ceil _) h1
    have hlog_le : (4 * B ^ 2 + C + 1) / c ≤ Real.log (K : ℝ) := by
      rw [← Real.log_exp ((4 * B ^ 2 + C + 1) / c)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hmul : 4 * B ^ 2 + C + 1 ≤ Real.log (K : ℝ) * c := (div_le_iff₀ hc).mp hlog_le
    linarith
  set r : ℝ := 1 - 1 / ((4 * K + 2 : ℕ) : ℝ)
  have h4K2_pos : (0 : ℝ) < ((4 * K + 2 : ℕ) : ℝ) := by positivity
  have hr_half : (1 : ℝ) / 2 < r := by
    simp only [r]
    have h6 : (6 : ℝ) ≤ ((4 * K + 2 : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    have hinv : 1 / ((4 * K + 2 : ℕ) : ℝ) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) h6
    linarith
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by
    simp only [r]
    have : 0 < 1 / ((4 * K + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hr2K : (1 : ℝ) / 2 ≤ r ^ (2 * K) := by
    have hbern := one_sub_mul_le_pow_aux (x := 1 / ((4 * K + 2 : ℕ) : ℝ))
      (by positivity) (by rw [div_le_one h4K2_pos]; push_cast; linarith) (2 * K)
    have hhalf : (1 : ℝ) / 2 ≤ 1 - ((2 * K : ℕ) : ℝ) * (1 / ((4 * K + 2 : ℕ) : ℝ)) := by
      have hlt : ((2 * K : ℕ) : ℝ) * (1 / ((4 * K + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ h4K2_pos (by norm_num)]
        push_cast
        linarith
      linarith
    exact le_trans hhalf hbern
  rcases exists_large_M K r c C hr0 hr1 hc hC with
    ⟨M, hKM, hM2, hr2M1, htail_M, hlog_M⟩
  set Q : ℕ := 2 * M + 2
  have hQpos : 0 < Q := by omega
  have hQreal : (0 : ℝ) < (Q : ℝ) := by positivity
  have hrQ : r ^ Q ≤ 1 / 2 := by
    have hQeq : Q = 2 * (M + 1) := by omega
    rw [hQeq]
    linarith
  set S : Finset ℕ := (Finset.Icc 0 M).filter (fun a => a ∈ A)
  have hS_le : ∀ a ∈ S, a ≤ M := by
    intro a ha
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  let rTilde : ℕ → ℕ := fun n =>
    ((S ×ˢ S).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card
  have hrTilde_eq : ∀ n ≤ M, rTilde n = rA n := by
    intro n hn
    simp only [rTilde, rA, S]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨_, _⟩, haA⟩, ⟨⟨_, _⟩, hbA⟩⟩, hab⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, haA, hbA, hab⟩
    · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, haA, hbA, hab⟩
      exact ⟨⟨⟨⟨by omega, by omega⟩, haA⟩, ⟨⟨by omega, by omega⟩, hbA⟩⟩, hab⟩
  have hrTilde_le : ∀ n : ℕ, rTilde n ≤ rA n := by
    intro n
    apply Finset.card_le_card
    intro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at h ⊢
    rcases h with ⟨⟨⟨⟨_, _⟩, haA⟩, ⟨⟨_, _⟩, hbA⟩⟩, hab⟩
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, haA, hbA, hab⟩
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  set Fr2 : ℝ := ∑ a ∈ S, (r ^ 2) ^ a
  have hFr2_nonneg : 0 ≤ Fr2 :=
    Finset.sum_nonneg (fun a _ => by positivity)
  have hFr2_sq_lower : B ^ 2 / (1 - r ^ 2) < Fr2 ^ 2 := by
    have hsq := sum_sq_eq_sum_rTilde S M hS_le (r ^ 2)
    change Fr2 ^ 2 = ∑ n ∈ Finset.Icc 0 (2 * M), (rTilde n : ℝ) * (r ^ 2) ^ n at hsq
    rw [hsq]
    have hsub_icc : Finset.Icc K M ⊆ Finset.Icc 0 (2 * M) := by
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    have hge1 :
        ∑ n ∈ Finset.Icc K M, (rTilde n : ℝ) * (r ^ 2) ^ n ≤
          ∑ n ∈ Finset.Icc 0 (2 * M), (rTilde n : ℝ) * (r ^ 2) ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun n _ _ => by positivity)
    have hge2 :
        ∑ n ∈ Finset.Icc K M, (c * Real.log (K : ℝ) - C) * (r ^ 2) ^ n ≤
          ∑ n ∈ Finset.Icc K M, (rTilde n : ℝ) * (r ^ 2) ^ n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hnM : n ≤ M := hn.2
      have hn1 : 1 ≤ n := by omega
      rw [hrTilde_eq n hnM]
      have hab := (abs_le.mp (hbound' n hn1)).1
      have hlog_mono : Real.log (K : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) (by exact_mod_cast hn.1)
      have hcoeff : c * Real.log (K : ℝ) - C ≤ (rA n : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hgeom_KM :
        ∑ n ∈ Finset.Icc K M, (r ^ 2) ^ n = (r ^ (2 * K) - r ^ (2 * (M + 1))) / (1 - r ^ 2) := by
      have hshift :
          ∑ n ∈ Finset.Icc K M, (r ^ 2) ^ n =
            (r ^ 2) ^ K * ∑ j ∈ Finset.range (M - K + 1), (r ^ 2) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - K) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Icc] at hn
          rw [Finset.mem_range]
          omega
        · intro n1 hn1 n2 hn2 h
          rw [Finset.mem_Icc] at hn1 hn2
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + K, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Icc] at hn
          rw [← pow_add, show K + (n - K) = n by omega]
      rw [hshift, geom_sum_eq (by nlinarith : r ^ 2 ≠ 1)]
      have h1 : (r ^ 2) ^ K = r ^ (2 * K) := by rw [← pow_mul]
      have h2 : (r ^ 2) ^ (M - K + 1) = r ^ (2 * (M - K + 1)) := by rw [← pow_mul]
      have h3 : r ^ (2 * K) * r ^ (2 * (M - K + 1)) = r ^ (2 * (M + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1, h2]
      have hne1 : r ^ 2 - 1 ≠ 0 := by nlinarith
      have hne2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      field_simp [hne1, hne2]
      calc r ^ (2 * K) * (r ^ (2 * (M - K + 1)) - 1) * (1 - r ^ 2)
          = (r ^ (2 * K) * r ^ (2 * (M - K + 1)) - r ^ (2 * K)) * (1 - r ^ 2) := by ring
        _ = (r ^ (2 * (M + 1)) - r ^ (2 * K)) * (1 - r ^ 2) := by rw [h3]
        _ = (r ^ 2 - 1) * (r ^ (2 * K) - r ^ (2 * (M + 1))) := by ring
    have hsum_val :
        ∑ n ∈ Finset.Icc K M, (c * Real.log (K : ℝ) - C) * (r ^ 2) ^ n =
          (c * Real.log (K : ℝ) - C) * ((r ^ (2 * K) - r ^ (2 * (M + 1))) / (1 - r ^ 2)) := by
      rw [← Finset.mul_sum, hgeom_KM]
    have hdiff_r : (1 : ℝ) / 4 ≤ r ^ (2 * K) - r ^ (2 * (M + 1)) := by linarith
    have hpos_log : 0 < c * Real.log (K : ℝ) - C := by nlinarith
    calc B ^ 2 / (1 - r ^ 2)
        = (4 * B ^ 2) * ((1 / 4) / (1 - r ^ 2)) := by ring
      _ < (c * Real.log (K : ℝ) - C) * ((1 / 4) / (1 - r ^ 2)) := by
          apply mul_lt_mul_of_pos_right hKlog (by positivity)
      _ ≤ (c * Real.log (K : ℝ) - C) * ((r ^ (2 * K) - r ^ (2 * (M + 1))) / (1 - r ^ 2)) := by
          gcongr
      _ = ∑ n ∈ Finset.Icc K M, (c * Real.log (K : ℝ) - C) * (r ^ 2) ^ n := hsum_val.symm
      _ ≤ ∑ n ∈ Finset.Icc 0 (2 * M), (rTilde n : ℝ) * (r ^ 2) ^ n := le_trans hge2 hge1
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  let F : ℂ → ℂ := fun z => ∑ a ∈ S, z ^ a
  let LM : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 M, (Real.log (n : ℝ) : ℂ) * z ^ n
  let EM : ℂ → ℂ := fun z =>
    (rA 0 : ℂ) + ∑ n ∈ Finset.Icc 1 M, (((rA n : ℝ) - c * Real.log (n : ℝ)) : ℂ) * z ^ n
  let TM : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc (M + 1) (2 * M), (rTilde n : ℂ) * z ^ n
  have hdecomp : ∀ z : ℂ, F z ^ 2 = (c : ℂ) * LM z + EM z + TM z := by
    intro z
    have hsq := sum_sq_eq_sum_rTilde S M hS_le z
    change F z ^ 2 = ∑ n ∈ Finset.Icc 0 (2 * M), (rTilde n : ℂ) * z ^ n at hsq
    rw [hsq]
    have hsplit1 : Finset.Icc 0 (2 * M) = Finset.Icc 0 M ∪ Finset.Icc (M + 1) (2 * M) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Finset.Icc 0 M) (Finset.Icc (M + 1) (2 * M)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Icc] at h1 h2
      omega
    have hsplit0 : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0not : 0 ∉ Finset.Icc 1 M := by simp
    rw [hsplit1, Finset.sum_union hdisj1, hsplit0, Finset.sum_insert h0not]
    simp only [LM, EM, TM, pow_zero, mul_one, hrTilde_eq 0 (Nat.zero_le M)]
    rw [Finset.mul_sum]
    have hmid :
        ∑ n ∈ Finset.Icc 1 M, (rTilde n : ℂ) * z ^ n =
          (∑ n ∈ Finset.Icc 1 M, (c : ℂ) * ((Real.log (n : ℝ) : ℂ) * z ^ n)) +
          ∑ n ∈ Finset.Icc 1 M, (((rA n : ℝ) - c * Real.log (n : ℝ)) : ℂ) * z ^ n := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [hrTilde_eq n hn.2]
      push_cast
      ring
    rw [hmid]
    ring
  have hparseval_F :
      ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 = (Q : ℝ) * Fr2 := by
    let gF : ℕ → ℂ := fun n => if n ∈ S then (r : ℂ) ^ n else 0
    have hF_eq : ∀ j : ℕ,
        F ((r : ℂ) * ζ ^ j) = ∑ n ∈ Finset.range Q, gF n * ζ ^ (j * n) := by
      intro j
      simp only [F, gF]
      have hS_sub : S ⊆ Finset.range Q := by
        intro a ha
        rw [Finset.mem_range]
        have := hS_le a ha
        omega
      rw [← Finset.sum_subset hS_sub]
      · apply Finset.sum_congr rfl
        intro a ha
        simp only [ha, ↓reduceIte]
        rw [mul_pow, pow_mul]
      · intro a _ ha
        simp [ha]
    have hpar := parseval_roots_of_unity Q hQpos gF
    have h1 :
        ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 =
          (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖gF n‖ ^ 2 := by
      calc ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2
          = ∑ j ∈ Finset.range Q, ‖∑ n ∈ Finset.range Q, gF n * ζ ^ (j * n)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hF_eq j]
        _ = (Q : ℝ) * ∑ n ∈ Finset.range Q, ‖gF n‖ ^ 2 := hpar
    rw [h1]
    congr 1
    have hS_sub : S ⊆ Finset.range Q := by
      intro a ha
      rw [Finset.mem_range]
      have := hS_le a ha
      omega
    rw [← Finset.sum_subset hS_sub]
    · apply Finset.sum_congr rfl
      intro a ha
      simp only [gF, ha, ↓reduceIte, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [← pow_mul, mul_comm a 2, pow_mul]
    · intro a _ ha
      simp [gF, ha]
  have hsum_L :
      ∑ j ∈ Finset.range Q, ‖LM ((r : ℂ) * ζ ^ j)‖ ≤
        (Q : ℝ) * (3 / Real.sqrt (1 - r ^ 2)) :=
    sum_L_bound M Q hM2 (by omega) r hr0 hr1 hrQ hlog_M
  have hsum_E :
      ∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖ ≤
        (Q : ℝ) * (Real.sqrt ((rA 0 : ℝ) ^ 2 + C ^ 2) / Real.sqrt (1 - r ^ 2)) :=
    sum_E_bound M Q (by omega) r c C hr0 hr1 hC rA hbound'
  have hsum_T :
      ∑ j ∈ Finset.range Q, ‖TM ((r : ℂ) * ζ ^ j)‖ ≤
        (Q : ℝ) * (1 / Real.sqrt (1 - r ^ 2)) :=
    sum_T_bound M Q hQpos r c C hr0 hr1 hc hC htail_M rA rTilde hrTilde_le hbound'
  have hQ_Fr2_le : (Q : ℝ) * Fr2 ≤ (Q : ℝ) * (B / Real.sqrt (1 - r ^ 2)) := by
    rw [← hparseval_F]
    have hpt : ∀ j ∈ Finset.range Q,
        ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2 ≤
          c * ‖LM ((r : ℂ) * ζ ^ j)‖ + ‖EM ((r : ℂ) * ζ ^ j)‖ + ‖TM ((r : ℂ) * ζ ^ j)‖ := by
      intro j _
      rw [← norm_pow, hdecomp ((r : ℂ) * ζ ^ j)]
      calc ‖(c : ℂ) * LM ((r : ℂ) * ζ ^ j) + EM ((r : ℂ) * ζ ^ j) + TM ((r : ℂ) * ζ ^ j)‖
          ≤ ‖(c : ℂ) * LM ((r : ℂ) * ζ ^ j) + EM ((r : ℂ) * ζ ^ j)‖ + ‖TM ((r : ℂ) * ζ ^ j)‖ :=
            norm_add_le _ _
        _ ≤ ‖(c : ℂ) * LM ((r : ℂ) * ζ ^ j)‖ + ‖EM ((r : ℂ) * ζ ^ j)‖ + ‖TM ((r : ℂ) * ζ ^ j)‖ := by
            gcongr
            exact norm_add_le _ _
        _ = c * ‖LM ((r : ℂ) * ζ ^ j)‖ + ‖EM ((r : ℂ) * ζ ^ j)‖ + ‖TM ((r : ℂ) * ζ ^ j)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    calc ∑ j ∈ Finset.range Q, ‖F ((r : ℂ) * ζ ^ j)‖ ^ 2
        ≤ ∑ j ∈ Finset.range Q,
            (c * ‖LM ((r : ℂ) * ζ ^ j)‖ + ‖EM ((r : ℂ) * ζ ^ j)‖ + ‖TM ((r : ℂ) * ζ ^ j)‖) :=
          Finset.sum_le_sum hpt
      _ = c * (∑ j ∈ Finset.range Q, ‖LM ((r : ℂ) * ζ ^ j)‖) +
            (∑ j ∈ Finset.range Q, ‖EM ((r : ℂ) * ζ ^ j)‖) +
            (∑ j ∈ Finset.range Q, ‖TM ((r : ℂ) * ζ ^ j)‖) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ c * ((Q : ℝ) * (3 / Real.sqrt (1 - r ^ 2))) +
            ((Q : ℝ) * (Real.sqrt ((rA 0 : ℝ) ^ 2 + C ^ 2) / Real.sqrt (1 - r ^ 2))) +
            ((Q : ℝ) * (1 / Real.sqrt (1 - r ^ 2))) := by
          gcongr
      _ = (Q : ℝ) * (B / Real.sqrt (1 - r ^ 2)) := by
          simp only [B]
          ring
  have hFr2_le : Fr2 ≤ B / Real.sqrt (1 - r ^ 2) :=
    le_of_mul_le_mul_left hQ_Fr2_le hQreal
  have hFr2_sq_le : Fr2 ^ 2 ≤ B ^ 2 / (1 - r ^ 2) := by
    have hsq := pow_le_pow_left₀ hFr2_nonneg hFr2_le 2
    rw [div_pow, Real.sq_sqrt h1r2.le] at hsq
    exact hsq
  linarith
