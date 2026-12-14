import Mathlib
import Conjectures.Goldbach.Vaughan1977IdentityVonMangoldtDecomposition
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIBi

/-!
# Vaughan Decomposition Bridge to Type I and Dyadic Type II Sums

Wires `Vaughan1977IdentityVonMangoldtDecomposition` to decompose `∑_{n=1}^N Λ(n) F(n)`
into small-n, Type I, and dyadic Type II hyperbola boxes, with Abel summation and
explicit coefficient bounds.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-! ## Vaughan Coefficients and Pointwise Bounds -/

lemma abs_moebius_le_one (d : ℕ) : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

/-- Type I Dirichlet convolution coefficient `∑_{d ∣ r, d ≤ V, r/d ≤ U} μ(d) Λ(r/d)`. -/
def vaughanConvCoeff (U V r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => d ≤ V ∧ r / d ≤ U),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (r / d)

/-- Pointwise bound `|vaughanConvCoeff U V r| ≤ log r` via `∑_{m ∣ r} Λ(m) = log r`. -/
lemma abs_vaughanConvCoeff_le_log (U V r : ℕ) :
    |vaughanConvCoeff U V r| ≤ Real.log (r : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [vaughanConvCoeff]
  · calc |vaughanConvCoeff U V r|
        ≤ ∑ d ∈ r.divisors.filter (fun d => d ≤ V ∧ r / d ≤ U),
            |((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (r / d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ r.divisors.filter (fun d => d ≤ V ∧ r / d ≤ U),
            ArithmeticFunction.vonMangoldt (r / d) := Finset.sum_le_sum fun d _ => by
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * ArithmeticFunction.vonMangoldt (r / d)
              ≤ 1 * ArithmeticFunction.vonMangoldt (r / d) :=
                mul_le_mul_of_nonneg_right (abs_moebius_le_one d) ArithmeticFunction.vonMangoldt_nonneg
            _ = ArithmeticFunction.vonMangoldt (r / d) := one_mul _
      _ ≤ ∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt (r / d) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ m ∈ r.divisors, ArithmeticFunction.vonMangoldt m := by
          refine Finset.sum_nbij (fun d => r / d)
            (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hr0⟩)
            (fun d₁ hd₁ d₂ hd₂ hEq => by
              dsimp only at hEq
              have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
              have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
              have hpos : 0 < r / d₂ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0)
                (Nat.dvd_of_mem_divisors hd₂)) (Nat.pos_of_mem_divisors hd₂)
              rw [hEq] at h1
              exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm))
            (fun m hm => ⟨r / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hr0⟩,
              by dsimp only; exact Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hr0⟩)
            (fun _ _ => rfl)
      _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum

/-- Type II divisor-tail coefficient `∑_{d ∣ k, V < d} μ(d)`. -/
def vaughanTypeIICoeff (V k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d => V < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Pointwise bound `|vaughanTypeIICoeff V k| ≤ d(k)`. -/
lemma abs_vaughanTypeIICoeff_le_card_divisors (V k : ℕ) :
    |vaughanTypeIICoeff V k| ≤ (k.divisors.card : ℝ) := by
  calc |vaughanTypeIICoeff V k|
      ≤ ∑ d ∈ k.divisors.filter (fun d => V < d), |((ArithmeticFunction.moebius d : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors.filter (fun d => V < d), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => abs_moebius_le_one d
    _ = ((k.divisors.filter (fun d => V < d)).card : ℝ) := by simp
    _ ≤ (k.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-! ## Abel Summation for Log-Weighted Type I Sums -/

/-- Exact discrete Abel summation identity for `∑_{k ∈ [a, b]} log(k) g(k)`. -/
lemma sum_log_mul_abel {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (g : ℕ → ℂ) :
    ∑ k ∈ Icc a b, (Real.log (k : ℝ) : ℂ) * g k =
      (Real.log (b : ℝ) : ℂ) * (∑ k ∈ Icc a b, g k) -
      ∑ t ∈ Icc a (b - 1),
        (((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) : ℝ) : ℂ) * (∑ k ∈ Icc a t, g k) := by
  induction b with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hab with hEq | hlt
    · subst hEq
      have hemp : Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [Nat.add_sub_cancel, hemp, Finset.sum_empty, sub_zero, Finset.Icc_self,
        Finset.sum_singleton]
    · have hm : a ≤ m := by omega
      have hIcc1 : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hIcc2 : Icc a m = insert m (Icc a (m - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot1 : m + 1 ∉ Icc a m := by simp
      have hnot2 : m ∉ Icc a (m - 1) := by simp; intro _; omega
      let T : ℕ → ℂ := fun t =>
        (((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) : ℝ) : ℂ) * ∑ k ∈ Icc a t, g k
      have hsub : ∑ t ∈ Icc a m, T t = T m + ∑ t ∈ Icc a (m - 1), T t := by
        rw [hIcc2, Finset.sum_insert hnot2]
      rw [hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih hm, Nat.add_sub_cancel]
      change _ = (Real.log ((m + 1 : ℕ) : ℝ) : ℂ) * (g (m + 1) + ∑ k ∈ Icc a m, g k) -
        ∑ t ∈ Icc a m, T t
      rw [hsub]; dsimp only [T]; simp only [Complex.ofReal_sub]; ring

/-- Abel summation bound: `‖∑_{k ∈ [a, b]} log(k) g(k)‖ ≤ 2 log(b) sup_{t ∈ [a, b]} ‖∑_{k=a}^t g(k)‖`. -/
theorem norm_sum_log_mul_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (g : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hpart : ∀ t ∈ Icc a b, ‖∑ k ∈ Icc a t, g k‖ ≤ B) :
    ‖∑ k ∈ Icc a b, (Real.log (k : ℝ) : ℂ) * g k‖ ≤ 2 * Real.log (b : ℝ) * B := by
  rw [sum_log_mul_abel ha hab g]
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (ha.trans hab))
  have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have htele : ∑ t ∈ Icc a (b - 1), (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
    clear hpart hB hlogb_nn
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hab with hEq | hlt
      · subst hEq
        have hemp : Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [Nat.add_sub_cancel, hemp, Finset.sum_empty, sub_self]
      · have hm : a ≤ m := by omega
        have hIcc2 : Icc a m = insert m (Icc a (m - 1)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hnot2 : m ∉ Icc a (m - 1) := by simp; omega
        rw [Nat.add_sub_cancel, hIcc2, Finset.sum_insert hnot2, ih hm]
        ring
  have hterm1 : ‖(Real.log (b : ℝ) : ℂ) * ∑ k ∈ Icc a b, g k‖ ≤ Real.log (b : ℝ) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogb_nn]
    exact mul_le_mul_of_nonneg_left (hpart b (mem_Icc.mpr ⟨hab, le_rfl⟩)) hlogb_nn
  have hterm2 : ‖∑ t ∈ Icc a (b - 1),
      (((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) : ℝ) : ℂ) * ∑ k ∈ Icc a t, g k‖ ≤
      (Real.log (b : ℝ) - Real.log (a : ℝ)) * B := by
    calc _ ≤ ∑ t ∈ Icc a (b - 1),
            ‖(((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) : ℝ) : ℂ) *
              ∑ k ∈ Icc a t, g k‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ Icc a (b - 1), (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) * B := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htI := mem_Icc.mp ht
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
          have hdiff_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log ht_pos (by exact_mod_cast Nat.le_succ t))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hpart t (mem_Icc.mpr ⟨htI.1, by omega⟩)) hdiff_nn
      _ = (∑ t ∈ Icc a (b - 1), (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ))) * B := by
          rw [← Finset.sum_mul]
      _ = (Real.log (b : ℝ) - Real.log (a : ℝ)) * B := by rw [htele]
  calc _ ≤ ‖(Real.log (b : ℝ) : ℂ) * ∑ k ∈ Icc a b, g k‖ +
          ‖∑ t ∈ Icc a (b - 1),
            (((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) : ℝ) : ℂ) *
              ∑ k ∈ Icc a t, g k‖ := norm_sub_le _ _
    _ ≤ Real.log (b : ℝ) * B + (Real.log (b : ℝ) - Real.log (a : ℝ)) * B := by linarith
    _ ≤ 2 * Real.log (b : ℝ) * B := by nlinarith

/-! ## Exact Vaughan Sum Identity -/

private lemma mul_mem_Ioc_iff {U N d k : ℕ} (hd : 1 ≤ d) :
    (U < d * k ∧ d * k ≤ N) ↔ (U / d + 1 ≤ k ∧ k ≤ N / d) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩
    have hlt : U / d < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact h1)
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hlt : U / d < k := by omega
      have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      linarith [mul_comm d k]
    · have := (Nat.le_div_iff_mul_le (by omega)).mp h2
      linarith [mul_comm d k]

/-- Exact Vaughan (1977) bilinear decomposition of `∑_{n=1}^N Λ(n) F(n)` for arbitrary `U, V ≥ 1`. -/
theorem vaughan_sum_identity {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F n =
      (∑ n ∈ Icc 1 (min U N), (ArithmeticFunction.vonMangoldt n : ℂ) * F n) +
      (∑ d ∈ Icc 1 V, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc (U / d + 1) (N / d), (Real.log (k : ℝ) : ℂ) * F (d * k)) -
      (∑ r ∈ Icc 1 (U * V), (vaughanConvCoeff U V r : ℂ) *
        ∑ k ∈ Icc (U / r + 1) (N / r), F (r * k)) +
      (∑ m ∈ Ioc U (N / V), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff V k : ℂ) * F (m * k)) := by
  classical
  have hsplit : ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F n =
      (∑ n ∈ Icc 1 (min U N), (ArithmeticFunction.vonMangoldt n : ℂ) * F n) +
      (∑ n ∈ Ioc U N, (ArithmeticFunction.vonMangoldt n : ℂ) * F n) := by
    rw [← Finset.sum_union]
    · congr 1; ext n; simp only [mem_Icc, mem_Ioc, Finset.mem_union]; omega
    · exact Finset.disjoint_left.mpr fun n h1 h2 => by
        have := mem_Icc.mp h1; have := mem_Ioc.mp h2; omega
  rw [hsplit]
  have hpoint : ∑ n ∈ Ioc U N, (ArithmeticFunction.vonMangoldt n : ℂ) * F n =
      (∑ n ∈ Ioc U N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * F n) -
      (∑ n ∈ Ioc U N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ m ∈ (n / d).divisors.filter (· ≤ U), (ArithmeticFunction.vonMangoldt m : ℂ)) * F n) +
      (∑ n ∈ Ioc U N,
        (∑ m ∈ n.divisors.filter (U < ·),
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            ∑ d ∈ (n / m).divisors.filter (V < ·), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * F n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hv := Conjectures.Goldbach.Vaughan1977IdentityVonMangoldtDecomposition U V n hU hV (mem_Ioc.mp hn).1
    have hvC : (ArithmeticFunction.vonMangoldt n : ℂ) =
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) -
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ m ∈ (n / d).divisors.filter (· ≤ U), (ArithmeticFunction.vonMangoldt m : ℂ)) +
        (∑ m ∈ n.divisors.filter (U < ·),
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            ∑ d ∈ (n / m).divisors.filter (V < ·), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
      have hcast := congrArg (fun x : ℝ => (x : ℂ)) hv
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_intCast] at hcast
      rw [hcast]
      congr 1
      · congr 1
        · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
        · exact Finset.sum_congr (by ext; simp) fun d _ =>
            congrArg _ (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
      · exact Finset.sum_congr (by ext; simp) fun m _ =>
          congrArg _ (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
    rw [hvC]; ring
  have hT1 : ∑ n ∈ Ioc U N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * F n =
      ∑ d ∈ Icc 1 V, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc (U / d + 1) (N / d), (Real.log (k : ℝ) : ℂ) * F (d * k) := by
    have hL : ∑ n ∈ Ioc U N,
          (∑ d ∈ n.divisors.filter (· ≤ V),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * F n =
        ∑ p ∈ (Ioc U N).sigma (fun n => n.divisors.filter (· ≤ V)),
          ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * (Real.log ((p.1 / p.2 : ℕ) : ℝ) : ℂ) * F p.1 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_mul ..
    have hR : ∑ d ∈ Icc 1 V, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Icc (U / d + 1) (N / d), (Real.log (k : ℝ) : ℂ) * F (d * k) =
        ∑ q ∈ (Icc 1 V).sigma (fun d => Icc (U / d + 1) (N / d)),
          ((ArithmeticFunction.moebius q.1 : ℤ) : ℂ) * (Real.log (q.2 : ℝ) : ℂ) * F (q.1 * q.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hdV⟩
      have hnI := mem_Ioc.mp hn
      have hd1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors hd_div
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_div)
      exact Finset.mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd1, hdV⟩,
        mem_Icc.mpr ((mul_mem_Ioc_iff hd1).mp (by rwa [hmul]))⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hd1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      have hd2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
      rcases p₁ with ⟨n₁, d₁⟩; rcases p₂ with ⟨n₂, d₂⟩
      dsimp only at hd1 hd2 hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hEq.2, hEq.1]
      exact Sigma.ext hn (heq_of_eq hEq.1)
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hd, hk⟩
      have hdI := mem_Icc.mp hd; have hkI := mem_Icc.mp hk
      have hdk := (mul_mem_Ioc_iff hdI.1).mpr hkI
      have hdk_ne : q.1 * q.2 ≠ 0 := by have := hdk.1; omega
      refine ⟨⟨q.1 * q.2, q.1⟩, Finset.mem_sigma.mpr ⟨mem_Ioc.mpr hdk,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, hdk_ne⟩, hdI.2⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (by omega)))
    · intro p hp
      have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
      dsimp only; rw [Nat.mul_div_cancel' hd]
  have hT2 : ∑ n ∈ Ioc U N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ m ∈ (n / d).divisors.filter (· ≤ U), (ArithmeticFunction.vonMangoldt m : ℂ)) * F n =
      ∑ r ∈ Icc 1 (U * V), (vaughanConvCoeff U V r : ℂ) *
        ∑ k ∈ Icc (U / r + 1) (N / r), F (r * k) := by
    let S_L := ((Ioc U N).sigma (fun n => n.divisors.filter (· ≤ V))).sigma
      (fun p => (p.1 / p.2).divisors.filter (· ≤ U))
    let S_R := ((Icc 1 (U * V)).sigma (fun r => Icc (U / r + 1) (N / r))).sigma
      (fun q => q.1.divisors.filter (fun d => d ≤ V ∧ q.1 / d ≤ U))
    have hL : ∑ n ∈ Ioc U N,
          (∑ d ∈ n.divisors.filter (· ≤ V),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (n / d).divisors.filter (· ≤ U), (ArithmeticFunction.vonMangoldt m : ℂ)) * F n =
        ∑ x ∈ S_L, ((ArithmeticFunction.moebius x.1.2 : ℤ) : ℂ) *
          (ArithmeticFunction.vonMangoldt x.2 : ℂ) * F x.1.1 := by
      dsimp only [S_L]; rw [Finset.sum_sigma, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hR : ∑ r ∈ Icc 1 (U * V), (vaughanConvCoeff U V r : ℂ) *
          ∑ k ∈ Icc (U / r + 1) (N / r), F (r * k) =
        ∑ y ∈ S_R, ((ArithmeticFunction.moebius y.2 : ℤ) : ℂ) *
          (ArithmeticFunction.vonMangoldt (y.1.1 / y.2) : ℂ) * F (y.1.1 * y.1.2) := by
      dsimp only [S_R]; rw [Finset.sum_sigma, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold vaughanConvCoeff
      rw [Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by push_cast; ring
    rw [hL, hR]
    refine Finset.sum_bij
      (fun x _ => (⟨⟨x.1.2 * x.2, x.1.1 / (x.1.2 * x.2)⟩, x.1.2⟩ : Σ _ : Σ _ : ℕ, ℕ, ℕ))
      ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hp, hm⟩
      rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hdV⟩
      rcases Finset.mem_filter.mp hm with ⟨hm_div, hmU⟩
      have hnI := mem_Ioc.mp hn
      have hd1 : 1 ≤ x.1.2 := Nat.pos_of_mem_divisors hd_div
      have hm1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors hm_div
      have hr1 : 1 ≤ x.1.2 * x.2 := by nlinarith
      have hrUV : x.1.2 * x.2 ≤ U * V := by nlinarith
      have hdvd : x.1.2 * x.2 ∣ x.1.1 := by
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_div)
        obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hm_div
        exact ⟨c, by rw [← h1, hc]; ring⟩
      have hmul : (x.1.2 * x.2) * (x.1.1 / (x.1.2 * x.2)) = x.1.1 := Nat.mul_div_cancel' hdvd
      refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨mem_Icc.mpr ⟨hr1, hrUV⟩,
        mem_Icc.mpr ((mul_mem_Ioc_iff hr1).mp (by rwa [hmul]))⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.ne_of_gt hr1⟩,
          hdV, by rwa [Nat.mul_div_cancel_left x.2 (by omega)]⟩⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hdvd1 : x₁.1.2 * x₁.2 ∣ x₁.1.1 := by
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).1).2).1)
        obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
        exact ⟨c, by rw [← h1, hc]; ring⟩
      have hdvd2 : x₂.1.2 * x₂.2 ∣ x₂.1.1 := by
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).1).2).1)
        obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
        exact ⟨c, by rw [← h1, hc]; ring⟩
      have hd1_pos : 0 < x₁.1.2 := Nat.pos_of_mem_divisors
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).1).2).1
      rcases x₁ with ⟨⟨n₁, d₁⟩, m₁⟩; rcases x₂ with ⟨⟨n₂, d₂⟩, m₂⟩
      dsimp only at hdvd1 hdvd2 hd1_pos
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      obtain ⟨⟨hr, hk⟩, hd⟩ := hEq
      have hm : m₁ = m₂ := by
        rw [hd] at hr; exact Nat.eq_of_mul_eq_mul_left (by omega) hr
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, hk, hr]
      exact Sigma.ext (Sigma.ext hn (heq_of_eq hd)) (heq_of_eq hm)
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hq, hd⟩
      rcases Finset.mem_sigma.mp hq with ⟨hr, hk⟩
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hdV, hrmU⟩
      have hrI := mem_Icc.mp hr; have hkI := mem_Icc.mp hk
      have hrk := (mul_mem_Ioc_iff hrI.1).mpr hkI
      have hd1 : 1 ≤ y.2 := Nat.pos_of_mem_divisors hd_div
      have hdm : y.2 * (y.1.1 / y.2) = y.1.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_div)
      have hd_rk : y.2 ∣ y.1.1 * y.1.2 := dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd_div) y.1.2
      have hdiv_eq : (y.1.1 * y.1.2) / y.2 = (y.1.1 / y.2) * y.1.2 := by
        exact Nat.div_mul_right_comm (Nat.dvd_of_mem_divisors hd_div) y.1.2 |>.symm
      have hrk_ne : y.1.1 * y.1.2 ≠ 0 := by have := hrk.1; omega
      have hy2_ne : y.1.2 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) hkI.1)
      refine ⟨⟨⟨y.1.1 * y.1.2, y.2⟩, y.1.1 / y.2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨mem_Ioc.mpr hrk,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_rk, hrk_ne⟩, hdV⟩⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨by rw [hdiv_eq]; exact dvd_mul_right _ _,
             by rw [hdiv_eq]; exact mul_ne_zero (by intro h0; rw [h0, mul_zero] at hdm; omega) hy2_ne⟩,
            hrmU⟩⟩, ?_⟩
      dsimp only
      refine Sigma.ext (Sigma.ext hdm (heq_of_eq ?_)) (heq_of_eq rfl)
      rw [hdm]; exact Nat.mul_div_cancel_left y.1.2 (by omega)
    · intro x hx
      have hd_div := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).1).2).1
      have hm_div := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
      have hd1 : 0 < x.1.2 := Nat.pos_of_mem_divisors hd_div
      have hdvd : x.1.2 * x.2 ∣ x.1.1 := by
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_div)
        obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hm_div
        exact ⟨c, by rw [← h1, hc]; ring⟩
      dsimp only
      rw [Nat.mul_div_cancel_left x.2 hd1, Nat.mul_div_cancel' hdvd]
  have hT3 : ∑ n ∈ Ioc U N,
        (∑ m ∈ n.divisors.filter (U < ·),
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            ∑ d ∈ (n / m).divisors.filter (V < ·), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * F n =
      ∑ m ∈ Ioc U (N / V), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff V k : ℂ) * F (m * k) := by
    have hL : ∑ n ∈ Ioc U N,
          (∑ m ∈ n.divisors.filter (U < ·),
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              ∑ d ∈ (n / m).divisors.filter (V < ·), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * F n =
        ∑ p ∈ (Ioc U N).sigma (fun n => n.divisors.filter (fun m => U < m ∧ V < n / m)),
          (ArithmeticFunction.vonMangoldt p.2 : ℂ) * (vaughanTypeIICoeff V (p.1 / p.2) : ℂ) * F p.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      have hsub : ∑ m ∈ n.divisors.filter (U < ·),
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              (∑ d ∈ (n / m).divisors.filter (V < ·), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * F n =
          ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              (∑ d ∈ (n / m).divisors.filter (V < ·), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * F n := by
        symm
        refine Finset.sum_subset
          (fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩)
          fun m hm hnot => ?_
        have hUm := (Finset.mem_filter.mp hm).2
        have hle : n / m ≤ V := by
          by_contra hgt; push Not at hgt
          exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hUm, hgt⟩)
        have hemp : (n / m).divisors.filter (V < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd => by
          have hdle : d ≤ n / m := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
            (Nat.dvd_of_mem_divisors hd)
          omega
        simp [hemp]
      rw [hsub]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold vaughanTypeIICoeff; push_cast; rfl
    have hR : ∑ m ∈ Ioc U (N / V), (ArithmeticFunction.vonMangoldt m : ℂ) *
          ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff V k : ℂ) * F (m * k) =
        ∑ q ∈ (Ioc U (N / V)).sigma (fun m => Ioc V (N / m)),
          (ArithmeticFunction.vonMangoldt q.1 : ℂ) * (vaughanTypeIICoeff V q.2 : ℂ) * F (q.1 * q.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hn, hm⟩
      rcases Finset.mem_filter.mp hm with ⟨hm_div, hUm, hVnm⟩
      have hnI := mem_Ioc.mp hn
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm_div)
      have hmV : p.2 * V ≤ N := by nlinarith
      have hm_le : p.2 ≤ N / V := (Nat.le_div_iff_mul_le (by omega)).mpr hmV
      have hk_le : p.1 / p.2 ≤ N / p.2 := Nat.div_le_div_right hnI.2
      exact Finset.mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hUm, hm_le⟩, mem_Ioc.mpr ⟨hVnm, hk_le⟩⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hd1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      have hd2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
      rcases p₁ with ⟨n₁, m₁⟩; rcases p₂ with ⟨n₂, m₂⟩
      dsimp only at hd1 hd2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hEq.2, hEq.1]
      exact Sigma.ext hn (heq_of_eq hEq.1)
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hm, hk⟩
      have hmI := mem_Ioc.mp hm; have hkI := mem_Ioc.mp hk
      have hmk_le : q.1 * q.2 ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < q.1)).mp hkI.2; linarith [mul_comm q.1 q.2]
      have hmk_gt : U < q.1 * q.2 := by nlinarith
      have hmk_ne : q.1 * q.2 ≠ 0 := by omega
      refine ⟨⟨q.1 * q.2, q.1⟩, Finset.mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hmk_gt, hmk_le⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, hmk_ne⟩,
          hmI.1, by rw [Nat.mul_div_cancel_left q.2 (by omega)]; exact hkI.1⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (by omega)))
    · intro p hp
      have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
      dsimp only; rw [Nat.mul_div_cancel' hd]
  rw [hpoint, hT1, hT2, hT3]; ring

/-! ## Dyadic Interval Partition and Master Type I / Type II Split -/

/-- Dyadic slice of `Ioc A B` lying inside `Ioc (2^j) (2 * 2^j) ⊆ Icc (2^j) (2 * 2^j)`. -/
def dyadicSlice (A B j : ℕ) : Finset ℕ :=
  (Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun u => A < u ∧ u ≤ B)

lemma dyadicSlice_subset_Icc (A B j : ℕ) : dyadicSlice A B j ⊆ Icc (2 ^ j) (2 * 2 ^ j) := by
  intro u hu
  have h1 := mem_Ioc.mp (Finset.mem_filter.mp hu).1
  exact mem_Icc.mpr ⟨h1.1.le, h1.2⟩

/-- Exact partition of `Ioc A B` (`1 ≤ A ≤ B`) into `≤ Nat.log 2 B + 1` disjoint dyadic slices. -/
theorem dyadic_split_Ioc {A B : ℕ} (hA : 1 ≤ A) (_hAB : A ≤ B) (f : ℕ → ℂ) :
    ∑ u ∈ Ioc A B, f u =
      ∑ j ∈ Icc (Nat.log 2 A) (Nat.log 2 B), ∑ u ∈ dyadicSlice A B j, f u := by
  have hpart : Ioc A B = (Icc (Nat.log 2 A) (Nat.log 2 B)).biUnion (dyadicSlice A B) := by
    ext u
    simp only [mem_Ioc, Finset.mem_biUnion, mem_Icc, dyadicSlice, Finset.mem_filter]
    constructor
    · rintro ⟨huA, huB⟩
      set j : ℕ := Nat.log 2 (u - 1)
      have hu1_pos : u - 1 ≠ 0 := by omega
      have hpow_le : 2 ^ j ≤ u - 1 := Nat.pow_log_le_self 2 hu1_pos
      have hpow_lt : u - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (u - 1)
      have hjA : Nat.log 2 A ≤ j := Nat.log_mono_right (by omega)
      have hjB : j ≤ Nat.log 2 B := Nat.log_mono_right (by omega)
      refine ⟨j, ⟨hjA, hjB⟩, ⟨?_, ?_⟩, huA, huB⟩
      · omega
      · rw [pow_succ, mul_comm] at hpow_lt; omega
    · rintro ⟨_, _, _, huA, huB⟩; exact ⟨huA, huB⟩
  have hdisj : Set.PairwiseDisjoint (Icc (Nat.log 2 A) (Nat.log 2 B) : Set ℕ) (dyadicSlice A B) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    have h1 := mem_Ioc.mp (Finset.mem_filter.mp hu1).1
    have h2 := mem_Ioc.mp (Finset.mem_filter.mp hu2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      omega
    · have hp : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      omega
  rw [hpart, Finset.sum_biUnion hdisj]

/-- Master Vaughan Type I / dyadic Type II decomposition bridge: decomposes
`∑_{n=1}^N Λ(n) F(n)` into small `n ≤ U`, Type I log-weighted (`d ≤ V`),
Type I convolution (`r ≤ U * V`), and dyadic Type II hyperbola boxes
`(u, v) ∈ [2^j, 2 * 2^j] × [2^ℓ, 2 * 2^ℓ]` with `u * v ≤ N` (directly feeding
`typeI_locQuad_bohr` and `typeII_locQuad_bohr_cutoff`). -/
theorem vaughan_typeI_typeII_split {U V N : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V ≤ N) (F : ℕ → ℂ) :
    ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F n‖ ≤
      ‖∑ n ∈ Icc 1 (min U N), (ArithmeticFunction.vonMangoldt n : ℂ) * F n‖ +
      ‖∑ d ∈ Icc 1 V, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc (U / d + 1) (N / d), (Real.log (k : ℝ) : ℂ) * F (d * k)‖ +
      ‖∑ r ∈ Icc 1 (U * V), (vaughanConvCoeff U V r : ℂ) *
        ∑ k ∈ Icc (U / r + 1) (N / r), F (r * k)‖ +
      ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
        ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
          ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j),
            ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
              (if u ∈ dyadicSlice U (N / V) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
              (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
              F (u * v)‖ := by
  have hU_le : U ≤ N / V := (Nat.le_div_iff_mul_le (by omega)).mpr hUV
  have hV_le : V ≤ N / U := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hTII_eq : ∑ m ∈ Ioc U (N / V), (ArithmeticFunction.vonMangoldt m : ℂ) *
        ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff V k : ℂ) * F (m * k) =
      ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
        ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
          ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j),
            ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
              (if u ∈ dyadicSlice U (N / V) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
              (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
              F (u * v) := by
    rw [dyadic_split_Ioc hU hU_le]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ u ∈ dyadicSlice U (N / V) j,
        (ArithmeticFunction.vonMangoldt u : ℂ) *
          ∑ k ∈ Ioc V (N / u), (vaughanTypeIICoeff V k : ℂ) * F (u * k) =
        ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
          ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
            (ArithmeticFunction.vonMangoldt u : ℂ) *
            (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
            F (u * v) := by
      intro u hu
      have huU : U < u := (Finset.mem_filter.mp hu).2.1
      have hfilt : ∑ k ∈ Ioc V (N / u), (vaughanTypeIICoeff V k : ℂ) * F (u * k) =
          ∑ k ∈ Ioc V (N / U),
            if u * k ≤ N then (vaughanTypeIICoeff V k : ℂ) * F (u * k) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [mem_Ioc, Finset.mem_filter]
        constructor
        · rintro ⟨hkV, hku⟩
          have h1 : u * k ≤ N := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mp hku; linarith [mul_comm u k]
          have h2 : k ≤ N / U := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
          exact ⟨⟨hkV, h2⟩, h1⟩
        · rintro ⟨⟨hkV, _⟩, huk⟩
          exact ⟨hkV, (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by rwa [mul_comm])⟩
      rw [hfilt, dyadic_split_Ioc hV hV_le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      have hsub := dyadicSlice_subset_Icc V (N / U) ℓ
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp only [hv, ↓reduceIte]; split_ifs <;> ring
      · intro v _ hnot; simp only [hnot, ↓reduceIte, mul_zero, zero_mul, ite_self]
    calc ∑ u ∈ dyadicSlice U (N / V) j,
          (ArithmeticFunction.vonMangoldt u : ℂ) *
            ∑ k ∈ Ioc V (N / u), (vaughanTypeIICoeff V k : ℂ) * F (u * k)
        = ∑ u ∈ dyadicSlice U (N / V) j,
            ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
              ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (ArithmeticFunction.vonMangoldt u : ℂ) *
                (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
                F (u * v) := Finset.sum_congr rfl hinner
      _ = ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
            ∑ u ∈ dyadicSlice U (N / V) j,
              ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (ArithmeticFunction.vonMangoldt u : ℂ) *
                (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
                F (u * v) := Finset.sum_comm
      _ = ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
            ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j),
              ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                (if u ∈ dyadicSlice U (N / V) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
                (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
                F (u * v) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.sum_subset (dyadicSlice_subset_Icc U (N / V) j)]
          · refine Finset.sum_congr rfl fun u hu =>
              Finset.sum_congr rfl fun _ _ => by simp only [hu, ↓reduceIte]
          · intro u _ hnot
            exact Finset.sum_eq_zero fun _ _ => by simp [hnot]
  rw [vaughan_sum_identity hU hV N F, hTII_eq]
  set S0 := ∑ n ∈ Icc 1 (min U N), (ArithmeticFunction.vonMangoldt n : ℂ) * F n
  set S1 := ∑ d ∈ Icc 1 V, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
    ∑ k ∈ Icc (U / d + 1) (N / d), (Real.log (k : ℝ) : ℂ) * F (d * k)
  set S2 := ∑ r ∈ Icc 1 (U * V), (vaughanConvCoeff U V r : ℂ) *
    ∑ k ∈ Icc (U / r + 1) (N / r), F (r * k)
  let box : ℕ → ℕ → ℂ := fun j ℓ =>
    ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j),
      ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
        (if u ∈ dyadicSlice U (N / V) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0) *
        (if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0) *
        F (u * v)
  have h4 : ‖∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
      ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)), box j ℓ‖ ≤
      ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
        ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)), ‖box j ℓ‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  calc ‖S0 + S1 - S2 + ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
          ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)), box j ℓ‖
      ≤ ‖S0 + S1 - S2‖ + ‖∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
          ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)), box j ℓ‖ := norm_add_le _ _
    _ ≤ (‖S0 + S1‖ + ‖S2‖) + ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
          ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)), ‖box j ℓ‖ := add_le_add (norm_sub_le _ _) h4
    _ ≤ ‖S0‖ + ‖S1‖ + ‖S2‖ + ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
          ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)), ‖box j ℓ‖ := by linarith [norm_add_le S0 S1]

end

end MrtTt2018
