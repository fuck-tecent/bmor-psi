import Mathlib

/-!
# Ramanujan Eisenstein series P, Q, R, differential equations, and special values

Connects the formal integer power series `Pser`, `Qser`, `Rser` and their convergent
complex functions `Pfun`, `Qfun`, `Rfun` on the open unit disk to Mathlib's `E2`, `E₄`, `E₆`
and `Derivative.normalizedDerivOfComplex_E₂ / E₄ / E₆`.
-/

namespace Nesterenko1996

noncomputable section

open Complex Real Filter Topology BigOperators ArithmeticFunction
open scoped ArithmeticFunction.sigma
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Derivative

/-- Formal integer power series `P(q) = 1 - 24 ∑_{n≥1} σ₁(n) q^n`. -/
def Pser : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * (σ 1 n : ℤ)

/-- Formal integer power series `Q(q) = 1 + 240 ∑_{n≥1} σ₃(n) q^n`. -/
def Qser : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (σ 3 n : ℤ)

/-- Formal integer power series `R(q) = 1 - 504 ∑_{n≥1} σ₅(n) q^n`. -/
def Rser : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -504 * (σ 5 n : ℤ)

/-- Convergent function `P(q)` on the open unit disk. -/
def Pfun (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n Pser : ℤ) : ℂ) * q ^ n

/-- Convergent function `Q(q)` on the open unit disk. -/
def Qfun (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n Qser : ℤ) : ℂ) * q ^ n

/-- Convergent function `R(q)` on the open unit disk. -/
def Rfun (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n Rser : ℤ) : ℂ) * q ^ n

/-- The evaluation point `q₀ = exp(-2π) ∈ (0, 1)`. -/
def q0 : ℝ := Real.exp (-2 * Real.pi)

/-- The real value `Q₀ = Q(exp(-2π))`. -/
def Q0 : ℝ := ∑' n : ℕ, ((PowerSeries.coeff n Qser : ℤ) : ℝ) * q0 ^ n

lemma q0_pos : 0 < q0 := Real.exp_pos _

lemma q0_lt_one : q0 < 1 := by
  unfold q0
  rw [Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

lemma norm_q0_lt_one : ‖(q0 : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg q0_pos.le]
  exact q0_lt_one

/-- Elementary upper bound `σ k n ≤ n ^ (k + 1)` for all `n ≥ 1`. -/
lemma sigma_le_pow (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sigma_apply]
    have hcard : n.divisors.card ≤ n := by
      calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card fun d hd => by
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn,
              Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
        _ = n := by simp
    calc ∑ d ∈ n.divisors, d ^ k
        ≤ ∑ _d ∈ n.divisors, n ^ k := Finset.sum_le_sum fun d hd =>
          Nat.pow_le_pow_left (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) k
      _ = n.divisors.card * n ^ k := by simp
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ hcard
      _ = n ^ (k + 1) := by rw [pow_succ']

lemma sigma_le_pow_real (k n : ℕ) : (σ k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
  exact_mod_cast sigma_le_pow k n

lemma coeff_Pser_norm_le (n : ℕ) :
    ‖((PowerSeries.coeff n Pser : ℤ) : ℂ)‖ ≤ 24 * ((n + 1 : ℝ) ^ 2) := by
  simp only [Pser, PowerSeries.coeff_mk]
  split_ifs with h
  · subst h; norm_num
  · rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_natCast]
    have h1 : (σ 1 n : ℝ) ≤ (n : ℝ) ^ 2 := sigma_le_pow_real 1 n
    have h2 : (n : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by gcongr; linarith
    linarith

lemma coeff_Qser_norm_le (n : ℕ) :
    ‖((PowerSeries.coeff n Qser : ℤ) : ℂ)‖ ≤ 240 * ((n + 1 : ℝ) ^ 4) := by
  simp only [Qser, PowerSeries.coeff_mk]
  split_ifs with h
  · subst h; norm_num
  · rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast]
    have h1 : (σ 3 n : ℝ) ≤ (n : ℝ) ^ 4 := sigma_le_pow_real 3 n
    have h2 : (n : ℝ) ^ 4 ≤ (n + 1 : ℝ) ^ 4 := by gcongr; linarith
    linarith

lemma coeff_Rser_norm_le (n : ℕ) :
    ‖((PowerSeries.coeff n Rser : ℤ) : ℂ)‖ ≤ 504 * ((n + 1 : ℝ) ^ 6) := by
  simp only [Rser, PowerSeries.coeff_mk]
  split_ifs with h
  · subst h; norm_num
  · rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_natCast]
    have h1 : (σ 5 n : ℝ) ≤ (n : ℝ) ^ 6 := sigma_le_pow_real 5 n
    have h2 : (n : ℝ) ^ 6 ≤ (n + 1 : ℝ) ^ 6 := by gcongr; linarith
    linarith

/-- Summability of `(n + 1)^k * r^n` for `0 ≤ r < 1`. -/
lemma summable_succ_pow_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => ((n + 1 : ℝ) ^ k) * r ^ n := by
  have h1 : Summable fun n : ℕ => ((n : ℝ) ^ k) * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr0])
  have h2 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ k) * r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr h1
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · have h3 := h2.mul_right r⁻¹
    refine h3.congr fun n => ?_
    push_cast
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]

/-- Explicit elementary bound `∑' n, (n + 1)^k * r^n ≤ k! / (1 - r)^(k + 1)` via `(n+1)^k ≤ k! C(n+k, k)`. -/
lemma pow_succ_le_factorial_mul_choose (k n : ℕ) :
    (n + 1) ^ k ≤ Nat.factorial k * Nat.choose (n + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : Nat.choose (n + (k + 1)) (k + 1) * (k + 1) =
        (n + k + 1) * Nat.choose (n + k) k := by
      rw [← Nat.add_assoc]
      exact (Nat.add_one_mul_choose_eq (n + k) k).symm
    have h1 : (n + 1) ^ (k + 1) = (n + 1) ^ k * (n + 1) := pow_succ (n + 1) k
    have h2 : Nat.factorial (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
        Nat.factorial k * (Nat.choose (n + (k + 1)) (k + 1) * (k + 1)) := by
      rw [Nat.factorial_succ]; ring
    rw [h1, h2, hch, ← mul_assoc]
    have h3 : (n + 1) ^ k * (n + 1) ≤ (Nat.factorial k * Nat.choose (n + k) k) * (n + k + 1) :=
      Nat.mul_le_mul ih (by omega)
    calc (n + 1) ^ k * (n + 1)
        ≤ Nat.factorial k * Nat.choose (n + k) k * (n + k + 1) := h3
      _ = Nat.factorial k * (n + k + 1) * Nat.choose (n + k) k := by ring

lemma tsum_choose_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (Nat.choose (n + k) k : ℝ) * r ^ n) ((1 - r)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    simpa using hasSum_geometric_of_lt_one hr0 hr1
  | succ k ih =>
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    have hsf_norm : Summable fun n : ℕ => ‖(Nat.choose (n + k) k : ℝ) * r ^ n‖ :=
      ih.summable.congr fun n => (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n))).symm
    have hsg_norm : Summable fun n : ℕ => ‖r ^ n‖ :=
      hg.summable.congr fun n => (Real.norm_of_nonneg (pow_nonneg hr0 n)).symm
    have hconv_sum : Summable fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Nat.choose (p.1 + k) k : ℝ) * r ^ p.1) * r ^ p.2 :=
      summable_sum_mul_antidiagonal_of_summable_norm'
        (f := fun n => (Nat.choose (n + k) k : ℝ) * r ^ n) (g := fun n => r ^ n)
        hsf_norm ih.summable hsg_norm hg.summable
    have hconv : HasSum (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Nat.choose (p.1 + k) k : ℝ) * r ^ p.1) * r ^ p.2)
        (((1 - r)⁻¹ ^ (k + 1)) * (1 - r)⁻¹) := by
      have hts := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (f := fun n => (Nat.choose (n + k) k : ℝ) * r ^ n) (g := fun n => r ^ n)
        hsf_norm hsg_norm
      rw [ih.tsum_eq, hg.tsum_eq] at hts
      rw [hts]
      exact hconv_sum.hasSum
    rw [← pow_succ] at hconv
    refine hconv.congr_fun fun n => ?_
    have hsum_eq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Nat.choose (p.1 + k) k : ℝ) * r ^ p.1) * r ^ p.2 =
        (∑ m ∈ Finset.range (n + 1), (Nat.choose (m + k) k : ℝ)) * r ^ n := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((Nat.choose (a + k) k : ℝ) * r ^ a) * r ^ b), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : m ≤ n)]
    rw [hsum_eq]
    congr 1
    clear hsum_eq hconv hconv_sum hsf_norm hsg_norm ih hg
    have hhockey : ∑ m ∈ Finset.range (n + 1), Nat.choose (m + k) k =
        Nat.choose (n + (k + 1)) (k + 1) := by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, show n + 1 + k = n + k + 1 by omega,
          show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.choose_succ_succ',
          show n + (k + 1) = n + k + 1 by omega]
        ring
    exact_mod_cast hhockey.symm

lemma tsum_succ_pow_mul_geom_le (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r ^ n ≤ (Nat.factorial k : ℝ) / (1 - r) ^ (k + 1) := by
  have h1 := tsum_choose_mul_geom k hr0 hr1
  have hsum : ∑' n : ℕ, ((Nat.factorial k : ℝ) * (Nat.choose (n + k) k : ℝ) * r ^ n) =
      (Nat.factorial k : ℝ) / (1 - r) ^ (k + 1) := by
    have hmul : HasSum (fun n : ℕ => (Nat.factorial k : ℝ) * ((Nat.choose (n + k) k : ℝ) * r ^ n))
        ((Nat.factorial k : ℝ) * (1 - r)⁻¹ ^ (k + 1)) := h1.mul_left _
    rw [div_eq_mul_inv, ← inv_pow]
    simpa [mul_assoc] using hmul.tsum_eq
  rw [← hsum]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_succ_pow_mul_geom k hr0 hr1)
    ((h1.summable.mul_left (Nat.factorial k : ℝ)).congr fun n => by ring)
  have hle : ((n + 1 : ℝ) ^ k) ≤ (Nat.factorial k : ℝ) * (Nat.choose (n + k) k : ℝ) := by
    exact_mod_cast pow_succ_le_factorial_mul_choose k n
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 n)

lemma summable_Pfun {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ((PowerSeries.coeff n Pser : ℤ) : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded (g := fun n => 24 * (((n + 1 : ℝ) ^ 2) * ‖q‖ ^ n))
    ((summable_succ_pow_mul_geom 2 (norm_nonneg q) hq).mul_left 24) fun n => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_Pser_norm_le n) (pow_nonneg (norm_nonneg q) n)

lemma summable_Qfun {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ((PowerSeries.coeff n Qser : ℤ) : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded (g := fun n => 240 * (((n + 1 : ℝ) ^ 4) * ‖q‖ ^ n))
    ((summable_succ_pow_mul_geom 4 (norm_nonneg q) hq).mul_left 240) fun n => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_Qser_norm_le n) (pow_nonneg (norm_nonneg q) n)

lemma summable_Rfun {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ((PowerSeries.coeff n Rser : ℤ) : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded (g := fun n => 504 * (((n + 1 : ℝ) ^ 6) * ‖q‖ ^ n))
    ((summable_succ_pow_mul_geom 6 (norm_nonneg q) hq).mul_left 504) fun n => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_Rser_norm_le n) (pow_nonneg (norm_nonneg q) n)

lemma norm_Pfun_le {q : ℂ} (hq : ‖q‖ < 1) : ‖Pfun q‖ ≤ 48 / (1 - ‖q‖) ^ 3 := by
  have h1 : ‖Pfun q‖ ≤ ∑' n : ℕ, ‖((PowerSeries.coeff n Pser : ℤ) : ℂ) * q ^ n‖ :=
    norm_tsum_le_tsum_norm (summable_Pfun hq).norm
  have h2 : ∑' n : ℕ, ‖((PowerSeries.coeff n Pser : ℤ) : ℂ) * q ^ n‖ ≤
      ∑' n : ℕ, 24 * (((n + 1 : ℝ) ^ 2) * ‖q‖ ^ n) :=
    Summable.tsum_le_tsum (fun n => by
      rw [norm_mul, norm_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coeff_Pser_norm_le n) (pow_nonneg (norm_nonneg q) n))
      (summable_Pfun hq).norm ((summable_succ_pow_mul_geom 2 (norm_nonneg q) hq).mul_left 24)
  have h3 := tsum_succ_pow_mul_geom_le 2 (norm_nonneg q) hq
  rw [tsum_mul_left] at h2
  calc ‖Pfun q‖ ≤ 24 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2) * ‖q‖ ^ n := h1.trans h2
    _ ≤ 24 * ((Nat.factorial 2 : ℝ) / (1 - ‖q‖) ^ 3) := by gcongr
    _ = 48 / (1 - ‖q‖) ^ 3 := by norm_num [Nat.factorial]; ring

lemma norm_Qfun_le {q : ℂ} (hq : ‖q‖ < 1) : ‖Qfun q‖ ≤ 5760 / (1 - ‖q‖) ^ 5 := by
  have h1 : ‖Qfun q‖ ≤ ∑' n : ℕ, ‖((PowerSeries.coeff n Qser : ℤ) : ℂ) * q ^ n‖ :=
    norm_tsum_le_tsum_norm (summable_Qfun hq).norm
  have h2 : ∑' n : ℕ, ‖((PowerSeries.coeff n Qser : ℤ) : ℂ) * q ^ n‖ ≤
      ∑' n : ℕ, 240 * (((n + 1 : ℝ) ^ 4) * ‖q‖ ^ n) :=
    Summable.tsum_le_tsum (fun n => by
      rw [norm_mul, norm_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coeff_Qser_norm_le n) (pow_nonneg (norm_nonneg q) n))
      (summable_Qfun hq).norm ((summable_succ_pow_mul_geom 4 (norm_nonneg q) hq).mul_left 240)
  have h3 := tsum_succ_pow_mul_geom_le 4 (norm_nonneg q) hq
  rw [tsum_mul_left] at h2
  calc ‖Qfun q‖ ≤ 240 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 4) * ‖q‖ ^ n := h1.trans h2
    _ ≤ 240 * ((Nat.factorial 4 : ℝ) / (1 - ‖q‖) ^ 5) := by gcongr
    _ = 5760 / (1 - ‖q‖) ^ 5 := by norm_num [Nat.factorial]; ring

lemma norm_Rfun_le {q : ℂ} (hq : ‖q‖ < 1) : ‖Rfun q‖ ≤ 362880 / (1 - ‖q‖) ^ 7 := by
  have h1 : ‖Rfun q‖ ≤ ∑' n : ℕ, ‖((PowerSeries.coeff n Rser : ℤ) : ℂ) * q ^ n‖ :=
    norm_tsum_le_tsum_norm (summable_Rfun hq).norm
  have h2 : ∑' n : ℕ, ‖((PowerSeries.coeff n Rser : ℤ) : ℂ) * q ^ n‖ ≤
      ∑' n : ℕ, 504 * (((n + 1 : ℝ) ^ 6) * ‖q‖ ^ n) :=
    Summable.tsum_le_tsum (fun n => by
      rw [norm_mul, norm_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coeff_Rser_norm_le n) (pow_nonneg (norm_nonneg q) n))
      (summable_Rfun hq).norm ((summable_succ_pow_mul_geom 6 (norm_nonneg q) hq).mul_left 504)
  have h3 := tsum_succ_pow_mul_geom_le 6 (norm_nonneg q) hq
  rw [tsum_mul_left] at h2
  calc ‖Rfun q‖ ≤ 504 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 6) * ‖q‖ ^ n := h1.trans h2
    _ ≤ 504 * ((Nat.factorial 6 : ℝ) / (1 - ‖q‖) ^ 7) := by gcongr
    _ = 362880 / (1 - ‖q‖) ^ 7 := by norm_num [Nat.factorial]; ring

private lemma norm_ofScalars_eq (c : ℕ → ℂ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c n‖ = ‖c n‖ := by
  rw [FormalMultilinearSeries.ofScalars, norm_smul]
  suffices h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ = 1 by rw [h1, mul_one]
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
    simp [List.prod_ofFn]
  · have h := ContinuousMultilinearMap.le_opNorm (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ)
      (fun _ => (1 : ℂ))
    simpa using h

/-- Helper: a power series `∑ c_n q^n` convergent on `{‖q‖ < 1}` has `HasFPowerSeriesOnBall` of radius `1`. -/
lemma hasFPowerSeriesOnBall_of_coeff_bound (c : ℕ → ℂ) (C : ℝ) (k : ℕ) (hC : 0 ≤ C)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n + 1 : ℝ) ^ k)) :
    HasFPowerSeriesOnBall (fun q : ℂ => ∑' n : ℕ, c n * q ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  have hrad : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    obtain ⟨r', hr', rfl⟩ : ∃ r' : NNReal, (r' : ℝ) < 1 ∧ (r' : ENNReal) = r := by
      refine ⟨r.toNNReal, ?_, ENNReal.coe_toNNReal (ne_top_of_lt hr)⟩
      exact_mod_cast ENNReal.toNNReal_lt_of_lt_coe hr
    have hr1 : (r' : ℝ) < 1 := hr'
    have hsum : Summable fun n : ℕ => C * (((n + 1 : ℝ) ^ k) * (r' : ℝ) ^ n) :=
      (summable_succ_pow_mul_geom k r'.coe_nonneg hr1).mul_left C
    have hbdd : BddAbove (Set.range fun n : ℕ => ‖c n‖ * (r' : ℝ) ^ n) := by
      refine ⟨∑' n : ℕ, C * (((n + 1 : ℝ) ^ k) * (r' : ℝ) ^ n), ?_⟩
      rintro _ ⟨n, rfl⟩
      calc ‖c n‖ * (r' : ℝ) ^ n ≤ C * ((n + 1 : ℝ) ^ k) * (r' : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (hc n) (pow_nonneg r'.coe_nonneg n)
        _ = C * (((n + 1 : ℝ) ^ k) * (r' : ℝ) ^ n) := by ring
        _ ≤ ∑' m : ℕ, C * (((m + 1 : ℝ) ^ k) * (r' : ℝ) ^ m) :=
            Summable.le_tsum hsum n fun m _ => by positivity
    obtain ⟨B, hB⟩ := hbdd
    refine FormalMultilinearSeries.le_radius_of_bound _ (max B 0) fun n => ?_
    rw [norm_ofScalars_eq]
    exact le_trans (hB ⟨n, rfl⟩) (le_max_left _ _)
  refine ⟨hrad, zero_lt_one, fun {y} hy => ?_⟩
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
  have hy1 : ‖y‖ < 1 := by exact_mod_cast hy
  have hs : Summable fun n : ℕ => c n * y ^ n := by
    refine Summable.of_norm_bounded (g := fun n => C * (((n + 1 : ℝ) ^ k) * ‖y‖ ^ n))
      ((summable_succ_pow_mul_geom k (norm_nonneg y) hy1).mul_left C) fun n => ?_
    rw [norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg y) n)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hs.hasSum

lemma hasFPowerSeriesOnBall_Pfun :
    HasFPowerSeriesOnBall Pfun
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((PowerSeries.coeff n Pser : ℤ) : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_of_coeff_bound _ 24 2 (by norm_num) coeff_Pser_norm_le

lemma hasFPowerSeriesOnBall_Qfun :
    HasFPowerSeriesOnBall Qfun
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((PowerSeries.coeff n Qser : ℤ) : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_of_coeff_bound _ 240 4 (by norm_num) coeff_Qser_norm_le

lemma hasFPowerSeriesOnBall_Rfun :
    HasFPowerSeriesOnBall Rfun
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((PowerSeries.coeff n Rser : ℤ) : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_of_coeff_bound _ 504 6 (by norm_num) coeff_Rser_norm_le

lemma analyticOnNhd_Pfun : AnalyticOnNhd ℂ Pfun (Metric.ball 0 1) := by
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  exact hasFPowerSeriesOnBall_Pfun.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hq)

lemma analyticOnNhd_Qfun : AnalyticOnNhd ℂ Qfun (Metric.ball 0 1) := by
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  exact hasFPowerSeriesOnBall_Qfun.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hq)

lemma analyticOnNhd_Rfun : AnalyticOnNhd ℂ Rfun (Metric.ball 0 1) := by
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  exact hasFPowerSeriesOnBall_Rfun.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hq)

/-- Helper: `‖cexp (2 * π * I * z)‖ < 1` for `z : ℍ`. -/
lemma norm_cexp_two_pi_I_lt_one (z : ℍ) : ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (z : ℂ)).re = -2 * Real.pi * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  have him : 0 < z.im := z.im_pos
  nlinarith

/-- Bridge: `Pfun (cexp (2πiz)) = E2 z`. -/
lemma Pfun_eq_E2 (z : ℍ) : Pfun (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) = E2 z := by
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ < 1 := norm_cexp_two_pi_I_lt_one z
  have hE2 := EisensteinSeries.hasSum_qExpansion_E2 (z := z)
  have hP := (summable_Pfun hq).hasSum
  have hEq : (fun m : ℕ => ((PowerSeries.coeff m Pser : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ m) =
      (fun m : ℕ => (if m = 0 then (1 : ℂ) else -24 * (σ 1 m : ℂ)) •
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ m) := by
    funext m
    simp only [Pser, PowerSeries.coeff_mk, smul_eq_mul]
    split_ifs <;> push_cast <;> rfl
  rw [Pfun]
  exact hP.unique (hEq ▸ hE2)

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h : bernoulli 6 = bernoulli' 6 := bernoulli_eq_bernoulli'_of_ne_one (by decide)
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  have hc : Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 := by decide
  rw [h, bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, h5, hc.1, hc.2.1, hc.2.2]

/-- Bridge: `Qfun (cexp (2πiz)) = E₄ z`. -/
lemma Qfun_eq_E₄ (z : ℍ) : Qfun (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) = E₄ z := by
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ < 1 := norm_cexp_two_pi_I_lt_one z
  have hE4 := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) z
  have hcoeff : (1 : ℂ) - (2 * (4 : ℕ) / (bernoulli 4 : ℂ)) *
      ∑' n : ℕ+, (σ (4 - 1) n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℤ) =
      1 + 240 * ∑' n : ℕ+, (σ 3 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := by
    rw [bernoulli_four_eq]
    have hp : ∀ n : ℕ+, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℤ) =
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := fun n => zpow_natCast _ _
    simp_rw [hp]
    push_cast
    ring
  unfold Qfun
  rw [(summable_Qfun hq).tsum_eq_zero_add]
  simp only [Qser, PowerSeries.coeff_mk, ↓reduceIte, Int.cast_one, pow_zero, mul_one]
  have hshift : ∑' n : ℕ, (((if n + 1 = 0 then (1 : ℤ) else 240 * (σ 3 (n + 1) : ℤ)) : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n + 1) =
      240 * ∑' n : ℕ+, (σ 3 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      (σ 3 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_assoc]
  rw [hshift]
  change _ = E (by simp : 3 ≤ 4) z
  rw [hE4]
  exact hcoeff.symm

/-- Bridge: `Rfun (cexp (2πiz)) = E₆ z`. -/
lemma Rfun_eq_E₆ (z : ℍ) : Rfun (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) = E₆ z := by
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ < 1 := norm_cexp_two_pi_I_lt_one z
  have hE6 := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) (by decide) z
  have hcoeff : (1 : ℂ) - (2 * (6 : ℕ) / (bernoulli 6 : ℂ)) *
      ∑' n : ℕ+, (σ (6 - 1) n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℤ) =
      1 - 504 * ∑' n : ℕ+, (σ 5 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := by
    rw [bernoulli_six_eq]
    have hp : ∀ n : ℕ+, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℤ) =
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := fun n => zpow_natCast _ _
    simp_rw [hp]
    push_cast
    ring
  unfold Rfun
  rw [(summable_Rfun hq).tsum_eq_zero_add]
  simp only [Rser, PowerSeries.coeff_mk, ↓reduceIte, Int.cast_one, pow_zero, mul_one]
  have hshift : ∑' n : ℕ, (((if n + 1 = 0 then (1 : ℤ) else -504 * (σ 5 (n + 1) : ℤ)) : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n + 1) =
      -(504 * ∑' n : ℕ+, (σ 5 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      (σ 5 n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n), ← neg_mul, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast, mul_assoc]
  rw [hshift, ← sub_eq_add_neg]
  change _ = E (by simp : 3 ≤ 6) z
  rw [hE6]
  exact hcoeff.symm

/-- `z = i ∈ ℍ` maps under `q(z) = exp(2πiz)` to `q0 = exp(-2π)`. -/
lemma cexp_two_pi_I_mul_I :
    Complex.exp (2 * Real.pi * Complex.I * (UpperHalfPlane.I : ℂ)) = (q0 : ℂ) := by
  unfold q0
  rw [UpperHalfPlane.coe_I, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination 2 * (Real.pi : ℂ) * Complex.I_sq

/-- `ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I`. -/
lemma S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp [UpperHalfPlane.coe_I]

/-- Special value `P(exp(-2π)) = 3 / π`. -/
theorem Pfun_q0 : Pfun (q0 : ℂ) = ((3 / Real.pi : ℝ) : ℂ) := by
  rw [← cexp_two_pi_I_mul_I, Pfun_eq_E2]
  have hG := EisensteinSeries.G2_S_transform UpperHalfPlane.I
  rw [S_smul_I, UpperHalfPlane.coe_I] at hG
  have hGval : G2 UpperHalfPlane.I = (Real.pi : ℂ) := by
    have h1 : G2 UpperHalfPlane.I = -(G2 UpperHalfPlane.I) + 2 * (Real.pi : ℂ) := by
      have hsq : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      rw [hsq] at hG
      have hdiv : -2 * (Real.pi : ℂ) * Complex.I / Complex.I = -2 * (Real.pi : ℂ) := by
        field_simp
      rw [hdiv] at hG
      linear_combination hG
    linear_combination h1 / 2
  have hE2def : E2 UpperHalfPlane.I = (1 / (2 * riemannZeta 2)) * G2 UpperHalfPlane.I := rfl
  rw [hE2def, hGval, riemannZeta_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  norm_num

/-- Special value `R(exp(-2π)) = 0`. -/
theorem Rfun_q0 : Rfun (q0 : ℂ) = 0 := by
  rw [← cexp_two_pi_I_mul_I, Rfun_eq_E₆]
  have hslash : (⇑E₆ ∣[(6 : ℤ)] ModularGroup.S) UpperHalfPlane.I = E₆ UpperHalfPlane.I := by
    have h := E₆.slash_action_eq' ModularGroup.S ⟨ModularGroup.S, rfl⟩
    exact congrFun h UpperHalfPlane.I
  rw [SlashInvariantForm.slash_S_apply] at hslash
  have hmk : UpperHalfPlane.mk _ UpperHalfPlane.I.im_inv_neg_coe_pos = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_I]
  rw [hmk, UpperHalfPlane.coe_I] at hslash
  have hI6 : ((Complex.I : ℂ) ^ (-6 : ℤ)) = -1 := by
    rw [zpow_neg, show (6 : ℤ) = (6 : ℕ) from rfl, zpow_natCast,
      show (Complex.I : ℂ) ^ 6 = ((Complex.I : ℂ) ^ 2) ^ 3 by ring, Complex.I_sq]
    norm_num
  rw [hI6] at hslash
  linear_combination -hslash / 2

/-- Special value `Q(exp(-2π)) = (Q0 : ℂ)` with `1 < Q0`. -/
theorem Qfun_q0_eq_real : Qfun (q0 : ℂ) = (Q0 : ℂ) ∧ 1 < Q0 := by
  have hsC := summable_Qfun norm_q0_lt_one
  have hsR : Summable fun n : ℕ => ((PowerSeries.coeff n Qser : ℤ) : ℝ) * q0 ^ n := by
    refine Summable.of_norm_bounded (g := fun n => 240 * (((n + 1 : ℝ) ^ 4) * q0 ^ n))
      ((summable_succ_pow_mul_geom 4 q0_pos.le q0_lt_one).mul_left 240) fun n => ?_
    have hc := coeff_Qser_norm_le n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos q0_pos, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg q0_pos.le n)
    simpa [Complex.norm_intCast] using hc
  constructor
  · unfold Qfun Q0
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; rfl
  · unfold Q0
    rw [hsR.tsum_eq_zero_add]
    have h0 : ((PowerSeries.coeff 0 Qser : ℤ) : ℝ) * q0 ^ 0 = 1 := by
      simp [Qser, PowerSeries.coeff_mk]
    rw [h0]
    have hs1 : Summable fun n : ℕ => ((PowerSeries.coeff (n + 1) Qser : ℤ) : ℝ) * q0 ^ (n + 1) :=
      hsR.comp_injective Nat.succ_injective
    have hnonneg : ∀ m : ℕ, 0 ≤ ((PowerSeries.coeff (m + 1) Qser : ℤ) : ℝ) * q0 ^ (m + 1) := fun m => by
      have hc : ((PowerSeries.coeff (m + 1) Qser : ℤ) : ℝ) = 240 * ((σ 3 (m + 1) : ℕ) : ℝ) := by
        simp [Qser, PowerSeries.coeff_mk]
      rw [hc]
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg q0_pos.le _)
    have hterm0 : 0 < ((PowerSeries.coeff 1 Qser : ℤ) : ℝ) * q0 ^ 1 := by
      have hc : ((PowerSeries.coeff 1 Qser : ℤ) : ℝ) = 240 := by
        simp [Qser, PowerSeries.coeff_mk, sigma_apply]
      rw [hc, pow_one]
      exact mul_pos (by norm_num) q0_pos
    have hle := Summable.le_tsum hs1 0 (fun m _ => hnonneg m)
    simp only [zero_add] at hle
    linarith

/-- Helper relating `q * deriv f q` to `normalizedDerivOfComplex (f ∘ q)`. -/
private lemma mul_deriv_comp_cexp {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (z : ℍ) :
    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) *
      deriv f (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) =
    Derivative.normalizedDerivOfComplex
      (fun w : ℍ => f (Complex.exp (2 * Real.pi * Complex.I * (w : ℂ)))) z := by
  set g : ℂ → ℂ := fun w => Complex.exp (2 * Real.pi * Complex.I * w)
  have hgz : g (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_cexp_two_pi_I_lt_one z
  have hdf : HasDerivAt f (deriv f (g (z : ℂ))) (g (z : ℂ)) :=
    (hf (g (z : ℂ)) hgz).differentiableAt.hasDerivAt
  have hdg : HasDerivAt g (2 * Real.pi * Complex.I * g (z : ℂ)) (z : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w) (2 * Real.pi * Complex.I) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    simpa [g, mul_comm] using h1.cexp
  have hcomp : HasDerivAt (f ∘ g) (deriv f (g (z : ℂ)) * (2 * Real.pi * Complex.I * g (z : ℂ))) (z : ℂ) :=
    hdf.comp (z : ℂ) hdg
  have hev : ((fun w : ℍ => f (g (w : ℂ))) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)] (f ∘ g) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hd_eq : deriv ((fun w : ℍ => f (g (w : ℂ))) ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      deriv f (g (z : ℂ)) * (2 * Real.pi * Complex.I * g (z : ℂ)) :=
    (hcomp.congr_of_eventuallyEq hev).deriv
  rw [Derivative.normalizedDerivOfComplex, hd_eq]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2piI]
  ring

private lemma exists_upperHalfPlane_cexp {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    ∃ z : ℍ, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = w := by
  set zc : ℂ := Complex.log w / (2 * Real.pi * Complex.I)
  have him : 0 < zc.im := by
    have hlog : (Complex.log w).re < 0 := by
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.mpr hw0) hw
    have hzc_im : zc.im = -(Complex.log w).re / (2 * Real.pi) := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      have heq : zc = Complex.log w * (-Complex.I) / ((2 * Real.pi : ℝ) : ℂ) := by
        unfold zc
        push_cast
        field_simp [Complex.I_ne_zero, hpi]
        rw [Complex.I_sq]
        ring
      rw [heq, Complex.div_ofReal_im]
      simp [Complex.mul_im]
    rw [hzc_im]
    exact div_pos (neg_pos.mpr hlog) (by positivity [Real.pi_pos])
  refine ⟨⟨zc, him⟩, ?_⟩
  change Complex.exp (2 * Real.pi * Complex.I * (Complex.log w / (2 * Real.pi * Complex.I))) = w
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hw0]

/-- Analytic Ramanujan ODE for `Pfun` on the open unit disk `‖q‖ < 1`. -/
theorem ramanujan_ode_Pfun {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv Pfun q = (Pfun q ^ 2 - Qfun q) / 12 := by
  have hdiff : AnalyticOnNhd ℂ (fun w => w * deriv Pfun w - (Pfun w ^ 2 - Qfun w) / 12)
      (Metric.ball 0 1) :=
    (analyticOnNhd_id.mul analyticOnNhd_Pfun.deriv).sub
      (((analyticOnNhd_Pfun.pow 2).sub analyticOnNhd_Qfun).div analyticOnNhd_const
        fun _ _ => by norm_num)
  have hzero_on_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      w * deriv Pfun w - (Pfun w ^ 2 - Qfun w) / 12 = 0 := by
    intro w hw hw0
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨z, hw_eq⟩ := exists_upperHalfPlane_cexp hw hw0
    rw [← hw_eq, mul_deriv_comp_cexp analyticOnNhd_Pfun z]
    have hfun : (fun u : ℍ => Pfun (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))) = E2 :=
      funext Pfun_eq_E2
    rw [hfun, Derivative.normalizedDerivOfComplex_E₂, Pfun_eq_E2 z, Qfun_eq_E₄ z]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hcont : ContinuousAt (fun w => w * deriv Pfun w - (Pfun w ^ 2 - Qfun w) / 12) 0 :=
      (hdiff 0 (by simp)).continuousAt
    have hlim : Tendsto (fun w => w * deriv Pfun w - (Pfun w ^ 2 - Qfun w) / 12) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one), self_mem_nhdsWithin]
        with w hw hw0
      exact (hzero_on_ne w hw hw0).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  · exact sub_eq_zero.mp (hzero_on_ne q (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq0)

/-- Analytic Ramanujan ODE for `Qfun` on the open unit disk `‖q‖ < 1`. -/
theorem ramanujan_ode_Qfun {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv Qfun q = (Pfun q * Qfun q - Rfun q) / 3 := by
  have hdiff : AnalyticOnNhd ℂ (fun w => w * deriv Qfun w - (Pfun w * Qfun w - Rfun w) / 3)
      (Metric.ball 0 1) :=
    (analyticOnNhd_id.mul analyticOnNhd_Qfun.deriv).sub
      (((analyticOnNhd_Pfun.mul analyticOnNhd_Qfun).sub analyticOnNhd_Rfun).div analyticOnNhd_const
        fun _ _ => by norm_num)
  have hzero_on_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      w * deriv Qfun w - (Pfun w * Qfun w - Rfun w) / 3 = 0 := by
    intro w hw hw0
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨z, hw_eq⟩ := exists_upperHalfPlane_cexp hw hw0
    rw [← hw_eq, mul_deriv_comp_cexp analyticOnNhd_Qfun z]
    have hfun : (fun u : ℍ => Qfun (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))) = ⇑E₄ :=
      funext Qfun_eq_E₄
    rw [hfun, Derivative.normalizedDerivOfComplex_E₄, Pfun_eq_E2 z, Qfun_eq_E₄ z, Rfun_eq_E₆ z]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hcont : ContinuousAt (fun w => w * deriv Qfun w - (Pfun w * Qfun w - Rfun w) / 3) 0 :=
      (hdiff 0 (by simp)).continuousAt
    have hlim : Tendsto (fun w => w * deriv Qfun w - (Pfun w * Qfun w - Rfun w) / 3) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one), self_mem_nhdsWithin]
        with w hw hw0
      exact (hzero_on_ne w hw hw0).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  · exact sub_eq_zero.mp (hzero_on_ne q (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq0)

/-- Analytic Ramanujan ODE for `Rfun` on the open unit disk `‖q‖ < 1`. -/
theorem ramanujan_ode_Rfun {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv Rfun q = (Pfun q * Rfun q - Qfun q ^ 2) / 2 := by
  have hdiff : AnalyticOnNhd ℂ (fun w => w * deriv Rfun w - (Pfun w * Rfun w - Qfun w ^ 2) / 2)
      (Metric.ball 0 1) :=
    (analyticOnNhd_id.mul analyticOnNhd_Rfun.deriv).sub
      (((analyticOnNhd_Pfun.mul analyticOnNhd_Rfun).sub (analyticOnNhd_Qfun.pow 2)).div
        analyticOnNhd_const fun _ _ => by norm_num)
  have hzero_on_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      w * deriv Rfun w - (Pfun w * Rfun w - Qfun w ^ 2) / 2 = 0 := by
    intro w hw hw0
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨z, hw_eq⟩ := exists_upperHalfPlane_cexp hw hw0
    rw [← hw_eq, mul_deriv_comp_cexp analyticOnNhd_Rfun z]
    have hfun : (fun u : ℍ => Rfun (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))) = ⇑E₆ :=
      funext Rfun_eq_E₆
    rw [hfun, Derivative.normalizedDerivOfComplex_E₆, Pfun_eq_E2 z, Qfun_eq_E₄ z, Rfun_eq_E₆ z]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hcont : ContinuousAt (fun w => w * deriv Rfun w - (Pfun w * Rfun w - Qfun w ^ 2) / 2) 0 :=
      (hdiff 0 (by simp)).continuousAt
    have hlim : Tendsto (fun w => w * deriv Rfun w - (Pfun w * Rfun w - Qfun w ^ 2) / 2) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one), self_mem_nhdsWithin]
        with w hw hw0
      exact (hzero_on_ne w hw hw0).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  · exact sub_eq_zero.mp (hzero_on_ne q (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq0)

/-- The formal operator `q d/dq` on `PowerSeries R`. -/
def thetaOp {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (n : R) * PowerSeries.coeff n f

lemma hasFPowerSeriesOnBall_mul_deriv {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1) :
    HasFPowerSeriesOnBall (fun q => q * deriv f q)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (n : ℂ) * c n) 0 1 := by
  have hrad : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ fun n => (n : ℂ) * c n).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    obtain ⟨r', hr', rfl⟩ : ∃ r' : NNReal, (r' : ℝ) < 1 ∧ (r' : ENNReal) = r := by
      refine ⟨r.toNNReal, ?_, ENNReal.coe_toNNReal (ne_top_of_lt hr)⟩
      exact_mod_cast ENNReal.toNNReal_lt_of_lt_coe hr
    have hr1 : (r' : ℝ) < 1 := hr'
    let s : NNReal := ⟨((r' : ℝ) + 1) / 2, by linarith [r'.coe_nonneg]⟩
    have hrs : (r' : ℝ) < (s : ℝ) := by change (r' : ℝ) < ((r' : ℝ) + 1) / 2; linarith
    have hs1 : (s : ℝ) < 1 := by change ((r' : ℝ) + 1) / 2 < 1; linarith
    have hs_lt : (s : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ c).radius :=
      lt_of_lt_of_le (by exact_mod_cast hs1) hf.r_le
    have hsumm := FormalMultilinearSeries.summable_norm_mul_pow _ hs_lt
    have hbdd : ∃ B : ℝ, ∀ n : ℕ, ‖c n‖ * (s : ℝ) ^ n ≤ B := by
      refine ⟨∑' n : ℕ, ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (s : ℝ) ^ n, fun n => ?_⟩
      rw [← norm_ofScalars_eq c n]
      exact Summable.le_tsum hsumm n fun m _ => by positivity
    obtain ⟨B, hB⟩ := hbdd
    have hspos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt r'.coe_nonneg hrs
    have hq_lt : (r' : ℝ) / (s : ℝ) < 1 := (div_lt_one hspos).mpr hrs
    have hq_nn : 0 ≤ (r' : ℝ) / (s : ℝ) := div_nonneg r'.coe_nonneg hspos.le
    have hsum_q := summable_succ_pow_mul_geom 1 hq_nn hq_lt
    let M : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ 1) * ((r' : ℝ) / (s : ℝ)) ^ n
    refine FormalMultilinearSeries.le_radius_of_bound _ (max B 0 * max M 0) fun n => ?_
    rw [norm_ofScalars_eq, norm_mul, Complex.norm_natCast]
    have h1 : (n : ℝ) * ((r' : ℝ) / (s : ℝ)) ^ n ≤ M := by
      calc (n : ℝ) * ((r' : ℝ) / (s : ℝ)) ^ n
          ≤ ((n + 1 : ℝ) ^ 1) * ((r' : ℝ) / (s : ℝ)) ^ n := by gcongr; simp
        _ ≤ M := Summable.le_tsum hsum_q n fun m _ => by positivity
    calc (n : ℝ) * ‖c n‖ * (r' : ℝ) ^ n
        = (‖c n‖ * (s : ℝ) ^ n) * ((n : ℝ) * ((r' : ℝ) / (s : ℝ)) ^ n) := by
          rw [div_pow]; field_simp [hspos.ne']
      _ ≤ max B 0 * max M 0 := mul_le_mul ((hB n).trans (le_max_left _ _))
          (h1.trans (le_max_left _ _)) (by positivity) (le_max_right _ _)
  refine ⟨hrad, zero_lt_one, fun {y} hy => ?_⟩
  have hy1 : ‖y‖ < 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    exact_mod_cast hy
  obtain ⟨r, hyr, hr1⟩ : ∃ r : ℝ, ‖y‖ < r ∧ r < 1 := ⟨(‖y‖ + 1) / 2, by linarith, by linarith⟩
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg y) hyr
  obtain ⟨s, hrs, hs1⟩ : ∃ s : NNReal, r < (s : ℝ) ∧ (s : ℝ) < 1 :=
    ⟨⟨(r + 1) / 2, by linarith⟩, by change r < (r + 1) / 2; linarith,
      by change (r + 1) / 2 < 1; linarith⟩
  have hs_lt : (s : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    lt_of_lt_of_le (by exact_mod_cast hs1) hf.r_le
  have hsumm_s := FormalMultilinearSeries.summable_norm_mul_pow _ hs_lt
  have hB : ∃ B : ℝ, ∀ n : ℕ, ‖c n‖ * (s : ℝ) ^ n ≤ B := by
    refine ⟨∑' n : ℕ, ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (s : ℝ) ^ n, fun n => ?_⟩
    rw [← norm_ofScalars_eq c n]
    exact Summable.le_tsum hsumm_s n fun m _ => by positivity
  obtain ⟨B, hB⟩ := hB
  have hspos : (0 : ℝ) < (s : ℝ) := lt_trans hrpos hrs
  have hu : Summable fun n : ℕ => (n : ℝ) * ‖c n‖ * r ^ (n - 1) := by
    have hq_lt : r / (s : ℝ) < 1 := (div_lt_one hspos).mpr hrs
    have hq_nn : 0 ≤ r / (s : ℝ) := div_nonneg hrpos.le hspos.le
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_succ_pow_mul_geom 1 hq_nn hq_lt).mul_left (max B 0 / r))
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_mul]
      positivity
    · simp only [Nat.add_sub_cancel]
      have hB' : ‖c (n + 1)‖ * (s : ℝ) ^ (n + 1) ≤ max B 0 := (hB (n + 1)).trans (le_max_left _ _)
      have hpow : r ^ n = (s : ℝ) ^ (n + 1) * (r / (s : ℝ)) ^ (n + 1) / r := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hspos.ne'), pow_succ, mul_div_cancel_right₀ _ hrpos.ne']
      calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * r ^ n
          = (‖c (n + 1)‖ * (s : ℝ) ^ (n + 1)) * (((n + 1 : ℕ) : ℝ) * (r / (s : ℝ)) ^ (n + 1)) / r := by
            rw [hpow]; ring
        _ ≤ max B 0 * (((n + 1 : ℕ) : ℝ) * (r / (s : ℝ)) ^ (n + 1)) / r := by gcongr
        _ = (max B 0 / r) * (((n + 1 : ℕ) : ℝ) * (r / (s : ℝ)) ^ (n + 1)) := by ring
        _ ≤ (max B 0 / r) * ((((n + 1 : ℕ) : ℝ) + 1) ^ 1 * (r / (s : ℝ)) ^ (n + 1)) := by
            gcongr; simp
  have hderiv : HasDerivAt (fun w : ℂ => ∑' n : ℕ, c n * w ^ n)
      (∑' n : ℕ, c n * ((n : ℂ) * y ^ (n - 1))) y := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n (w : ℂ) => c n * w ^ n)
      (g' := fun n (w : ℂ) => c n * ((n : ℂ) * w ^ (n - 1)))
      (t := Metric.ball (0 : ℂ) r) (y₀ := (0 : ℂ))
      hu Metric.isOpen_ball (convex_ball 0 r).isPreconnected
      (fun n w _ => (hasDerivAt_pow n w).const_mul (c n)) (fun n w hw => ?_)
      (Metric.mem_ball_self hrpos) ?_ (by simpa [Metric.mem_ball, dist_zero_right] using hyr)
    · rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc ‖c n‖ * ((n : ℝ) * ‖w‖ ^ (n - 1))
          = (n : ℝ) * ‖c n‖ * ‖w‖ ^ (n - 1) := by ring
        _ ≤ (n : ℝ) * ‖c n‖ * r ^ (n - 1) := by gcongr
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [zero_pow hn]
  have hfeq : f =ᶠ[𝓝 y] fun w : ℂ => ∑' n : ℕ, c n * w ^ n := by
    filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hy1)] with w hw
    rw [Metric.mem_ball] at hw
    have hw1 : ‖w‖ < 1 := by
      calc ‖w‖ = ‖(w - y) + y‖ := by ring_nf
        _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
        _ < (1 - ‖y‖) + ‖y‖ := by linarith [dist_eq_norm w y ▸ hw]
        _ = 1 := by ring
    have hw_eb : w ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact_mod_cast hw1
    have hsw : HasSum (fun n : ℕ => c n * w ^ n) (f w) := by
      have hh := hf.hasSum hw_eb
      rw [zero_add] at hh
      exact hh.congr_fun fun n => by simp [mul_comm]
    exact hsw.tsum_eq.symm
  have hdf : deriv f y = ∑' n : ℕ, c n * ((n : ℂ) * y ^ (n - 1)) :=
    (hderiv.congr_of_eventuallyEq hfeq).deriv
  have hs_y : Summable fun n : ℕ => c n * ((n : ℂ) * y ^ (n - 1)) := by
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc ‖c n‖ * ((n : ℝ) * ‖y‖ ^ (n - 1)) = (n : ℝ) * ‖c n‖ * ‖y‖ ^ (n - 1) := by ring
      _ ≤ (n : ℝ) * ‖c n‖ * r ^ (n - 1) := by gcongr
  have hmul_sum : HasSum (fun n : ℕ => y * (c n * ((n : ℂ) * y ^ (n - 1)))) (y * deriv f y) := by
    rw [hdf]
    exact hs_y.hasSum.mul_left y
  rw [zero_add]
  refine hmul_sum.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Product of two scalar power series on the open unit ball equals the Cauchy product series. -/
lemma hasFPowerSeriesOnBall_mul_scalars {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 1) :
    HasFPowerSeriesOnBall (fun q => f q * g q)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2) 0 1 := by
  have hrad : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ fun n =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    obtain ⟨r', hr', rfl⟩ : ∃ r' : NNReal, (r' : ℝ) < 1 ∧ (r' : ENNReal) = r := by
      refine ⟨r.toNNReal, ?_, ENNReal.coe_toNNReal (ne_top_of_lt hr)⟩
      exact_mod_cast ENNReal.toNNReal_lt_of_lt_coe hr
    have hr_lt_f : (r' : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      lt_of_lt_of_le (by exact_mod_cast hr') hf.r_le
    have hr_lt_g : (r' : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ b).radius :=
      lt_of_lt_of_le (by exact_mod_cast hr') hg.r_le
    let fa : ℕ → ℝ := fun n => ‖a n‖ * (r' : ℝ) ^ n
    let fb : ℕ → ℝ := fun n => ‖b n‖ * (r' : ℝ) ^ n
    have hsf' : Summable fa := by
      simpa [fa, norm_ofScalars_eq] using FormalMultilinearSeries.summable_norm_mul_pow _ hr_lt_f
    have hsg' : Summable fb := by
      simpa [fb, norm_ofScalars_eq] using FormalMultilinearSeries.summable_norm_mul_pow _ hr_lt_g
    have hsf_norm : Summable fun n : ℕ => ‖fa n‖ :=
      hsf'.congr fun n => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg _))).symm
    have hsg_norm : Summable fun n : ℕ => ‖fb n‖ :=
      hsg'.congr fun n => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg _))).symm
    have hconv_sum : Summable fun m : ℕ =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, fa p.1 * fb p.2 :=
      summable_sum_mul_antidiagonal_of_summable_norm' (f := fa) (g := fb) hsf_norm hsf' hsg_norm hsg'
    have hconv_eq : ∑' m : ℕ,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, fa p.1 * fb p.2 = (∑' n, fa n) * (∑' n, fb n) :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fa) (g := fb) hsf_norm hsg_norm).symm
    refine FormalMultilinearSeries.le_radius_of_bound _ (max ((∑' n, fa n) * (∑' n, fb n)) 0) fun n => ?_
    rw [norm_ofScalars_eq]
    have h1 : ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2‖ * (r' : ℝ) ^ n ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, fa p.1 * fb p.2 := by
      calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2‖ * (r' : ℝ) ^ n
          ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖a p.1 * b p.2‖) * (r' : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg r'.coe_nonneg n)
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖a p.1‖ * ‖b p.2‖ * (r' : ℝ) ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [norm_mul]
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, fa p.1 * fb p.2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            dsimp [fa, fb]
            rw [← hp, pow_add]; ring
    have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, fa p.1 * fb p.2 ≤
        (∑' m, fa m) * (∑' m, fb m) := by
      rw [← hconv_eq]
      exact Summable.le_tsum hconv_sum n fun m _ =>
        Finset.sum_nonneg fun p _ => mul_nonneg
          (mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg _))
          (mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg _))
    exact (h1.trans h2).trans (le_max_left _ _)
  refine ⟨hrad, zero_lt_one, fun {y} hy => ?_⟩
  rw [zero_add]
  have hy_lt_f : (‖y‖₊ : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    exact lt_of_lt_of_le hy hf.r_le
  have hy_lt_g : (‖y‖₊ : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ b).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    exact lt_of_lt_of_le hy hg.r_le
  have hsf : Summable fun n : ℕ => ‖a n * y ^ n‖ := by
    have := FormalMultilinearSeries.summable_norm_mul_pow (FormalMultilinearSeries.ofScalars ℂ a) hy_lt_f
    simpa [norm_ofScalars_eq, norm_mul, norm_pow] using this
  have hsg : Summable fun n : ℕ => ‖b n * y ^ n‖ := by
    have := FormalMultilinearSeries.summable_norm_mul_pow (FormalMultilinearSeries.ofScalars ℂ b) hy_lt_g
    simpa [norm_ofScalars_eq, norm_mul, norm_pow] using this
  have hsum_f : HasSum (fun n : ℕ => a n * y ^ n) (f y) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hf.hasSum hy
  have hsum_g : HasSum (fun n : ℕ => b n * y ^ n) (g y) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hg.hasSum hy
  have hprod_sum : Summable fun n : ℕ =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (a p.1 * y ^ p.1) * (b p.2 * y ^ p.2) :=
    summable_sum_mul_antidiagonal_of_summable_norm'
      (f := fun n => a n * y ^ n) (g := fun n => b n * y ^ n) hsf hsum_f.summable hsg hsum_g.summable
  have hprod_eq : ∑' n : ℕ,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (a p.1 * y ^ p.1) * (b p.2 * y ^ p.2) = f y * g y := by
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => a n * y ^ n) (g := fun n => b n * y ^ n) hsf hsg, hsum_f.tsum_eq, hsum_g.tsum_eq]
  have hprod : HasSum (fun n : ℕ =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (a p.1 * y ^ p.1) * (b p.2 * y ^ p.2)) (f y * g y) := by
    rw [← hprod_eq]
    exact hprod_sum.hasSum
  refine hprod.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

lemma hasFPowerSeriesOnBall_sub_scalars {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 1) :
    HasFPowerSeriesOnBall (fun q => f q - g q)
      (FormalMultilinearSeries.ofScalars ℂ fun n => a n - b n) 0 1 := by
  have hsub := hf.sub hg
  convert hsub using 1
  ext n
  simp

/-- Formal power-series Ramanujan ODEs in `PowerSeries ℤ`. -/
theorem ramanujan_ode_Pser : 12 * thetaOp Pser = Pser ^ 2 - Qser := by
  ext n
  suffices hC : ((PowerSeries.coeff n (12 * thetaOp Pser) : ℤ) : ℂ) =
      ((PowerSeries.coeff n (Pser ^ 2 - Qser) : ℤ) : ℂ) by exact_mod_cast hC
  have hLHS : HasFPowerSeriesOnBall (fun q => 12 * (q * deriv Pfun q))
      (FormalMultilinearSeries.ofScalars ℂ fun m =>
        ((PowerSeries.coeff m (12 * thetaOp Pser) : ℤ) : ℂ)) 0 1 := by
    have h1 := (hasFPowerSeriesOnBall_mul_deriv hasFPowerSeriesOnBall_Pfun).const_smul (c := (12 : ℂ))
    convert h1 using 1
    ext m
    simp [thetaOp]
  have hRHS : HasFPowerSeriesOnBall (fun q => Pfun q ^ 2 - Qfun q)
      (FormalMultilinearSeries.ofScalars ℂ fun m =>
        ((PowerSeries.coeff m (Pser ^ 2 - Qser) : ℤ) : ℂ)) 0 1 := by
    have hsub := hasFPowerSeriesOnBall_sub_scalars
      (hasFPowerSeriesOnBall_mul_scalars hasFPowerSeriesOnBall_Pfun hasFPowerSeriesOnBall_Pfun)
      hasFPowerSeriesOnBall_Qfun
    convert hsub using 1
    · funext q; ring
    · ext m
      simp [pow_two, PowerSeries.coeff_mul]
  have hfun : ∀ q ∈ Metric.ball (0 : ℂ) 1, 12 * (q * deriv Pfun q) = Pfun q ^ 2 - Qfun q := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    rw [ramanujan_ode_Pfun hq]; ring
  have heq := HasFPowerSeriesAt.eq_formalMultilinearSeries
    (hLHS.hasFPowerSeriesAt.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hfun))
    hRHS.hasFPowerSeriesAt
  have hcoeff := congrArg (fun S => S n (fun _ => (1 : ℂ))) heq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hcoeff

theorem ramanujan_ode_Qser : 3 * thetaOp Qser = Pser * Qser - Rser := by
  ext n
  suffices hC : ((PowerSeries.coeff n (3 * thetaOp Qser) : ℤ) : ℂ) =
      ((PowerSeries.coeff n (Pser * Qser - Rser) : ℤ) : ℂ) by exact_mod_cast hC
  have hLHS : HasFPowerSeriesOnBall (fun q => 3 * (q * deriv Qfun q))
      (FormalMultilinearSeries.ofScalars ℂ fun m =>
        ((PowerSeries.coeff m (3 * thetaOp Qser) : ℤ) : ℂ)) 0 1 := by
    have h1 := (hasFPowerSeriesOnBall_mul_deriv hasFPowerSeriesOnBall_Qfun).const_smul (c := (3 : ℂ))
    convert h1 using 1
    ext m
    simp [thetaOp]
  have hRHS : HasFPowerSeriesOnBall (fun q => Pfun q * Qfun q - Rfun q)
      (FormalMultilinearSeries.ofScalars ℂ fun m =>
        ((PowerSeries.coeff m (Pser * Qser - Rser) : ℤ) : ℂ)) 0 1 := by
    have hsub := hasFPowerSeriesOnBall_sub_scalars
      (hasFPowerSeriesOnBall_mul_scalars hasFPowerSeriesOnBall_Pfun hasFPowerSeriesOnBall_Qfun)
      hasFPowerSeriesOnBall_Rfun
    convert hsub using 1
    ext m
    simp [PowerSeries.coeff_mul]
  have hfun : ∀ q ∈ Metric.ball (0 : ℂ) 1, 3 * (q * deriv Qfun q) = Pfun q * Qfun q - Rfun q := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    rw [ramanujan_ode_Qfun hq]; ring
  have heq := HasFPowerSeriesAt.eq_formalMultilinearSeries
    (hLHS.hasFPowerSeriesAt.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hfun))
    hRHS.hasFPowerSeriesAt
  have hcoeff := congrArg (fun S => S n (fun _ => (1 : ℂ))) heq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hcoeff

theorem ramanujan_ode_Rser : 2 * thetaOp Rser = Pser * Rser - Qser ^ 2 := by
  ext n
  suffices hC : ((PowerSeries.coeff n (2 * thetaOp Rser) : ℤ) : ℂ) =
      ((PowerSeries.coeff n (Pser * Rser - Qser ^ 2) : ℤ) : ℂ) by exact_mod_cast hC
  have hLHS : HasFPowerSeriesOnBall (fun q => 2 * (q * deriv Rfun q))
      (FormalMultilinearSeries.ofScalars ℂ fun m =>
        ((PowerSeries.coeff m (2 * thetaOp Rser) : ℤ) : ℂ)) 0 1 := by
    have h1 := (hasFPowerSeriesOnBall_mul_deriv hasFPowerSeriesOnBall_Rfun).const_smul (c := (2 : ℂ))
    convert h1 using 1
    ext m
    simp [thetaOp]
  have hRHS : HasFPowerSeriesOnBall (fun q => Pfun q * Rfun q - Qfun q ^ 2)
      (FormalMultilinearSeries.ofScalars ℂ fun m =>
        ((PowerSeries.coeff m (Pser * Rser - Qser ^ 2) : ℤ) : ℂ)) 0 1 := by
    have hsub := hasFPowerSeriesOnBall_sub_scalars
      (hasFPowerSeriesOnBall_mul_scalars hasFPowerSeriesOnBall_Pfun hasFPowerSeriesOnBall_Rfun)
      (hasFPowerSeriesOnBall_mul_scalars hasFPowerSeriesOnBall_Qfun hasFPowerSeriesOnBall_Qfun)
    convert hsub using 1
    · funext q; ring
    · ext m
      simp [pow_two, PowerSeries.coeff_mul]
  have hfun : ∀ q ∈ Metric.ball (0 : ℂ) 1, 2 * (q * deriv Rfun q) = Pfun q * Rfun q - Qfun q ^ 2 := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    rw [ramanujan_ode_Rfun hq]; ring
  have heq := HasFPowerSeriesAt.eq_formalMultilinearSeries
    (hLHS.hasFPowerSeriesAt.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hfun))
    hRHS.hasFPowerSeriesAt
  have hcoeff := congrArg (fun S => S n (fun _ => (1 : ℂ))) heq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hcoeff

/-- Constant and linear coefficients of `Qser ^ 3 - Rser ^ 2 = 1728 q + O(q^2)`. -/
lemma Delta_ser_coeff_zero : PowerSeries.coeff 0 (Qser ^ 3 - Rser ^ 2) = 0 := by
  simp [Qser, Rser, pow_succ, PowerSeries.coeff_zero_eq_constantCoeff]

lemma Delta_ser_coeff_one : PowerSeries.coeff 1 (Qser ^ 3 - Rser ^ 2) = 1728 := by
  have hQ0 : PowerSeries.coeff 0 Qser = 1 := by simp [Qser]
  have hQ1 : PowerSeries.coeff 1 Qser = 240 := by simp [Qser, sigma_apply]
  have hR0 : PowerSeries.coeff 0 Rser = 1 := by simp [Rser]
  have hR1 : PowerSeries.coeff 1 Rser = -504 := by simp [Rser, sigma_apply]
  rw [map_sub, pow_succ, pow_two, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hQ2_0 : PowerSeries.coeff 0 (Qser * Qser) = 1 := by
    rw [PowerSeries.coeff_mul]; simp [hQ0]
  have hQ2_1 : PowerSeries.coeff 1 (Qser * Qser) = 480 := by
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hQ0, hQ1]
  simp [Finset.Nat.antidiagonal_succ, hQ2_0, hQ2_1, hQ0, hQ1, hR0, hR1]

end
end Nesterenko1996
