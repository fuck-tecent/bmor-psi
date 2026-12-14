import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.ComparisonMainTerm

/-!
# Module 7F: Heath-Brown K=3 Bilinear Decomposition, Coefficient Bounds, and Dyadic Type I/II Split

This module establishes the algebraic and analytic decomposition of the Heath-Brown K = 3
convolution terms into Type I and Type II bilinear sums:

1. General bilinear-sum identity: weightedSum X w (f * g) = bilinearSum X w f g, and
   cutoff splitting bilinearSum_split_cutoff into small-m (Type I) and large-m (Type II).
2. Explicit j = 2 and j = 3 Heath-Brown decompositions with support cutoffs
   (truncMoebius z ^ 2 vanishes above z^2, truncMoebius z ^ 3 vanishes above z^3).
3. Pointwise divisor-function bounds for |truncMoebius z n|, |(truncMoebius z ^ 2) n|,
   and |(zetaR * logArith) n|.
4. Smooth-vs-rough splitting of the j = 1 comparison difference sum and dyadic block
   decomposition of general bilinear sums on [U, V].
-/

namespace HeathBrown2001

/-! ## Section 1: Bilinear Sum Identity and Cutoff Split -/

/-- General integer bilinear sum on m * k <= X:
      bilinearSum X w alpha beta = sum_{m=1}^X sum_{k=1}^{X/m} alpha(m) * beta(k) * w(m * k). -/
def bilinearSum (X : ℕ) (w α β : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)

/-- Exact identity rewriting a weighted Dirichlet convolution sum on [1, X] as a bilinear sum:
      weightedSum X w (f * g) = bilinearSum X w f g. -/
theorem weightedSum_mul_eq_bilinearSum (X : ℕ) (w : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    weightedSum X w (fun n => (f * g) n) = bilinearSum X w (fun m => f m) (fun k => g k) := by
  unfold weightedSum bilinearSum
  have h1 : ∑ n ∈ Finset.Icc 1 X, w n * (f * g) n =
      ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 * w n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [h1]
  have hleft : ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 * w n =
      ∑ x ∈ (Finset.Icc 1 X).sigma (fun n => n.divisorsAntidiagonal),
        f x.2.1 * g x.2.2 * w x.1 := by
    rw [Finset.sum_sigma']
  have hright : ∑ m ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / m), f m * g k * w (m * k) =
      ∑ x ∈ (Finset.Icc 1 X).sigma (fun m => Finset.Icc 1 (X / m)),
        f x.1 * g x.2 * w (x.1 * x.2) := by
    rw [Finset.sum_sigma']
  rw [hleft, hright]
  refine Finset.sum_bij (fun x _ => (⟨x.2.1, x.2.2⟩ : Sigma (fun _ : ℕ => ℕ))) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    rcases hx with ⟨⟨hx1, hxX⟩, hmul, hx0⟩
    have hm1 : 1 ≤ x.2.1 := by
      by_contra h
      have hm0 : x.2.1 = 0 := by omega
      rw [hm0, zero_mul] at hmul
      exact hx0 hmul.symm
    have hk1 : 1 ≤ x.2.2 := by
      by_contra h
      have hk0 : x.2.2 = 0 := by omega
      rw [hk0, mul_zero] at hmul
      exact hx0 hmul.symm
    have hmX : x.2.1 ≤ X := by
      have : x.2.1 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hkXm : x.2.2 ≤ X / x.2.1 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [mul_comm]
      omega
    exact ⟨⟨hm1, hmX⟩, ⟨hk1, hkXm⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
    cases x₁ with
    | mk n₁ p₁ =>
      cases x₂ with
      | mk n₂ p₂ =>
        cases p₁ with
        | mk m₁ k₁ =>
          cases p₂ with
          | mk m₂ k₂ =>
            dsimp at heq hx₁ hx₂
            rcases heq with ⟨rfl, rfl⟩
            have hn : n₁ = n₂ := by rw [← hx₁.2.1, ← hx₂.2.1]
            subst hn
            rfl
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    rcases hy with ⟨⟨hm1, hmX⟩, ⟨hk1, hkXm⟩⟩
    have hprod_le : y.1 * y.2 ≤ X := by
      have h1 := (Nat.le_div_iff_mul_le (by omega)).mp hkXm
      rwa [mul_comm] at h1
    have hprod_pos : 1 ≤ y.1 * y.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hprod_pos, hprod_le⟩, trivial, by omega⟩
  · intro x hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    rw [hx.2.1]

/-- Splits bilinearSum X w alpha beta at cutoff D into m <= min X D and D + 1 <= m <= X. -/
theorem bilinearSum_split_cutoff (X D : ℕ) (w α β : ℕ → ℝ) :
    bilinearSum X w α β =
      (∑ m ∈ Finset.Icc 1 (min X D), ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)) +
      (∑ m ∈ Finset.Icc (D + 1) X, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)) := by
  unfold bilinearSum
  let f : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)
  change ∑ m ∈ Finset.Icc 1 X, f m =
    (∑ m ∈ Finset.Icc 1 (min X D), f m) + ∑ m ∈ Finset.Icc (D + 1) X, f m
  have hunion : Finset.Icc 1 X = Finset.Icc 1 (min X D) ∪ Finset.Icc (D + 1) X := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (min X D)) (Finset.Icc (D + 1) X) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Rewrites the inner sum of a Type I slice over multiples of m in [1, X]. -/
theorem sum_Icc_div_eq_filter_dvd (X m : ℕ) (hm : 1 ≤ m) (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (X / m), h (m * k) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m ∣ n), h n := by
  refine Finset.sum_bij (fun k _ => m * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    have hprod_le : m * k ≤ X := by
      have h1 := (Nat.le_div_iff_mul_le (by omega)).mp hk.2
      rwa [mul_comm] at h1
    have hprod_pos : 1 ≤ m * k := Nat.mul_pos (by omega) (by omega)
    exact ⟨⟨hprod_pos, hprod_le⟩, dvd_mul_right m k⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hn1
      omega
    have hkX : k ≤ X / m := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [mul_comm]
      exact hnX
    exact ⟨hk1, hkX⟩
  · intro _ _
    rfl

/-! ## Section 2: Support Cutoffs and Pointwise Coefficient Bounds -/

lemma card_divisorsAntidiagonal_eq (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    rw [Nat.mem_divisors]
    exact ⟨⟨p.2, hp.1.symm⟩, hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    have hp1_pos : 0 < p₁.1 := by
      by_contra h
      have h0 : p₁.1 = 0 := by omega
      rw [h0, zero_mul] at hp₁
      exact hp₁.2 hp₁.1.symm
    have heq2 : p₁.2 = p₂.2 := by
      have hm : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [hp₁.1, ← hp₂.1, heq]
      exact Nat.eq_of_mul_eq_mul_left hp1_pos hm
    exact Prod.ext heq heq2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd.1 with ⟨k, hk⟩
    refine ⟨(d, k), ?_, rfl⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨hk.symm, hd.2⟩

lemma abs_truncMoebius_le_one (z n : ℕ) : |truncMoebius z n| ≤ 1 := by
  unfold truncMoebius
  dsimp
  split_ifs
  · exact abs_moebius_le_one n
  · simp

lemma truncMoebius_eq_zero_of_gt {z n : ℕ} (hn : z < n) : truncMoebius z n = 0 := by
  unfold truncMoebius
  dsimp
  have hnot : ¬ (n ≤ z) := by omega
  simp [hnot]

lemma truncMoebius_sq_eq_zero_of_gt {z n : ℕ} (hn : z ^ 2 < n) :
    (truncMoebius z ^ 2) n = 0 := by
  rw [sq, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1 : z < p.1
  · rw [truncMoebius_eq_zero_of_gt h1, zero_mul]
  · have h2 : z < p.2 := by
      by_contra h2'
      have hp1 : p.1 ≤ z := by omega
      have hp2 : p.2 ≤ z := by omega
      have : p.1 * p.2 ≤ z * z := Nat.mul_le_mul hp1 hp2
      rw [hmul, ← sq] at this
      omega
    rw [truncMoebius_eq_zero_of_gt h2, mul_zero]

lemma truncMoebius_cube_eq_zero_of_gt {z n : ℕ} (hn : z ^ 3 < n) :
    (truncMoebius z ^ 3) n = 0 := by
  have hpow : truncMoebius z ^ 3 = truncMoebius z ^ 2 * truncMoebius z := by ring
  rw [hpow, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1 : z ^ 2 < p.1
  · rw [truncMoebius_sq_eq_zero_of_gt h1, zero_mul]
  · have h2 : z < p.2 := by
      by_contra h2'
      have hp1 : p.1 ≤ z ^ 2 := by omega
      have hp2 : p.2 ≤ z := by omega
      have : p.1 * p.2 ≤ z ^ 2 * z := Nat.mul_le_mul hp1 hp2
      have h3 : z ^ 2 * z = z ^ 3 := by ring
      rw [hmul, h3] at this
      omega
    rw [truncMoebius_eq_zero_of_gt h2, mul_zero]

lemma abs_truncMoebius_sq_le_card_divisors (z n : ℕ) :
    |(truncMoebius z ^ 2) n| ≤ (n.divisors.card : ℝ) := by
  rw [sq, ArithmeticFunction.mul_apply]
  calc |∑ p ∈ n.divisorsAntidiagonal, truncMoebius z p.1 * truncMoebius z p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal, |truncMoebius z p.1 * truncMoebius z p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [abs_mul]
        have h1 := abs_truncMoebius_le_one z p.1
        have h2 := abs_truncMoebius_le_one z p.2
        have h1nn : 0 ≤ |truncMoebius z p.1| := abs_nonneg _
        have h2nn : 0 ≤ |truncMoebius z p.2| := abs_nonneg _
        nlinarith
    _ = (n.divisorsAntidiagonal.card : ℝ) := by simp
    _ = (n.divisors.card : ℝ) := by
        rw [card_divisorsAntidiagonal_eq]

lemma abs_zetaR_mul_logArith_le (n : ℕ) (hn : 1 ≤ n) :
    |(zetaR * logArith) n| ≤ (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ p ∈ n.divisorsAntidiagonal, zetaR p.1 * logArith p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal, |zetaR p.1 * logArith p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, Real.log (n : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp1 : 1 ≤ p.1 := by
          by_contra h
          have : p.1 = 0 := by omega
          rw [this, zero_mul] at hmul; omega
        have hp2 : 1 ≤ p.2 := by
          by_contra h
          have : p.2 = 0 := by omega
          rw [this, mul_zero] at hmul; omega
        have hp2_le : p.2 ≤ n := by
          have : p.2 ≤ p.1 * p.2 := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hz : zetaR p.1 = 1 := by
          unfold zetaR; dsimp; simp [show p.1 ≠ 0 by omega]
        have hl : logArith p.2 = Real.log (p.2 : ℝ) := by
          unfold logArith; dsimp; simp [show p.2 ≠ 0 by omega]
        rw [hz, one_mul, hl, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp2))]
        exact Real.log_le_log (by exact_mod_cast hp2) (by exact_mod_cast hp2_le)
    _ = (n.divisorsAntidiagonal.card : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
        rw [card_divisorsAntidiagonal_eq]

/-! ## Section 3: Explicit j = 2 and j = 3 Heath-Brown Type I / Type II Splits -/

/-- Exact Type I / Type II cutoff split of the j = 2 Heath-Brown term at modulus D:
      weightedSum X w (zetaR * logArith * truncMoebius z ^ 2)
        = TypeI(d <= min X D) + TypeII(D < d <= min X (z^2)). -/
theorem j2_term_split_cutoff (X z D : ℕ) (w : ℕ → ℝ) :
    weightedSum X w (fun n => (zetaR * logArith * truncMoebius z ^ 2) n) =
      (∑ d ∈ Finset.Icc 1 (min X D),
        ∑ k ∈ Finset.Icc 1 (X / d),
          (truncMoebius z ^ 2) d * (zetaR * logArith) k * w (d * k)) +
      (∑ d ∈ Finset.Icc (D + 1) (min X (z ^ 2)),
        ∑ k ∈ Finset.Icc 1 (X / d),
          (truncMoebius z ^ 2) d * (zetaR * logArith) k * w (d * k)) := by
  have hcomm : zetaR * logArith * truncMoebius z ^ 2 =
      truncMoebius z ^ 2 * (zetaR * logArith) := by ring
  rw [hcomm, weightedSum_mul_eq_bilinearSum, bilinearSum_split_cutoff X D]
  congr 1
  have hsub : Finset.Icc (D + 1) (min X (z ^ 2)) ⊆ Finset.Icc (D + 1) X := by
    intro d hd
    simp only [Finset.mem_Icc] at hd ⊢
    exact ⟨hd.1, le_trans hd.2 (min_le_left _ _)⟩
  symm
  refine Finset.sum_subset hsub (fun d hd hnot => ?_)
  simp only [Finset.mem_Icc] at hd hnot
  have hgt : z ^ 2 < d := by omega
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [truncMoebius_sq_eq_zero_of_gt hgt, zero_mul, zero_mul]

/-- Exact Type I / Type II cutoff split of the j = 3 Heath-Brown term at modulus D:
      weightedSum X w (zetaR^2 * logArith * truncMoebius z ^ 3)
        = TypeI(d <= min X D) + TypeII(D < d <= min X (z^3)). -/
theorem j3_term_split_cutoff (X z D : ℕ) (w : ℕ → ℝ) :
    weightedSum X w (fun n => (zetaR ^ 2 * logArith * truncMoebius z ^ 3) n) =
      (∑ d ∈ Finset.Icc 1 (min X D),
        ∑ k ∈ Finset.Icc 1 (X / d),
          (truncMoebius z ^ 3) d * (zetaR ^ 2 * logArith) k * w (d * k)) +
      (∑ d ∈ Finset.Icc (D + 1) (min X (z ^ 3)),
        ∑ k ∈ Finset.Icc 1 (X / d),
          (truncMoebius z ^ 3) d * (zetaR ^ 2 * logArith) k * w (d * k)) := by
  have hcomm : zetaR ^ 2 * logArith * truncMoebius z ^ 3 =
      truncMoebius z ^ 3 * (zetaR ^ 2 * logArith) := by ring
  rw [hcomm, weightedSum_mul_eq_bilinearSum, bilinearSum_split_cutoff X D]
  congr 1
  have hsub : Finset.Icc (D + 1) (min X (z ^ 3)) ⊆ Finset.Icc (D + 1) X := by
    intro d hd
    simp only [Finset.mem_Icc] at hd ⊢
    exact ⟨hd.1, le_trans hd.2 (min_le_left _ _)⟩
  symm
  refine Finset.sum_subset hsub (fun d hd hnot => ?_)
  simp only [Finset.mem_Icc] at hd hnot
  have hgt : z ^ 3 < d := by omega
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [truncMoebius_cube_eq_zero_of_gt hgt, zero_mul, zero_mul]

/-! ## Section 4: Smooth-vs-Rough Split of j = 1 and Dyadic Bilinear Decomposition -/

/-- Splits the j = 1 Heath-Brown comparison difference sum over d in [1, z] into
    smooth moduli d | primorial Y and rough moduli not (d | primorial Y). -/
theorem j1_diff_split_smooth_rough (N Y z : ℕ) :
    weightedSum (3 * N ^ 3) (compDiffWeight N Y)
      (fun n => (logArith * truncMoebius z) n) =
    (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ primorial Y),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          compDiffWeight N Y n * Real.log ((n / d : ℕ) : ℝ)) +
    (∑ d ∈ (Finset.Icc 1 z).filter (fun d => ¬ d ∣ primorial Y),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          compDiffWeight N Y n * Real.log ((n / d : ℕ) : ℝ)) := by
  rw [j1_diff_term_eq_typeI_sum]
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 z) (fun d => d ∣ primorial Y) _).symm

/-- Dyadic block decomposition of a bilinear sum on [1, V] via Module 5B's dyadicBlock. -/
theorem bilinearSum_eq_sum_dyadic (X V : ℕ) (w α β : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 V, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)) =
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 V),
        ∑ m ∈ dyadicBlock V j, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k) :=
  sum_Icc_eq_sum_dyadicBlock V (fun m => ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k))

/-- Dyadic triangle-inequality bound for a bilinear sum on [1, V]. -/
theorem abs_bilinearSum_le_sum_dyadic (X V : ℕ) (w α β : ℕ → ℝ) :
    |∑ m ∈ Finset.Icc 1 V, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)| ≤
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 V),
        |∑ m ∈ dyadicBlock V j, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)| := by
  rw [bilinearSum_eq_sum_dyadic]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Bounds any bilinear sum supported on m in [U, V] by summing the absolute values of
    the dyadic blocks overlapping [U, V]. -/
theorem abs_bilinearSum_Icc_le_sum_dyadic (X U V : ℕ) (hU : 1 ≤ U) (w α β : ℕ → ℝ) :
    |∑ m ∈ Finset.Icc U V, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)| ≤
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 V),
        |∑ m ∈ (dyadicBlock V j).filter (fun m => U ≤ m),
          ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)| := by
  let g : ℕ → ℝ := fun m =>
    if U ≤ m then ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k) else 0
  have heq : ∑ m ∈ Finset.Icc U V, ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k) =
      ∑ m ∈ Finset.Icc 1 V, g m := by
    have hfilt : Finset.Icc U V = (Finset.Icc 1 V).filter (fun m => U ≤ m) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [hfilt, Finset.sum_filter]
  rw [heq, sum_Icc_eq_sum_dyadicBlock V g]
  calc |∑ j ∈ Finset.Icc 0 (Nat.log 2 V), ∑ m ∈ dyadicBlock V j, g m|
      ≤ ∑ j ∈ Finset.Icc 0 (Nat.log 2 V), |∑ m ∈ dyadicBlock V j, g m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.Icc 0 (Nat.log 2 V),
          |∑ m ∈ (dyadicBlock V j).filter (fun m => U ≤ m),
            ∑ k ∈ Finset.Icc 1 (X / m), α m * β k * w (m * k)| := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1
        rw [Finset.sum_filter]

end HeathBrown2001
