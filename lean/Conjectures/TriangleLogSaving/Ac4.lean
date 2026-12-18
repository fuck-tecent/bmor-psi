import Mathlib

namespace Conjectures.TriangleLogSaving.Ac4Aux

open scoped Classical

private lemma inv_two_pow_sum_le (s : Finset ℕ) :
    (∑ i ∈ s, (1 : ℝ) / (2 : ℝ) ^ i) ≤ 2 := by
  by_cases hs : s.Nonempty
  · set M := s.max' hs
    have hsub : s ⊆ Finset.range (M + 1) := by
      intro i hi
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' s i hi)
    have h1 : (∑ i ∈ s, (1 : ℝ) / (2 : ℝ) ^ i) ≤
        ∑ i ∈ Finset.range (M + 1), (1 : ℝ) / (2 : ℝ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∀ k : ℕ, (∑ i ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ i) = 2 - 2 / (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [h2 (M + 1)] at h1
    have hpos : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (M + 1) := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

private lemma sum_vonMangoldt_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) ≤ 6 * (N : ℝ) := by
  have hpsi : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    simp only [Nat.floor_natCast]
    have hsp : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [← hpsi]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma two_mul_L_eq_conv (z : ℕ → ℝ) (n h : ℕ) (h2h : 2 * h ≤ n) :
    let S : ℕ → ℝ := fun m => ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 (m - a), z a * z b
    let Z : ℤ → ℝ := fun a => if 1 ≤ a then z a.toNat else 0
    let D : ℤ → ℝ := fun x => ∑ a ∈ Finset.Ioc (x - (h : ℤ)) x, Z a
    (∑ j ∈ Finset.range h, (S (n - j) - S (n - h - j))) =
      ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), D x * D ((n : ℤ) - x) := by
  intro S Z D
  have hS_int : ∀ m : ℕ, m ≤ n →
      S m = ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∑ b ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        if a + b ≤ (m : ℤ) then Z a * Z b else 0 := by
    intro m hm
    have hnat : S m = ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        if a + b ≤ m then z a * z b else 0 := by
      simp only [S]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hm)]
      · refine Finset.sum_congr rfl ?_
        intro a ha
        rw [Finset.mem_Icc] at ha
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext b
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      · intro a ha hnm
        rw [Finset.mem_Icc] at ha
        have hgt : m < a := by
          simp only [Finset.mem_Icc, not_and, not_le] at hnm
          exact hnm ha.1
        apply Finset.sum_eq_zero
        intro b hb
        rw [Finset.mem_Icc] at hb
        have : ¬ (a + b ≤ m) := by omega
        simp [this]
    rw [hnat]
    refine Finset.sum_bij (fun a _ => (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Icc] at ha ⊢; exact ⟨by omega, by omega⟩
    · intro a₁ _ a₂ _ heq; exact Int.ofNat.inj heq
    · intro a ha; rw [Finset.mem_Icc] at ha
      refine ⟨a.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      refine Finset.sum_bij (fun b _ => (b : ℤ)) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Icc] at hb ⊢; exact ⟨by omega, by omega⟩
      · intro b₁ _ b₂ _ heq; exact Int.ofNat.inj heq
      · intro b hb; rw [Finset.mem_Icc] at hb
        refine ⟨b.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b hb
        rw [Finset.mem_Icc] at hb
        have h1 : (1 : ℤ) ≤ (a : ℤ) := by omega
        have h2 : (1 : ℤ) ≤ (b : ℤ) := by omega
        have hiff : a + b ≤ m ↔ (a : ℤ) + (b : ℤ) ≤ (m : ℤ) := by omega
        simp [Z, h1, h2, hiff]
  have hdiff : ∀ j ∈ Finset.range h,
      S (n - j) - S (n - h - j) =
        ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∑ b ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          if (n : ℤ) - (j : ℤ) - (h : ℤ) < a + b ∧ a + b ≤ (n : ℤ) - (j : ℤ)
          then Z a * Z b else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hS_int (n - j) (Nat.sub_le n j), hS_int (n - h - j) (by omega),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    have hcast1 : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
    have hcast2 : ((n - h - j : ℕ) : ℤ) = (n : ℤ) - (h : ℤ) - (j : ℤ) := by omega
    rw [hcast1, hcast2]
    by_cases h1 : a + b ≤ (n : ℤ) - (j : ℤ)
    · by_cases h2 : a + b ≤ (n : ℤ) - (h : ℤ) - (j : ℤ)
      · have h3 : ¬ ((n : ℤ) - (j : ℤ) - (h : ℤ) < a + b ∧ a + b ≤ (n : ℤ) - (j : ℤ)) := by omega
        rw [if_pos h1, if_pos h2, if_neg h3, sub_self]
      · have h3 : (n : ℤ) - (j : ℤ) - (h : ℤ) < a + b ∧ a + b ≤ (n : ℤ) - (j : ℤ) := by omega
        rw [if_pos h1, if_neg h2, if_pos h3, sub_zero]
    · have h2 : ¬ (a + b ≤ (n : ℤ) - (h : ℤ) - (j : ℤ)) := by omega
      have h3 : ¬ ((n : ℤ) - (j : ℤ) - (h : ℤ) < a + b ∧ a + b ≤ (n : ℤ) - (j : ℤ)) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, sub_self]
  have hlhs : (∑ j ∈ Finset.range h, (S (n - j) - S (n - h - j))) =
      ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∑ b ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        ∑ j ∈ Finset.range h,
          if (n : ℤ) - (j : ℤ) - (h : ℤ) < a + b ∧ a + b ≤ (n : ℤ) - (j : ℤ)
          then Z a * Z b else 0 := by
    rw [Finset.sum_congr rfl hdiff, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    exact Finset.sum_comm
  have hD_expand : ∀ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      D x = ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), if x - (h : ℤ) < a ∧ a ≤ x then Z a else 0 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    simp only [D]
    conv_rhs => rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      exact Finset.mem_Ioc.mpr ha.2
    · intro a ha hnm
      rw [Finset.mem_Ioc] at ha
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnm
      have hle0 : a < 1 := by
        by_contra hge1
        have h1 : 1 ≤ a := by omega
        exact hnm ⟨h1, le_trans ha.2 hx.2⟩ ha.1 ha.2
      simp [Z, show ¬ ((1 : ℤ) ≤ a) by omega]
  have hD_expand2 : ∀ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      D ((n : ℤ) - x) =
        ∑ b ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          if (n : ℤ) - x - (h : ℤ) < b ∧ b ≤ (n : ℤ) - x then Z b else 0 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    simp only [D]
    conv_rhs => rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      exact Finset.mem_Ioc.mpr hb.2
    · intro b hb hnm
      rw [Finset.mem_Ioc] at hb
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnm
      have hle0 : b < 1 := by
        by_contra hge1
        have h1 : 1 ≤ b := by omega
        exact hnm ⟨h1, by omega⟩ hb.1 hb.2
      simp [Z, show ¬ ((1 : ℤ) ≤ b) by omega]
  have hrhs : (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), D x * D ((n : ℤ) - x)) =
      ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∑ b ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          if (x - (h : ℤ) < a ∧ a ≤ x) ∧ ((n : ℤ) - x - (h : ℤ) < b ∧ b ≤ (n : ℤ) - x)
          then Z a * Z b else 0 := by
    have h1 : ∀ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        D x * D ((n : ℤ) - x) =
          ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∑ b ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            if (x - (h : ℤ) < a ∧ a ≤ x) ∧ ((n : ℤ) - x - (h : ℤ) < b ∧ b ≤ (n : ℤ) - x)
            then Z a * Z b else 0 := by
      intro x hx
      rw [hD_expand x hx, hD_expand2 x hx, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      by_cases hP : x - (h : ℤ) < a ∧ a ≤ x <;>
        by_cases hQ : (n : ℤ) - x - (h : ℤ) < b ∧ b ≤ (n : ℤ) - x <;>
        simp [hP, hQ]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    exact Finset.sum_comm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl ?_
  intro a ha
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [Finset.mem_Icc] at ha hb
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => (n : ℤ) - b - (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro j₁ _ j₂ _ heq
    omega
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨((n : ℤ) - b - x).toNat, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, by omega⟩
  · intro _ _
    rfl

private lemma abs_conv_le_sum_sq (D : ℤ → ℝ) (n : ℕ) (hD0 : D 0 = 0) :
    |∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), D x * D ((n : ℤ) - x)| ≤
      ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D x) ^ 2 := by
  have h1 : |∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), D x * D ((n : ℤ) - x)| ≤
      ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), ((D x) ^ 2 + (D ((n : ℤ) - x)) ^ 2) / 2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro x _
    have hsq1 : 0 ≤ (D x - D ((n : ℤ) - x)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (D x + D ((n : ℤ) - x)) ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  have hsym : (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D ((n : ℤ) - x)) ^ 2) ≤
      ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D x) ^ 2 := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hsp : Finset.Icc (1 : ℤ) (n : ℤ) =
          insert (n : ℤ) (Finset.Icc (1 : ℤ) ((n : ℤ) - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : (n : ℤ) ∉ Finset.Icc (1 : ℤ) ((n : ℤ) - 1) := by simp
      have hbij : (∑ x ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), (D ((n : ℤ) - x)) ^ 2) =
          ∑ x ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), (D x) ^ 2 := by
        refine Finset.sum_bij (fun x _ => (n : ℤ) - x) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ heq; omega
        · intro y hy; rw [Finset.mem_Icc] at hy
          exact ⟨(n : ℤ) - y, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hsp, Finset.sum_insert hnm, Finset.sum_insert hnm, hbij, sub_self, hD0]
      nlinarith [sq_nonneg (D (n : ℤ))]
  have hsum : (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), ((D x) ^ 2 + (D ((n : ℤ) - x)) ^ 2) / 2) =
      ((∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D x) ^ 2) +
        (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D ((n : ℤ) - x)) ^ 2)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

private lemma sum_even_vonMangoldt_le (n : ℕ) (hn : 3 ≤ n) :
    (∑ a ∈ (Finset.Icc 1 n).filter Even, ArithmeticFunction.vonMangoldt a) ≤ 2 * Real.log (n : ℝ) := by
  have hsub : (Finset.Icc 1 n).filter (fun a => Even a ∧ ArithmeticFunction.vonMangoldt a ≠ 0) ⊆
      (Finset.Icc 1 (Nat.log 2 n)).image (fun r => 2 ^ r) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_image]
    have hpp : IsPrimePow a := by
      by_contra hnot
      exact ha.2.2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    obtain ⟨p, r, hp_prime, hr_pos, hpr⟩ := hpp
    have hp : Nat.Prime p := hp_prime.nat_prime
    have h2dvd : 2 ∣ p ^ r := by
      rw [hpr]
      exact even_iff_two_dvd.mp ha.2.1
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    subst hp2
    have hr_le : r ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      omega
    exact ⟨r, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hpr⟩
  have h1 : (∑ a ∈ (Finset.Icc 1 n).filter Even, ArithmeticFunction.vonMangoldt a) =
      ∑ a ∈ (Finset.Icc 1 n).filter (fun a => Even a ∧ ArithmeticFunction.vonMangoldt a ≠ 0),
        ArithmeticFunction.vonMangoldt a := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    · intro a ha hnm
      rw [Finset.mem_filter] at ha
      simp only [Finset.mem_filter, not_and, not_not] at hnm
      exact hnm ha.1 ha.2
  rw [h1]
  have h2 : (∑ a ∈ (Finset.Icc 1 n).filter (fun a => Even a ∧ ArithmeticFunction.vonMangoldt a ≠ 0),
      ArithmeticFunction.vonMangoldt a) ≤
      ∑ a ∈ (Finset.Icc 1 (Nat.log 2 n)).image (fun r => 2 ^ r),
        ArithmeticFunction.vonMangoldt a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h3 : (∑ a ∈ (Finset.Icc 1 (Nat.log 2 n)).image (fun r => 2 ^ r),
      ArithmeticFunction.vonMangoldt a) ≤ (Nat.log 2 n : ℝ) * Real.log 2 := by
    rw [Finset.sum_image (fun r₁ _ r₂ _ heq => by
      have := congrArg (Nat.log 2) heq
      simpa [Nat.log_pow (by norm_num : 1 < 2)] using this)]
    have heq_sum : (∑ r ∈ Finset.Icc 1 (Nat.log 2 n), ArithmeticFunction.vonMangoldt (2 ^ r)) =
        (Nat.log 2 n : ℝ) * Real.log 2 := by
      calc
        (∑ r ∈ Finset.Icc 1 (Nat.log 2 n), ArithmeticFunction.vonMangoldt (2 ^ r))
            = ∑ r ∈ Finset.Icc 1 (Nat.log 2 n), Real.log 2 := by
              refine Finset.sum_congr rfl ?_
              intro r hr
              rw [Finset.mem_Icc] at hr
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
              norm_cast
        _ = (Nat.log 2 n : ℝ) * Real.log 2 := by simp [Nat.card_Icc]
    exact heq_sum.le
  have h4 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  linarith

private lemma D_approx_B (n q : ℕ) (hn : 3 ≤ n) :
    let m := n / 2
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let Z : ℤ → ℝ := fun a => if 1 ≤ a then z a.toNat else 0
    let D : ℤ → ℝ := fun x => ∑ a ∈ Finset.Ioc (x - (2 * q : ℕ)) x, Z a
    let b : ℕ → ℝ := fun j => ArithmeticFunction.vonMangoldt (2 * j - 1) - 2
    let B : ℤ → ℝ := fun j => if 1 ≤ j ∧ j ≤ (m : ℤ) then b j.toNat else 0
    ∀ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      let y : ℤ := (x + 1) / 2
      |D x - ∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j| ≤ 5 * Real.log (n : ℝ) := by
  intro m z Z D b B x hx y
  rw [Finset.mem_Icc] at hx
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h
  set Spos : Finset ℕ := (Finset.Icc 1 n).filter (fun a => x - (2 * q : ℤ) < (a : ℤ) ∧ (a : ℤ) ≤ x)
  have hD_eq : D x = ∑ a ∈ Spos, z a := by
    simp only [D]
    have hfilt : (∑ a ∈ Finset.Ioc (x - (2 * q : ℕ)) x, Z a) =
        ∑ a ∈ (Finset.Ioc (x - (2 * q : ℕ)) x).filter (fun a => 1 ≤ a), Z a := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a ha hnm
      simp only [Finset.mem_filter, not_and] at hnm
      have : ¬ (1 ≤ a) := hnm ha
      simp [Z, this]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun a _ => (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, ha.2.2⟩, by omega⟩
    · intro a₁ _ a₂ _ heq; exact Int.ofNat.inj heq
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Ioc] at ha
      refine ⟨a.toNat, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      simp [Z, show (1 : ℤ) ≤ (a : ℤ) by omega]
  set Seven : Finset ℕ := Spos.filter Even
  set Sodd : Finset ℕ := Spos.filter (fun a => ¬ Even a)
  set Sodd_le : Finset ℕ := Sodd.filter (fun a => a ≤ 2 * m)
  set Sodd_gt : Finset ℕ := Sodd.filter (fun a => ¬ a ≤ 2 * m)
  have hsplit1 : (∑ a ∈ Spos, z a) = (∑ a ∈ Seven, z a) + (∑ a ∈ Sodd, z a) :=
    (Finset.sum_filter_add_sum_filter_not Spos Even z).symm
  have hsplit2 : (∑ a ∈ Sodd, z a) = (∑ a ∈ Sodd_le, z a) + (∑ a ∈ Sodd_gt, z a) :=
    (Finset.sum_filter_add_sum_filter_not Sodd (fun a => a ≤ 2 * m) z).symm
  have hB_eq : (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) =
      ∑ a ∈ Sodd_le, (z a - 1) := by
    have hfilt : (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) =
        ∑ j ∈ (Finset.Ioc (y - (q : ℤ)) y).filter (fun j => 1 ≤ j ∧ j ≤ (m : ℤ)), B j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnm
      simp only [Finset.mem_filter, not_and] at hnm
      have : ¬ (1 ≤ j ∧ j ≤ (m : ℤ)) := fun hc => hnm hj hc.1 hc.2
      simp [B, this]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun a _ => (((a + 1) / 2 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Sodd_le, Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha
      have hodd : a % 2 = 1 := by
        have := Nat.even_iff.not.mp ha.1.2
        omega
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Sodd_le, Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      have h1 : a₁ % 2 = 1 := by have := Nat.even_iff.not.mp ha₁.1.2; omega
      have h2 : a₂ % 2 = 1 := by have := Nat.even_iff.not.mp ha₂.1.2; omega
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ioc] at hj
      refine ⟨2 * j.toNat - 1, ?_, by omega⟩
      simp only [Sodd_le, Sodd, Spos, Finset.mem_filter, Finset.mem_Icc]
      have hnot_even : ¬ Even (2 * j.toNat - 1) := by
        rw [Nat.even_iff]; omega
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnot_even⟩, by omega⟩
    · intro a ha
      simp only [Sodd_le, Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha
      have hodd : a % 2 = 1 := by have := Nat.even_iff.not.mp ha.1.2; omega
      have h1 : (1 : ℤ) ≤ (((a + 1) / 2 : ℕ) : ℤ) ∧ (((a + 1) / 2 : ℕ) : ℤ) ≤ (m : ℤ) := by omega
      have h2 : 2 * ((a + 1) / 2) - 1 = a := by omega
      simp only [B, h1, and_self, ↓reduceIte, Int.toNat_natCast, b, z, h2]
      ring
  have hSodd_le_sum : (∑ a ∈ Sodd_le, z a) =
      (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) + (Sodd_le.card : ℝ) := by
    rw [hB_eq]
    conv_rhs => rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hSeven_sum : (∑ a ∈ Seven, z a) =
      (∑ a ∈ Seven, ArithmeticFunction.vonMangoldt a) - (Seven.card : ℝ) := by
    simp only [z, Finset.sum_sub_distrib]
    simp
  have hdiff_eq : D x - ∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j =
      (∑ a ∈ Seven, ArithmeticFunction.vonMangoldt a) +
        (∑ a ∈ Sodd_gt, z a) + ((Sodd_le.card : ℝ) - (Seven.card : ℝ)) := by
    linarith [hD_eq, hsplit1, hsplit2, hSodd_le_sum, hSeven_sum]
  rw [hdiff_eq]
  have hterm1 : |∑ a ∈ Seven, ArithmeticFunction.vonMangoldt a| ≤ 2 * Real.log (n : ℝ) := by
    have hnonneg : 0 ≤ ∑ a ∈ Seven, ArithmeticFunction.vonMangoldt a :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rw [abs_of_nonneg hnonneg]
    have hsub : Seven ⊆ (Finset.Icc 1 n).filter Even := by
      intro a ha
      simp only [Seven, Spos, Finset.mem_filter] at ha ⊢
      exact ⟨ha.1.1, ha.2⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (sum_even_vonMangoldt_le n hn)
  have hterm2 : |∑ a ∈ Sodd_gt, z a| ≤ 2 * Real.log (n : ℝ) := by
    have hsub : Sodd_gt ⊆ {n} := by
      intro a ha
      simp only [Sodd_gt, Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_singleton]
      omega
    have h1 : |∑ a ∈ Sodd_gt, z a| ≤ ∑ a ∈ Sodd_gt, |z a| := Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ a ∈ Sodd_gt, |z a|) ≤ ∑ a ∈ ({n} : Finset ℕ), |z a| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have h3 : |z n| ≤ 2 * Real.log (n : ℝ) := by
      have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      simp only [z]
      rw [abs_le]
      constructor <;> linarith
    simp only [Finset.sum_singleton] at h2
    linarith
  have hcard_diff : |(Sodd_le.card : ℝ) - (Seven.card : ℝ)| ≤ 1 := by
    have hSodd_card : Sodd.card = min y.toNat q := by
      have hbij : Sodd.card = (Finset.Ioc (y.toNat - q) y.toNat).card := by
        refine Finset.card_bij (fun a _ => (a + 1) / 2) ?_ ?_ ?_
        · intro a ha
          simp only [Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha
          have hodd : a % 2 = 1 := by have := Nat.even_iff.not.mp ha.2; omega
          rw [Finset.mem_Ioc]
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
          have h1 : a₁ % 2 = 1 := by have := Nat.even_iff.not.mp ha₁.2; omega
          have h2 : a₂ % 2 = 1 := by have := Nat.even_iff.not.mp ha₂.2; omega
          omega
        · intro j hj
          rw [Finset.mem_Ioc] at hj
          refine ⟨2 * j - 1, ?_, by omega⟩
          simp only [Sodd, Spos, Finset.mem_filter, Finset.mem_Icc]
          have hnot_even : ¬ Even (2 * j - 1) := by rw [Nat.even_iff]; omega
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnot_even⟩
      rw [hbij, Nat.card_Ioc]
      omega
    have hSeven_card : Seven.card = min (x.toNat / 2) q := by
      have hbij : Seven.card = (Finset.Ioc (x.toNat / 2 - q) (x.toNat / 2)).card := by
        refine Finset.card_bij (fun a _ => a / 2) ?_ ?_ ?_
        · intro a ha
          simp only [Seven, Spos, Finset.mem_filter, Finset.mem_Icc] at ha
          have hev : a % 2 = 0 := Nat.even_iff.mp ha.2
          rw [Finset.mem_Ioc]
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Seven, Spos, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
          have h1 : a₁ % 2 = 0 := Nat.even_iff.mp ha₁.2
          have h2 : a₂ % 2 = 0 := Nat.even_iff.mp ha₂.2
          omega
        · intro j hj
          rw [Finset.mem_Ioc] at hj
          refine ⟨2 * j, ?_, by omega⟩
          simp only [Seven, Spos, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, even_two_mul j⟩
      rw [hbij, Nat.card_Ioc]
      omega
    have hgt_card : Sodd_gt.card ≤ 1 := by
      have hsub : Sodd_gt ⊆ {n} := by
        intro a ha
        simp only [Sodd_gt, Sodd, Spos, Finset.mem_filter, Finset.mem_Icc] at ha
        rw [Finset.mem_singleton]
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hodd_sum : Sodd_le.card + Sodd_gt.card = Sodd.card :=
      Finset.card_filter_add_card_filter_not (s := Sodd) (p := fun a => a ≤ 2 * m)
    have hy_rel : y.toNat = x.toNat / 2 ∨ y.toNat = x.toNat / 2 + 1 := by omega
    have hnat_diff : Sodd_le.card ≤ Seven.card + 1 ∧ Seven.card ≤ Sodd_le.card + 1 := by
      omega
    rw [abs_le]
    have h1 : (Sodd_le.card : ℝ) ≤ (Seven.card : ℝ) + 1 := by exact_mod_cast hnat_diff.1
    have h2 : (Seven.card : ℝ) ≤ (Sodd_le.card : ℝ) + 1 := by exact_mod_cast hnat_diff.2
    constructor <;> linarith
  have htri1 := abs_add_le
    ((∑ a ∈ Seven, ArithmeticFunction.vonMangoldt a) + ∑ a ∈ Sodd_gt, z a)
    ((Sodd_le.card : ℝ) - (Seven.card : ℝ))
  have htri2 := abs_add_le
    (∑ a ∈ Seven, ArithmeticFunction.vonMangoldt a)
    (∑ a ∈ Sodd_gt, z a)
  linarith

private lemma sum_B_sq_expand (b : ℕ → ℝ) (m q : ℕ) :
    let B : ℤ → ℝ := fun j => if 1 ≤ j ∧ j ≤ (m : ℤ) then b j.toNat else 0
    (∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)), (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) ^ 2) =
      (q : ℝ) * (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) +
        2 * ∑ k ∈ Finset.Ico 1 m,
          max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k) := by
  intro B
  have hB_exp : ∀ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)),
      (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) =
        ∑ j ∈ Finset.Icc (1 : ℤ) (m : ℤ), if y - (q : ℤ) < j ∧ j ≤ y then B j else 0 := by
    intro y hy
    conv_rhs => rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      exact Finset.mem_Ioc.mpr hj.2
    · intro j hj hnm
      rw [Finset.mem_Ioc] at hj
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnm
      have : ¬ (1 ≤ j ∧ j ≤ (m : ℤ)) := fun hc => hnm hc hj.1 hj.2
      simp [B, this]
  have hsq : (∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)),
      (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) ^ 2) =
      ∑ j₁ ∈ Finset.Icc (1 : ℤ) (m : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (m : ℤ),
        B j₁ * B j₂ *
          (((Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ))).filter
            (fun y => (y - (q : ℤ) < j₁ ∧ j₁ ≤ y) ∧ (y - (q : ℤ) < j₂ ∧ j₂ ≤ y))).card : ℝ) := by
    have h1 : ∀ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)),
        (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, B j) ^ 2 =
          ∑ j₁ ∈ Finset.Icc (1 : ℤ) (m : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (m : ℤ),
            if (y - (q : ℤ) < j₁ ∧ j₁ ≤ y) ∧ (y - (q : ℤ) < j₂ ∧ j₂ ≤ y)
            then B j₁ * B j₂ else 0 := by
      intro y hy
      rw [sq, hB_exp y hy, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j₁ _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j₂ _
      by_cases hP : y - (q : ℤ) < j₁ ∧ j₁ ≤ y <;>
        by_cases hQ : y - (q : ℤ) < j₂ ∧ j₂ ≤ y <;>
        simp [hP, hQ]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount : ∀ j₁ ∈ Finset.Icc (1 : ℤ) (m : ℤ), ∀ j₂ ∈ Finset.Icc (1 : ℤ) (m : ℤ),
      (((Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ))).filter
        (fun y => (y - (q : ℤ) < j₁ ∧ j₁ ≤ y) ∧ (y - (q : ℤ) < j₂ ∧ j₂ ≤ y))).card : ℝ) =
      max 0 ((q : ℝ) - |(j₁ - j₂ : ℝ)|) := by
    intro j₁ hj₁ j₂ hj₂
    rw [Finset.mem_Icc] at hj₁ hj₂
    have hset : (Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ))).filter
        (fun y => (y - (q : ℤ) < j₁ ∧ j₁ ≤ y) ∧ (y - (q : ℤ) < j₂ ∧ j₂ ≤ y)) =
        Finset.Ico (max j₁ j₂) (min j₁ j₂ + (q : ℤ)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset, Int.card_Ico]
    have hdiff : min j₁ j₂ + (q : ℤ) - max j₁ j₂ = (q : ℤ) - |j₁ - j₂| := by
      rcases le_total j₁ j₂ with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by omega)]
        omega
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by omega)]
        omega
    rw [hdiff]
    by_cases hle : |j₁ - j₂| ≤ (q : ℤ)
    · have h1 : ((((q : ℤ) - |j₁ - j₂|).toNat : ℕ) : ℝ) = (q : ℝ) - |(j₁ : ℝ) - (j₂ : ℝ)| := by
        have hnn : 0 ≤ (q : ℤ) - |j₁ - j₂| := by omega
        have hcast : (((q : ℤ) - |j₁ - j₂|).toNat : ℤ) = (q : ℤ) - |j₁ - j₂| :=
          Int.toNat_of_nonneg hnn
        have hcastR : ((((q : ℤ) - |j₁ - j₂|).toNat : ℕ) : ℝ) = ((q : ℤ) - |j₁ - j₂| : ℤ) := by
          exact_mod_cast hcast
        rw [hcastR]
        push_cast
        rfl
      have h2 : (0 : ℝ) ≤ (q : ℝ) - |(j₁ : ℝ) - (j₂ : ℝ)| := by
        have : (|j₁ - j₂| : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
        push_cast at this
        linarith
      rw [h1, max_eq_right h2]
    · have h1 : ((q : ℤ) - |j₁ - j₂|).toNat = 0 := Int.toNat_of_nonpos (by omega)
      have h2 : (q : ℝ) - |(j₁ : ℝ) - (j₂ : ℝ)| ≤ 0 := by
        have : (q : ℝ) ≤ (|j₁ - j₂| : ℝ) := by exact_mod_cast (by omega : (q : ℤ) ≤ |j₁ - j₂|)
        push_cast at this
        linarith
      rw [h1, Nat.cast_zero, max_eq_left h2]
  rw [hsq]
  have hnat_sum :
      (∑ j₁ ∈ Finset.Icc (1 : ℤ) (m : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (m : ℤ),
        B j₁ * B j₂ *
          (((Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ))).filter
            (fun y => (y - (q : ℤ) < j₁ ∧ j₁ ≤ y) ∧ (y - (q : ℤ) < j₂ ∧ j₂ ≤ y))).card : ℝ)) =
      ∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        b j₁ * b j₂ * max 0 ((q : ℝ) - |((j₁ : ℝ) - (j₂ : ℝ))|) := by
    symm
    refine Finset.sum_bij (fun a _ => (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
    · intro a₁ _ a₂ _ heq; exact Int.ofNat.inj heq
    · intro a ha; rw [Finset.mem_Icc] at ha
      exact ⟨a.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j₁ hj₁
      rw [Finset.mem_Icc] at hj₁
      refine Finset.sum_bij (fun a _ => (a : ℤ)) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ heq; exact Int.ofNat.inj heq
      · intro a ha; rw [Finset.mem_Icc] at ha
        exact ⟨a.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j₂ hj₂
        rw [Finset.mem_Icc] at hj₂
        rw [hcount (j₁ : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (j₂ : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        have h1 : (1 : ℤ) ≤ (j₁ : ℤ) ∧ (j₁ : ℤ) ≤ (m : ℤ) := by omega
        have h2 : (1 : ℤ) ≤ (j₂ : ℤ) ∧ (j₂ : ℤ) ≤ (m : ℤ) := by omega
        simp [B, h1, h2]
  rw [hnat_sum]
  -- Split into j₁ = j₂, j₁ < j₂, j₂ < j₁
  have hsplit_diag :
      (∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        b j₁ * b j₂ * max 0 ((q : ℝ) - |((j₁ : ℝ) - (j₂ : ℝ))|)) =
      (∑ j ∈ Finset.Icc 1 m, b j * b j * (q : ℝ)) +
      (∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        if j₁ < j₂ then b j₁ * b j₂ * max 0 ((q : ℝ) - ((j₂ : ℝ) - (j₁ : ℝ))) else 0) +
      (∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        if j₂ < j₁ then b j₁ * b j₂ * max 0 ((q : ℝ) - ((j₁ : ℝ) - (j₂ : ℝ))) else 0) := by
    have hdiag : (∑ j ∈ Finset.Icc 1 m, b j * b j * (q : ℝ)) =
        ∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
          if j₁ = j₂ then b j₁ * b j₂ * (q : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j₁ hj₁
      rw [Finset.sum_ite_eq, if_pos hj₁]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j₁ _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j₂ _
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hne : j₁ ≠ j₂ := ne_of_lt hlt
      have hngt : ¬ (j₂ < j₁) := not_lt.mpr hlt.le
      have hleR : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hlt.le
      have habs : |(j₁ : ℝ) - (j₂ : ℝ)| = (j₂ : ℝ) - (j₁ : ℝ) := by
        rw [abs_of_nonpos (by linarith)]
        ring
      simp [hne, hlt, hngt, habs]
    · simp [max_eq_right (Nat.cast_nonneg (α := ℝ) q)]
    · have hne : j₁ ≠ j₂ := ne_of_gt hgt
      have hnlt : ¬ (j₁ < j₂) := not_lt.mpr hgt.le
      have hleR : (j₂ : ℝ) ≤ (j₁ : ℝ) := Nat.cast_le.mpr hgt.le
      have habs : |(j₁ : ℝ) - (j₂ : ℝ)| = (j₁ : ℝ) - (j₂ : ℝ) :=
        abs_of_nonneg (by linarith)
      simp [hne, hnlt, hgt, habs]
  rw [hsplit_diag]
  have hdiag_eq : (∑ j ∈ Finset.Icc 1 m, b j * b j * (q : ℝ)) =
      (q : ℝ) * ∑ j ∈ Finset.Icc 1 m, (b j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _; ring
  have hsym_off :
      (∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        if j₂ < j₁ then b j₁ * b j₂ * max 0 ((q : ℝ) - ((j₁ : ℝ) - (j₂ : ℝ))) else 0) =
      ∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        if j₁ < j₂ then b j₁ * b j₂ * max 0 ((q : ℝ) - ((j₂ : ℝ) - (j₁ : ℝ))) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j₁ _
    refine Finset.sum_congr rfl ?_
    intro j₂ _
    split_ifs <;> ring
  have hoff_eq :
      (∑ j₁ ∈ Finset.Icc 1 m, ∑ j₂ ∈ Finset.Icc 1 m,
        if j₁ < j₂ then b j₁ * b j₂ * max 0 ((q : ℝ) - ((j₂ : ℝ) - (j₁ : ℝ))) else 0) =
      ∑ k ∈ Finset.Ico 1 m,
        max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k) := by
    have h1 : (∑ k ∈ Finset.Ico 1 m,
        max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) =
        ∑ k ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Icc 1 m,
          if j + k ≤ m then b j * b (j + k) * max 0 ((q : ℝ) - (k : ℝ)) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun j _ => by ring)
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    conv_rhs => rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j₁ hj₁
    rw [Finset.mem_Icc] at hj₁
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j₂ _ => j₂ - j₁) ?_ ?_ ?_ ?_
    · intro j₂ hj₂
      rw [Finset.mem_filter, Finset.mem_Icc] at hj₂
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter] at ha₁ ha₂
      omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      refine ⟨j₁ + k, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro j₂ hj₂
      rw [Finset.mem_filter, Finset.mem_Icc] at hj₂
      have hadd : j₁ + (j₂ - j₁) = j₂ := by omega
      have hcast : ((j₂ - j₁ : ℕ) : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by
        rw [Nat.cast_sub hj₂.2.le]
      rw [hadd, hcast]
  linarith

end Conjectures.TriangleLogSaving.Ac4Aux

theorem Conjectures.TriangleLogSaving.Ac4 : (RiemannHypothesis →
(
  let b : ℕ → ℝ := fun j => ArithmeticFunction.vonMangoldt (2*j-1) - 2
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 16 ≤ N →
   let m := N / 2
   let I := (Finset.range N).filter fun i =>
     2 * 2^i ≤ N ∧ Real.sqrt N < (2:ℝ)^i ∧ (2:ℝ)^i ≤ N / (Real.log N)^2
   let K := fun k : ℕ => ∑ i ∈ I, max 0 (1 - 2*(k:ℝ)/(2:ℝ)^i)
   (∑ k ∈ Finset.Ico 1 m, K k *
      (∑ j ∈ Finset.Icc 1 (m-k), b j * b (j+k))) ≤ B*N*(Real.log N)^2
) →
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
let L := fun n h : ℕ => A n h - A n (2*h)
∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
 (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n ∧ Real.sqrt n < (2 : ℝ)^i ∧ (2 : ℝ)^i ≤ n / (Real.log n)^2), |L n (2^i)|) ≤ C * n * (Real.log n)^2) := by
  dsimp only
  intro _ hHyp
  obtain ⟨B, hB_pos, hB⟩ := hHyp
  refine ⟨70 + 2 * B, by positivity, ?_⟩
  intro n hn
  set I := (Finset.range n).filter (fun i =>
    2 * 2 ^ i ≤ n ∧ Real.sqrt (n : ℝ) < (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
  set z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  set S : ℕ → ℝ := fun m => ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 (m - a), z a * z b
  set A : ℕ → ℕ → ℝ := fun m h => (∑ j ∈ Finset.range h, S (m - j)) / (h : ℝ)
  set L : ℕ → ℕ → ℝ := fun m h => A m h - A m (2 * h)
  change (∑ i ∈ I, |L n (2 ^ i)|) ≤ (70 + 2 * B) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2
  by_cases hn16 : n < 16
  · have hI_empty : I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨_, h2i, hsq, hup⟩
      have hi_le : i ≤ 2 := by
        by_contra h3
        have : 8 ≤ 2 ^ i := by
          have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this
        omega
      interval_cases i
      · norm_num at hsq
        have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          linarith
        linarith
      · have h4 : 4 ≤ n := by omega
        have h2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
          linarith
        norm_num at hsq
        linarith
      · have h8 : 8 ≤ n := by omega
        have hlog8 : 2 < Real.log (n : ℝ) := by
          have he2 : Real.exp 2 < (8 : ℝ) := by
            have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos 1]
          have h8r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8
          have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 h8r)
          rwa [Real.log_exp] at this
        have hlog_pos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
        norm_num at hup
        rw [le_div_iff₀ hlog_pos] at hup
        have hnr : (n : ℝ) ≤ 15 := by exact_mod_cast (by omega : n ≤ 15)
        nlinarith
    rw [hI_empty, Finset.sum_empty]
    positivity
  · push_neg at hn16
    set m : ℕ := n / 2
    set b : ℕ → ℝ := fun j => ArithmeticFunction.vonMangoldt (2 * j - 1) - 2
    set Bfn : ℤ → ℝ := fun j => if 1 ≤ j ∧ j ≤ (m : ℤ) then b j.toNat else 0
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at h
    have hterm_i : ∀ i ∈ I,
        |L n (2 ^ i)| ≤
          (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) +
          2 * (∑ k ∈ Finset.Ico 1 m,
            max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i) *
              ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) +
          (25 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (2 : ℝ) ^ i := by
      intro i hi
      have hi_mem := hi
      simp only [I, Finset.mem_filter, Finset.mem_range] at hi_mem
      rcases hi_mem with ⟨_, h2i, hsq, _⟩
      have hi_pos : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        norm_num at hsq
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (by omega : 1 ≤ n)
        linarith
      set h : ℕ := 2 ^ i
      set q : ℕ := 2 ^ (i - 1)
      have hh_eq : h = 2 * q := by
        simp only [h, q]
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        ring
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hL_eq : 2 * (h : ℝ) * L n h =
          ∑ j ∈ Finset.range h, (S (n - j) - S (n - h - j)) := by
        simp only [L, A]
        have hsplit : (∑ j ∈ Finset.range (2 * h), S (n - j)) =
            (∑ j ∈ Finset.range h, S (n - j)) + ∑ j ∈ Finset.range h, S (n - h - j) := by
          rw [show 2 * h = h + h by ring, Finset.sum_range_add]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j _
          congr 1
          omega
        rw [hsplit, Finset.sum_sub_distrib]
        push_cast
        field_simp [hh_pos.ne']
        ring
      set Z : ℤ → ℝ := fun a => if 1 ≤ a then z a.toNat else 0
      set D : ℤ → ℝ := fun x => ∑ a ∈ Finset.Ioc (x - (h : ℤ)) x, Z a
      have hD0 : D 0 = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_Ioc] at ha
        simp [Z, show ¬ ((1 : ℤ) ≤ a) by omega]
      have hconv := Conjectures.TriangleLogSaving.Ac4Aux.two_mul_L_eq_conv z n h h2i
      have hcs := Conjectures.TriangleLogSaving.Ac4Aux.abs_conv_le_sum_sq D n hD0
      have h2hL_le : 2 * (h : ℝ) * |L n h| ≤ ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D x) ^ 2 := by
        have habs : |2 * (h : ℝ) * L n h| = 2 * (h : ℝ) * |L n h| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (h : ℝ))]
        rw [← habs, hL_eq, hconv]
        exact hcs
      have hD_sq_le : (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D x) ^ 2) ≤
          2 * (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            (∑ j ∈ Finset.Ioc ((x + 1) / 2 - (q : ℤ)) ((x + 1) / 2), Bfn j) ^ 2) +
          50 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have hpt : ∀ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            (D x) ^ 2 ≤
              2 * (∑ j ∈ Finset.Ioc ((x + 1) / 2 - (q : ℤ)) ((x + 1) / 2), Bfn j) ^ 2 +
                50 * (Real.log (n : ℝ)) ^ 2 := by
          intro x hx
          have happ := Conjectures.TriangleLogSaving.Ac4Aux.D_approx_B n q hn x hx
          have hDq : D x = ∑ a ∈ Finset.Ioc (x - ((2 * q : ℕ) : ℤ)) x, Z a := by
            simp only [D, hh_eq]
          rw [hDq]
          set U := ∑ j ∈ Finset.Ioc ((x + 1) / 2 - (q : ℤ)) ((x + 1) / 2), Bfn j
          set V := (∑ a ∈ Finset.Ioc (x - ((2 * q : ℕ) : ℤ)) x, Z a) - U
          have hV : |V| ≤ 5 * Real.log (n : ℝ) := happ
          have hV2 : V ^ 2 ≤ 25 * (Real.log (n : ℝ)) ^ 2 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg V) hV 2
            rw [sq_abs] at h1
            linarith
          have hsq2 : (U + V) ^ 2 ≤ 2 * U ^ 2 + 2 * V ^ 2 := by nlinarith [sq_nonneg (U - V)]
          have hUV : U + V = ∑ a ∈ Finset.Ioc (x - ((2 * q : ℕ) : ℤ)) x, Z a := by ring
          rw [← hUV]
          linarith
        calc
          (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D x) ^ 2)
              ≤ ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
                  (2 * (∑ j ∈ Finset.Ioc ((x + 1) / 2 - (q : ℤ)) ((x + 1) / 2), Bfn j) ^ 2 +
                    50 * (Real.log (n : ℝ)) ^ 2) := Finset.sum_le_sum hpt
          _ = 2 * (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
                (∑ j ∈ Finset.Ioc ((x + 1) / 2 - (q : ℤ)) ((x + 1) / 2), Bfn j) ^ 2) +
              50 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Int.card_Icc]
                have hcard : (((n : ℤ) + 1 - 1).toNat : ℝ) = (n : ℝ) := by simp
                rw [nsmul_eq_mul, hcard]
                ring
      have hfiber : (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            (∑ j ∈ Finset.Ioc ((x + 1) / 2 - (q : ℤ)) ((x + 1) / 2), Bfn j) ^ 2) ≤
          2 * ∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)),
            (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, Bfn j) ^ 2 := by
        set f : ℤ → ℝ := fun y => (∑ j ∈ Finset.Ioc (y - (q : ℤ)) y, Bfn j) ^ 2
        have hf_nn : ∀ y, 0 ≤ f y := fun y => sq_nonneg _
        have hsplit_eo : (∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), f ((x + 1) / 2)) =
            (∑ x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => x % 2 = 0), f ((x + 1) / 2)) +
            (∑ x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => ¬ x % 2 = 0), f ((x + 1) / 2)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit_eo]
        have hpart1 : (∑ x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => x % 2 = 0),
            f ((x + 1) / 2)) ≤ ∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)), f y := by
          have hinj : (∑ x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => x % 2 = 0),
              f ((x + 1) / 2)) =
              ∑ y ∈ ((Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => x % 2 = 0)).image
                (fun x => (x + 1) / 2), f y := by
            rw [Finset.sum_image]
            intro a ha b hb heq
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at heq
            omega
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf_nn y)
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          rw [Finset.mem_Icc]
          have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (Nat.one_le_pow (i - 1) 2 (by norm_num))
          omega
        have hpart2 : (∑ x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => ¬ x % 2 = 0),
            f ((x + 1) / 2)) ≤ ∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + (q : ℤ)), f y := by
          have hinj : (∑ x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => ¬ x % 2 = 0),
              f ((x + 1) / 2)) =
              ∑ y ∈ ((Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => ¬ x % 2 = 0)).image
                (fun x => (x + 1) / 2), f y := by
            rw [Finset.sum_image]
            intro a ha b hb heq
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at heq
            omega
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf_nn y)
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          rw [Finset.mem_Icc]
          have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (Nat.one_le_pow (i - 1) 2 (by norm_num))
          omega
        linarith
      have hexp := Conjectures.TriangleLogSaving.Ac4Aux.sum_B_sq_expand b m q
      have hcomb : 2 * (h : ℝ) * |L n h| ≤
          4 * ((q : ℝ) * (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) +
            2 * ∑ k ∈ Finset.Ico 1 m,
              max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) +
          50 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        linarith [h2hL_le, hD_sq_le, hfiber, hexp]
      have hdiv_step : |L n h| ≤
          (4 * ((q : ℝ) * (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) +
            2 * ∑ k ∈ Finset.Ico 1 m,
              max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) +
            50 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (2 * (h : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (h : ℝ))]
        linarith
      have hh_real : (h : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hh_eq
      have h2i_real : (2 : ℝ) ^ i = (h : ℝ) := by simp [h]
      have hmax_div : ∀ k : ℕ, max 0 ((q : ℝ) - (k : ℝ)) / (q : ℝ) =
          max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i) := by
        intro k
        have heq_sub : ((q : ℝ) - (k : ℝ)) / (q : ℝ) = 1 - 2 * (k : ℝ) / (2 : ℝ) ^ i := by
          rw [h2i_real, hh_real]
          field_simp [hq_pos.ne']
        rw [← heq_sub]
        by_cases hkq : (k : ℝ) ≤ (q : ℝ)
        · have h1 : 0 ≤ (q : ℝ) - (k : ℝ) := by linarith
          have h2 : 0 ≤ ((q : ℝ) - (k : ℝ)) / (q : ℝ) := div_nonneg h1 hq_pos.le
          rw [max_eq_right h1, max_eq_right h2]
        · have h1 : (q : ℝ) - (k : ℝ) ≤ 0 := by linarith
          have h2 : ((q : ℝ) - (k : ℝ)) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hq_pos.le
          rw [max_eq_left h1, max_eq_left h2, zero_div]
      have hrhs_eq :
          (4 * ((q : ℝ) * (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) +
            2 * ∑ k ∈ Finset.Ico 1 m,
              max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) +
            50 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (2 * (h : ℝ)) =
          (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) +
          2 * (∑ k ∈ Finset.Ico 1 m,
            max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i) *
              ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) +
          (25 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (2 : ℝ) ^ i := by
        have hsum_div : (∑ k ∈ Finset.Ico 1 m,
            max 0 ((q : ℝ) - (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) / (q : ℝ) =
            ∑ k ∈ Finset.Ico 1 m,
              max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i) *
                ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [mul_div_assoc, ← hmax_div k]
          ring
        rw [← hsum_div, h2i_real, hh_real]
        field_simp [hq_pos.ne']
        ring
      linarith
    -- Now sum hterm_i over i ∈ I
    have hsum_all := Finset.sum_le_sum hterm_i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
    -- Bound 1: I.card * ∑ (b j)^2 ≤ 20 * n * (log n)^2
    have hI_card : (I.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hsub : I ⊆ Finset.range (Nat.log 2 n + 1) := by
        intro i hi
        simp only [I, Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        have : 2 ^ i ≤ n := by omega
        have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
        omega
      have h1 : I.card ≤ Nat.log 2 n + 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h3 : (I.card : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast h1
      -- Wait: if log 2 ≥ 1/2, Nat.log 2 n ≤ 2 log n, so I.card ≤ 2 log n + 1 ≤ 3 log n
      -- Wait we need 2 * log n or 3 * log n: let's use 3 * log n? Check total constant!
      -- Wait: 2 * log 2 > 1.38 > 1, so Nat.log 2 n ≤ 1.5 * log n; even simpler: 1.5 + 1 ≤ 2.5?
      -- Check if hI_card ≤ 2 * log n holds for n ≥ 16:
      -- log 16 = 4 log 2 ≈ 2.77, Nat.log 2 16 + 1 = 5 ≤ 5.54 = 2 * log 16!
      -- In general: log 2 > 0.693, so Nat.log 2 n ≤ log n / 0.693 < 1.45 log n, and 1 ≤ log n / 2.77 < 0.37 log n, so sum < 1.82 log n < 2 log n!
      have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlogn_ge : (2 : ℝ) ≤ Real.log (n : ℝ) := by
        have h16 : Real.exp 2 ≤ (n : ℝ) := by
          have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
          nlinarith [Real.exp_pos 1]
        have := Real.log_le_log (Real.exp_pos 2) h16
        rwa [Real.log_exp] at this
      nlinarith
    have hsum_b2 : (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) ≤ 10 * (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : ∀ j ∈ Finset.Icc 1 m,
          (b j) ^ 2 ≤ ArithmeticFunction.vonMangoldt (2 * j - 1) * Real.log (n : ℝ) + 4 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt (2 * j - 1) :=
          ArithmeticFunction.vonMangoldt_nonneg
        have hΛ_le : ArithmeticFunction.vonMangoldt (2 * j - 1) ≤ Real.log (n : ℝ) := by
          have hle1 : ArithmeticFunction.vonMangoldt (2 * j - 1) ≤ Real.log ((2 * j - 1 : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have hle2 : Real.log ((2 * j - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * j - 1))
              (by exact_mod_cast (by omega : 2 * j - 1 ≤ n))
          exact le_trans hle1 hle2
        simp only [b]
        nlinarith
      have hsum_odd : (∑ j ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt (2 * j - 1)) ≤
          6 * (n : ℝ) := by
        have hinj : (∑ j ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt (2 * j - 1)) =
            ∑ a ∈ (Finset.Icc 1 m).image (fun j => 2 * j - 1), ArithmeticFunction.vonMangoldt a := by
          rw [Finset.sum_image]
          intro a ha b hb heq
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
          dsimp only at heq
          omega
        rw [hinj]
        have hsub : (Finset.Icc 1 m).image (fun j => 2 * j - 1) ⊆ Finset.Icc 1 n := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
          rw [Finset.mem_Icc] at hj ⊢
          omega
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
          (Conjectures.TriangleLogSaving.Ac4Aux.sum_vonMangoldt_le n)
      calc
        (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2)
            ≤ ∑ j ∈ Finset.Icc 1 m,
                (ArithmeticFunction.vonMangoldt (2 * j - 1) * Real.log (n : ℝ) + 4) :=
              Finset.sum_le_sum h1
        _ = (∑ j ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt (2 * j - 1)) * Real.log (n : ℝ) +
              4 * (m : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              simp [Nat.card_Icc]
              ring
        _ ≤ 6 * (n : ℝ) * Real.log (n : ℝ) + 4 * (n : ℝ) := by
              have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.div_le_self n 2)
              have h2 : (∑ j ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt (2 * j - 1)) *
                  Real.log (n : ℝ) ≤ 6 * (n : ℝ) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right hsum_odd (by linarith)
              linarith
        _ ≤ 10 * (n : ℝ) * Real.log (n : ℝ) := by
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
    have hpart1 : (∑ _ ∈ I, ∑ j ∈ Finset.Icc 1 m, (b j) ^ 2) ≤
        20 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hb2_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, (b j) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc
        (I.card : ℝ) * (∑ j ∈ Finset.Icc 1 m, (b j) ^ 2)
            ≤ (2 * Real.log (n : ℝ)) * (10 * (n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul hI_card hsum_b2 hb2_nn (by positivity)
        _ = 20 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
    -- Bound 2: 2 * ∑ k, K k * ∑ b j * b (j + k) ≤ 2 * B * n * (log n)^2
    have hpart2 : (∑ i ∈ I, 2 * ∑ k ∈ Finset.Ico 1 m,
          max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i) *
            ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) ≤
        2 * B * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : (∑ k ∈ Finset.Ico 1 m, ∑ i ∈ I,
          max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i) *
            ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k)) =
          ∑ k ∈ Finset.Ico 1 m,
            (∑ i ∈ I, max 0 (1 - 2 * (k : ℝ) / (2 : ℝ) ^ i)) *
              ∑ j ∈ Finset.Icc 1 (m - k), b j * b (j + k) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.sum_mul]
      rw [hswap]
      have hBn := hB n hn16
      linarith
    -- Bound 3: ∑ i ∈ I, 25 * n * (log n)^2 / 2^i ≤ 50 * n * (log n)^2
    have hpart3 : (∑ i ∈ I, (25 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (2 : ℝ) ^ i) ≤
        50 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : (∑ i ∈ I, (25 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (2 : ℝ) ^ i) =
          (25 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * ∑ i ∈ I, (1 : ℝ) / (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _; ring
      rw [h1]
      have h2 := Conjectures.TriangleLogSaving.Ac4Aux.inv_two_pow_sum_le I
      have hnn : 0 ≤ 25 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
      nlinarith
    linarith
