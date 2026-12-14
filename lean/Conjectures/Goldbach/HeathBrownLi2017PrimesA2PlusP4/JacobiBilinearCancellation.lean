import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiSpin
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CharacterSumBound

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-!
# Bilinear Jacobi Symbol Cancellation

Combines `bilinear_fourth_le_double_cs` and `count_square_products_le` from `JacobiSpin`
with `polya_vinogradov_jacobi_mod4` and `polya_vinogradov_jacobi_Icc` from `CharacterSumBound`
to prove power-saving bilinear cancellation for sums of `α m * β n * (n / m)`.
-/

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgt : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgt hft (le_trans hfa hga)

/-- Elementary divisor bound: for every ε > 0 there exists C > 0 such that
d(k) <= C * k^ε for all k >= 1. -/
theorem divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) ≤ C * (k : ℝ) ^ ε := by
  set P₀ : ℕ := Nat.ceil (Real.exp (1 / ε)) + 1
  set S₀ : Finset ℕ := (Finset.Icc 2 P₀).filter Nat.Prime
  set M₀ : ℝ := max 1 (2 / (ε * Real.log 2))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  set C : ℝ := ∏ _p ∈ S₀, M₀
  have hC_pos : 0 < C := Finset.prod_pos (fun _ _ => hM₀_pos)
  refine ⟨C, hC_pos, fun k hk => ?_⟩
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Express d(k) = prod_{p in k.primeFactors} (k.factorization p + 1)
  have hdiv_prod : (k.divisors.card : ℝ) =
      ∏ p ∈ k.primeFactors, ((k.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : k.divisors.card = ∏ p ∈ k.primeFactors, (k.factorization p + 1) :=
      Nat.card_divisors hk_ne
    rw [hnat, Nat.cast_prod]
  -- Express k^ε = prod_{p in k.primeFactors} (p : ℝ)^(k.factorization p * ε)
  have hk_pow_prod : (k : ℝ) ^ ε =
      ∏ p ∈ k.primeFactors, (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
    have hprod_nat : ∏ p ∈ k.primeFactors, p ^ (k.factorization p) = k := by
      have h := Nat.prod_factorization_pow_eq_self hk_ne
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have hprod_real : (k : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) ^ (k.factorization p)) := by
      conv_lhs => rw [← hprod_nat]
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p _; rw [Nat.cast_pow]
    rw [hprod_real]
    have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) →
        (∏ p ∈ s, f p) ^ ε = ∏ p ∈ s, (f p) ^ ε := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a t))
            (Finset.prod_nonneg (fun p hp => hf p (Finset.mem_insert_of_mem hp))),
          ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]
    rw [hgen k.primeFactors (fun p => (p : ℝ) ^ (k.factorization p)) (fun _ _ => by positivity)]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast (p : ℝ) (k.factorization p), ← Real.rpow_mul hp_nn]
  -- Bound each prime factor ratio
  have hratio_le : ∀ p ∈ k.primeFactors,
      ((k.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) ≤
        if p ∈ S₀ then M₀ else 1 := by
    intro p hp
    have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have he_pos : 1 ≤ k.factorization p := by
      have hne : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      omega
    have he_posR : (1 : ℝ) ≤ (k.factorization p : ℝ) := by exact_mod_cast he_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hden_ge : 1 + (k.factorization p : ℝ) * ε * Real.log (p : ℝ) ≤
        (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h1 := Real.add_one_le_exp (Real.log (p : ℝ) * ((k.factorization p : ℝ) * ε))
      linarith
    have hden_pos : 0 < (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    by_cases hpS : p ∈ S₀
    · rw [if_pos hpS, div_le_iff₀ hden_pos]
      have hnum_le : ((k.factorization p + 1 : ℕ) : ℝ) ≤ 2 * (k.factorization p : ℝ) := by
        push_cast; linarith
      have hden_ge2 : (k.factorization p : ℝ) * (ε * Real.log 2) ≤
          (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
        have h1 : (k.factorization p : ℝ) * ε * Real.log 2 ≤
            (k.factorization p : ℝ) * ε * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left hlogp_ge (by positivity)
        linarith
      have hM₀_ge : 2 / (ε * Real.log 2) ≤ M₀ := le_max_right _ _
      calc ((k.factorization p + 1 : ℕ) : ℝ)
          ≤ 2 * (k.factorization p : ℝ) := hnum_le
        _ = (2 / (ε * Real.log 2)) * ((k.factorization p : ℝ) * (ε * Real.log 2)) := by
            have hne : ε * Real.log 2 ≠ 0 := by positivity
            field_simp
        _ ≤ M₀ * (p : ℝ) ^ ((k.factorization p : ℝ) * ε) :=
            mul_le_mul hM₀_ge hden_ge2 (by positivity) hM₀_pos.le
    · rw [if_neg hpS, div_le_one hden_pos]
      have hp_gt : P₀ < p := by
        by_contra hle
        apply hpS
        simp only [S₀, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hpr.two_le, by omega⟩, hpr⟩
      have hexp_le : Real.exp (1 / ε) ≤ (p : ℝ) := by
        have h1 : Real.exp (1 / ε) ≤ (Nat.ceil (Real.exp (1 / ε)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp (1 / ε)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (1 / ε)) ≤ p)
        linarith
      have hlogp_ge_inv : 1 / ε ≤ Real.log (p : ℝ) := by
        rw [← Real.log_exp (1 / ε)]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hmul : (k.factorization p : ℝ) ≤ (k.factorization p : ℝ) * ε * Real.log (p : ℝ) := by
        have h1 : 1 ≤ ε * Real.log (p : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlogp_ge_inv hε.le
          rwa [mul_one_div_cancel hε.ne'] at this
        nlinarith
      push_cast
      linarith
  -- Combine product
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hk_pos ε), hdiv_prod, hk_pow_prod, ← Finset.prod_div_distrib]
  calc ∏ p ∈ k.primeFactors,
          ((k.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε)
      ≤ ∏ p ∈ k.primeFactors, (if p ∈ S₀ then M₀ else 1) :=
        finset_prod_le_prod_nonneg _ _ _ (fun _ _ => by positivity) hratio_le
    _ = ∏ p ∈ k.primeFactors.filter (fun p => p ∈ S₀), M₀ := by
        rw [Finset.prod_filter]
    _ ≤ ∏ _p ∈ S₀, M₀ := by
        have hsub : k.primeFactors.filter (fun p => p ∈ S₀) ⊆ S₀ := fun p hp => (Finset.mem_filter.mp hp).2
        rw [← Finset.prod_sdiff hsub]
        have hsdiff_ge1 : 1 ≤ ∏ _p ∈ S₀ \ (k.primeFactors.filter (fun p => p ∈ S₀)), M₀ := by
          simpa using finset_prod_le_prod_nonneg
            (S₀ \ (k.primeFactors.filter (fun p => p ∈ S₀)))
            (fun _ => (1 : ℝ)) (fun _ => M₀) (fun _ _ => zero_le_one) (fun _ _ => hM₀_ge1)
        have hfilt_nn : 0 ≤ ∏ _p ∈ k.primeFactors.filter (fun p => p ∈ S₀), M₀ :=
          Finset.prod_nonneg (fun _ _ => hM₀_pos.le)
        nlinarith

/-- Fourth-moment bilinear cancellation for Jacobi symbols over odd `S ⊆ [1, M]`
and `T = {n ∈ [1, N] | n % 4 = r}`. -/
theorem jacobi_bilinear_mod4_fourth_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N r : ℕ), 1 ≤ M → 1 ≤ N →
      ∀ (S : Finset ℕ), S ⊆ (Finset.Icc 1 M).filter Odd →
      ∀ (α β : ℕ → ℝ),
        (∑ m ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r),
            α m * β n * (jacobiSym (n : ℤ) m : ℝ)) ^ 4 ≤
          (∑ m ∈ S, α m ^ 2) ^ 2 *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), β n ^ 2) ^ 2 *
          ((M : ℝ) * (Real.log (M : ℝ) + 1) * (N : ℝ) ^ 2 +
            C * (M : ℝ) ^ (4 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2) := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow hε
  refine ⟨Cd ^ 2, by positivity, fun M N r hM hN S hS α β => ?_⟩
  set T := (Finset.Icc 1 N).filter (fun n => n % 4 = r)
  have hcs := bilinear_fourth_le_double_cs S T α β (fun m n => (jacobiSym (n : ℤ) m : ℝ))
  have hjac_mul : ∑ m₁ ∈ S, ∑ m₂ ∈ S,
        (∑ n ∈ T, (jacobiSym (n : ℤ) m₁ : ℝ) * (jacobiSym (n : ℤ) m₂ : ℝ)) ^ 2 =
      ∑ p ∈ S ×ˢ S, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro m₁ hm₁
    have hm₁_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hm₁)).1).1
    have : NeZero m₁ := ⟨by omega⟩
    apply Finset.sum_congr rfl; intro m₂ hm₂
    have hm₂_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hm₂)).1).1
    have : NeZero m₂ := ⟨by omega⟩
    congr 1
    apply Finset.sum_congr rfl; intro n _
    rw [jacobiSym.mul_right, Int.cast_mul]
  rw [hjac_mul] at hcs
  -- Split S x S into diagonal (IsSquare (p.1 * p.2)) and off-diagonal
  classical
  set Pdiag := (S ×ˢ S).filter (fun p => IsSquare (p.1 * p.2))
  set Poff := (S ×ˢ S).filter (fun p => ¬ IsSquare (p.1 * p.2))
  have hsplit : ∑ p ∈ S ×ˢ S, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 =
      (∑ p ∈ Pdiag, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2) +
      (∑ p ∈ Poff, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => IsSquare (p.1 * p.2)) _).symm
  -- Diagonal bound
  have hdiag : ∑ p ∈ Pdiag, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) * (N : ℝ) ^ 2 := by
    have hTcard : (T.card : ℝ) ≤ (N : ℝ) := by
      have h1 : T.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : T.card ≤ N)
    have htriv : ∀ p ∈ Pdiag, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by
      intro p _
      have habs : |∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)| ≤ (N : ℝ) := by
        calc |∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)|
            ≤ ∑ n ∈ T, |(jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ T, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro n _
              have hle : |jacobiSym (n : ℤ) (p.1 * p.2)| ≤ 1 := by
                rcases jacobiSym.trichotomy (n : ℤ) (p.1 * p.2) with h | h | h <;> simp [h]
              exact_mod_cast hle
          _ = (T.card : ℝ) := by simp
          _ ≤ (N : ℝ) := hTcard
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hPdiag_sub : Pdiag ⊆ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2)) := by
      intro p hp
      simp only [Pdiag, Finset.mem_filter, Finset.mem_product] at hp ⊢
      have h1 := (Finset.mem_filter.mp (hS hp.1.1)).1
      have h2 := (Finset.mem_filter.mp (hS hp.1.2)).1
      exact ⟨⟨h1, h2⟩, hp.2⟩
    have hPdiag_card : (Pdiag.card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
      have h1 : (Pdiag.card : ℝ) ≤
          (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => IsSquare (p.1 * p.2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hPdiag_sub
      exact h1.trans (count_square_products_le hM)
    calc ∑ p ∈ Pdiag, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2
        ≤ ∑ _p ∈ Pdiag, (N : ℝ) ^ 2 := Finset.sum_le_sum htriv
      _ = (Pdiag.card : ℝ) * (N : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hPdiag_card (sq_nonneg _)
  -- Off-diagonal bound via Pólya-Vinogradov + divisor_card_le_rpow
  have hoff : ∑ p ∈ Poff, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 ≤
      Cd ^ 2 * (M : ℝ) ^ (4 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hterm : ∀ p ∈ Poff,
        (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 ≤
          Cd ^ 2 * (M : ℝ) ^ (2 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by
      intro p hp
      simp only [Poff, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, hnsq⟩
      have hm1 := Finset.mem_filter.mp (hS hp1)
      have hm2 := Finset.mem_filter.mp (hS hp2)
      simp only [Finset.mem_Icc] at hm1 hm2
      have hodd : Odd (p.1 * p.2) := hm1.2.mul hm2.2
      have hpos : 1 ≤ p.1 * p.2 := by nlinarith [hm1.1.1, hm2.1.1]
      have hge2 : 2 ≤ p.1 * p.2 := by
        have hne1 : p.1 * p.2 ≠ 1 := by
          intro h1; exact hnsq ⟨1, by omega⟩
        omega
      have hle_M2 : p.1 * p.2 ≤ M ^ 2 := by nlinarith [hm1.1.2, hm2.1.2]
      have hpv := polya_vinogradov_jacobi_mod4 hodd hge2 hnsq N r
      have hdiv_p := hdiv (p.1 * p.2) hpos
      have hprod_leR : ((p.1 * p.2 : ℕ) : ℝ) ≤ (M : ℝ) ^ (2 : ℕ) := by exact_mod_cast hle_M2
      have hpow_div : ((p.1 * p.2 : ℕ) : ℝ) ^ ε ≤ (M : ℝ) ^ (2 * ε) := by
        calc ((p.1 * p.2 : ℕ) : ℝ) ^ ε
            ≤ ((M : ℝ) ^ (2 : ℕ)) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hprod_leR hε.le
          _ = (M : ℝ) ^ (2 * ε) := by
              rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le]; norm_num
      have hsqrt_le : Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) ≤ (M : ℝ) := by
        rw [Real.sqrt_le_left hM_pos.le]
        exact hprod_leR
      have hlog_le : Real.log ((p.1 * p.2 : ℕ) : ℝ) + 1 ≤ 2 * Real.log (M : ℝ) + 1 := by
        have h1 : Real.log ((p.1 * p.2 : ℕ) : ℝ) ≤ Real.log ((M : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < p.1 * p.2)) hprod_leR
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        linarith
      have habs : |∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)| ≤
          Cd * (M : ℝ) ^ (1 + 2 * ε) * (2 * Real.log (M : ℝ) + 1) := by
        have h1 : ((p.1 * p.2).divisors.card : ℝ) ≤ Cd * (M : ℝ) ^ (2 * ε) :=
          hdiv_p.trans (mul_le_mul_of_nonneg_left hpow_div hCd_pos.le)
        have hpow_comb : (M : ℝ) ^ (2 * ε) * (M : ℝ) = (M : ℝ) ^ (1 + 2 * ε) := by
          have h := Real.rpow_add hM_pos (1 : ℝ) (2 * ε)
          rw [Real.rpow_one] at h
          linarith
        calc |∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)|
            ≤ ((p.1 * p.2).divisors.card : ℝ) * Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) *
                (Real.log ((p.1 * p.2 : ℕ) : ℝ) + 1) := hpv
          _ ≤ (Cd * (M : ℝ) ^ (2 * ε)) * (M : ℝ) * (2 * Real.log (M : ℝ) + 1) := by
              apply mul_le_mul _ hlog_le (by
                have : 0 ≤ Real.log ((p.1 * p.2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
                linarith) (by positivity)
              exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = Cd * ((M : ℝ) ^ (2 * ε) * (M : ℝ)) * (2 * Real.log (M : ℝ) + 1) := by ring
          _ = Cd * (M : ℝ) ^ (1 + 2 * ε) * (2 * Real.log (M : ℝ) + 1) := by rw [hpow_comb]
      have hsq : (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 ≤
          (Cd * (M : ℝ) ^ (1 + 2 * ε) * (2 * Real.log (M : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hpow2 : ((M : ℝ) ^ (1 + 2 * ε)) ^ (2 : ℕ) = (M : ℝ) ^ (2 + 4 * ε) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_pos.le]
        congr 1; ring
      calc (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2
          ≤ (Cd * (M : ℝ) ^ (1 + 2 * ε) * (2 * Real.log (M : ℝ) + 1)) ^ 2 := hsq
        _ = Cd ^ 2 * ((M : ℝ) ^ (1 + 2 * ε)) ^ (2 : ℕ) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by ring
        _ = Cd ^ 2 * (M : ℝ) ^ (2 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by rw [hpow2]
    have hPoff_card : (Poff.card : ℝ) ≤ (M : ℝ) ^ (2 : ℕ) := by
      have h1 : Poff.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : S.card ≤ M := by
        have ha : S.card ≤ (Finset.Icc 1 M).card :=
          Finset.card_le_card (hS.trans (Finset.filter_subset _ _))
        rw [Nat.card_Icc] at ha; omega
      have h3 : (S ×ˢ S).card ≤ M ^ 2 := by
        rw [Finset.card_product, sq]; exact Nat.mul_le_mul h2 h2
      exact_mod_cast h1.trans h3
    have hpow4 : (M : ℝ) ^ (2 : ℕ) * (M : ℝ) ^ (2 + 4 * ε) = (M : ℝ) ^ (4 + 4 * ε) := by
      rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM_pos]
      congr 1; norm_num; ring
    calc ∑ p ∈ Poff, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2
        ≤ ∑ _p ∈ Poff, (Cd ^ 2 * (M : ℝ) ^ (2 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (Poff.card : ℝ) * (Cd ^ 2 * (M : ℝ) ^ (2 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ (2 : ℕ) * (Cd ^ 2 * (M : ℝ) ^ (2 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hPoff_card (by positivity)
      _ = Cd ^ 2 * ((M : ℝ) ^ (2 : ℕ) * (M : ℝ) ^ (2 + 4 * ε)) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by ring
      _ = Cd ^ 2 * (M : ℝ) ^ (4 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by rw [hpow4]
  have hcomb : ∑ p ∈ S ×ˢ S, (∑ n ∈ T, (jacobiSym (n : ℤ) (p.1 * p.2) : ℝ)) ^ 2 ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) * (N : ℝ) ^ 2 +
        Cd ^ 2 * (M : ℝ) ^ (4 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by
    rw [hsplit]; exact add_le_add hdiag hoff
  exact hcs.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))

/-- Convenience L-infinity bound: when `|α m| <= A` and `|β n| <= B`, taking the fourth root
of `jacobi_bilinear_mod4_fourth_bound` gives explicit power-saving cancellation
whenever `M <= N^(1 - 3ε)`. -/
theorem jacobi_bilinear_mod4_abs_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N r : ℕ), 1 ≤ M → 1 ≤ N →
      ∀ (S : Finset ℕ), S ⊆ (Finset.Icc 1 M).filter Odd →
      ∀ (α β : ℕ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ m ∈ S, |α m| ≤ A) →
      (∀ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), |β n| ≤ B) →
        |∑ m ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r),
            α m * β n * (jacobiSym (n : ℤ) m : ℝ)| ≤
          C * A * B *
            ((M : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * (Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 4) +
              (M : ℝ) ^ ((3 : ℝ) / 2 + ε) * (N : ℝ) ^ ((1 : ℝ) / 2) *
                (2 * Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C4, hC4_pos, h4⟩ := jacobi_bilinear_mod4_fourth_bound hε
  set C : ℝ := max 1 (C4 ^ ((1 : ℝ) / 4))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun M N r hM hN S hS α β A B hA hB hα hβ => ?_⟩
  set T := (Finset.Icc 1 N).filter (fun n => n % 4 = r)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hS_card : (S.card : ℝ) ≤ (M : ℝ) := by
    have ha : S.card ≤ (Finset.Icc 1 M).card :=
      Finset.card_le_card (hS.trans (Finset.filter_subset _ _))
    rw [Nat.card_Icc] at ha; exact_mod_cast (by omega : S.card ≤ M)
  have hT_card : (T.card : ℝ) ≤ (N : ℝ) := by
    have ha : T.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at ha; exact_mod_cast (by omega : T.card ≤ N)
  have hα2 : ∑ m ∈ S, α m ^ 2 ≤ A ^ 2 * (M : ℝ) := by
    calc ∑ m ∈ S, α m ^ 2
        ≤ ∑ _m ∈ S, A ^ 2 := Finset.sum_le_sum (fun m hm => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα m hm) 2)
      _ = (S.card : ℝ) * A ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * A ^ 2 := mul_le_mul_of_nonneg_right hS_card (sq_nonneg _)
      _ = A ^ 2 * (M : ℝ) := by ring
  have hβ2 : ∑ n ∈ T, β n ^ 2 ≤ B ^ 2 * (N : ℝ) := by
    calc ∑ n ∈ T, β n ^ 2
        ≤ ∑ _n ∈ T, B ^ 2 := Finset.sum_le_sum (fun n hn => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ n hn) 2)
      _ = (T.card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_right hT_card (sq_nonneg _)
      _ = B ^ 2 * (N : ℝ) := by ring
  set U := (M : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * (Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 4)
  set V := (M : ℝ) ^ ((3 : ℝ) / 2 + ε) * (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 2)
  have hU_nn : 0 ≤ U := by positivity
  have hV_nn : 0 ≤ V := by positivity
  have hU4 : U ^ 4 = (M : ℝ) ^ 3 * (N : ℝ) ^ 4 * (Real.log (M : ℝ) + 1) := by
    dsimp only [U]
    have h1 : ((M : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (M : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hM_pos.le]; norm_num
    have h2 : ((Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = Real.log (M : ℝ) + 1 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
    calc ((M : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * (Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 4
        = ((M : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) * (N : ℝ) ^ 4 * ((Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by ring
      _ = (M : ℝ) ^ 3 * (N : ℝ) ^ 4 * (Real.log (M : ℝ) + 1) := by rw [h1, h2]
  have hV4 : V ^ 4 = (M : ℝ) ^ (6 + 4 * ε) * (N : ℝ) ^ 2 * (2 * Real.log (M : ℝ) + 1) ^ 2 := by
    dsimp only [V]
    have h1 : ((M : ℝ) ^ ((3 : ℝ) / 2 + ε)) ^ (4 : ℕ) = (M : ℝ) ^ (6 + 4 * ε) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hM_pos.le]; congr 1; ring
    have h2 : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le]; norm_num
    have h3 : ((2 * Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) = (2 * Real.log (M : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
    calc ((M : ℝ) ^ ((3 : ℝ) / 2 + ε) * (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 4
        = ((M : ℝ) ^ ((3 : ℝ) / 2 + ε)) ^ (4 : ℕ) * ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) *
            ((2 * Real.log (M : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) := by ring
      _ = (M : ℝ) ^ (6 + 4 * ε) * (N : ℝ) ^ 2 * (2 * Real.log (M : ℝ) + 1) ^ 2 := by rw [h1, h2, h3]
  have hC4_le : C4 ≤ C ^ 4 := by
    have h1 : C4 ^ ((1 : ℝ) / 4) ≤ C := le_max_right _ _
    have h2 : (C4 ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ C ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hC4_pos.le] at h2
    norm_num at h2
    exact h2
  have hC1_le : (1 : ℝ) ≤ C ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hC_ge1 4
    simpa using this
  have hM6 : (M : ℝ) ^ 2 * (M : ℝ) ^ (4 + 4 * ε) = (M : ℝ) ^ (6 + 4 * ε) := by
    rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM_pos]
    congr 1; norm_num; ring
  have h4bound : (∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)) ^ 4 ≤
      (C * A * B * (U + V)) ^ 4 := by
    have hstep1 := h4 M N r hM hN S hS α β
    have hαβ : (∑ m ∈ S, α m ^ 2) ^ 2 * (∑ n ∈ T, β n ^ 2) ^ 2 ≤
        (A ^ 2 * (M : ℝ)) ^ 2 * (B ^ 2 * (N : ℝ)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hα2 2)
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hβ2 2)
        (sq_nonneg _) (sq_nonneg _)
    have hinner_nn : 0 ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) * (N : ℝ) ^ 2 +
        C4 * (M : ℝ) ^ (4 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2 := by positivity
    have hU4V4 : U ^ 4 + V ^ 4 ≤ (U + V) ^ 4 := by
      have : (U + V) ^ 4 = U ^ 4 + 4 * U ^ 3 * V + 6 * U ^ 2 * V ^ 2 + 4 * U * V ^ 3 + V ^ 4 := by ring
      have : 0 ≤ 4 * U ^ 3 * V + 6 * U ^ 2 * V ^ 2 + 4 * U * V ^ 3 := by positivity
      linarith
    calc (∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)) ^ 4
        ≤ (A ^ 2 * (M : ℝ)) ^ 2 * (B ^ 2 * (N : ℝ)) ^ 2 *
            ((M : ℝ) * (Real.log (M : ℝ) + 1) * (N : ℝ) ^ 2 +
              C4 * (M : ℝ) ^ (4 + 4 * ε) * (2 * Real.log (M : ℝ) + 1) ^ 2) :=
          hstep1.trans (mul_le_mul_of_nonneg_right hαβ hinner_nn)
      _ = A ^ 4 * B ^ 4 * (1 * U ^ 4 + C4 * V ^ 4) := by
          rw [hU4, hV4, ← hM6]; ring
      _ ≤ A ^ 4 * B ^ 4 * (C ^ 4 * U ^ 4 + C ^ 4 * V ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_right hC1_le (by positivity))
            (mul_le_mul_of_nonneg_right hC4_le (by positivity))
      _ = C ^ 4 * A ^ 4 * B ^ 4 * (U ^ 4 + V ^ 4) := by ring
      _ ≤ C ^ 4 * A ^ 4 * B ^ 4 * (U + V) ^ 4 :=
          mul_le_mul_of_nonneg_left hU4V4 (by positivity)
      _ = (C * A * B * (U + V)) ^ 4 := by ring
  have habs4 : |∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)| ^ 4 ≤
      (C * A * B * (U + V)) ^ 4 := by
    have hpow_abs : |∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)| ^ 4 =
        (∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)) ^ 4 := by
      have : (4 : ℕ) = 2 * 2 := by norm_num
      rw [this, pow_mul, sq_abs, ← pow_mul]
    rwa [hpow_abs]
  by_contra hlt
  push_neg at hlt
  have hgt4 : (C * A * B * (U + V)) ^ 4 < |∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)| ^ 4 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
