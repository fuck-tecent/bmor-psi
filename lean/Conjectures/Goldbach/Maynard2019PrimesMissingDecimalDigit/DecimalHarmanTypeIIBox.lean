import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanTypeII1

/-!
# Harman Type II Shared Box, Strip, and Prime-Collapse Machinery

Provides the reusable lemmas that close Terms 4, 5, 6, and 7 of `harmanTypeIISum`:
1. `collapse_1prime_sift_le`, `collapse_2primes_sift_le`, `collapse_3primes_sift_le`:
   collapse `1`, `2`, or `3` extra primes `≥ z₁` into `siftSet (10^k) d z₁` with multiplicity `≤ 20^s`.
2. `strip_mul_near_target_brun_le`: Brun bound for any `t ∈ {1, 2, 3, 4}` primes whose product lies in a
   ratio-`X^{c/M}` strip around a target `Z` (with product `≤ X^{6445/10000}`).
3. `strip_pq2_near_target_brun_le`: Brun bound for `(p, q)` with `p * q ≤ X^{6445/10000}` and `p * q^2`
   in a ratio-`X^{c/M}` strip around `Z`.
4. `strip_r_pprime_brun_le`: Brun bound for `(r, p')` with `r * p' ≤ X^{6445/10000}` and `r ≤ p' ≤ r * X^{c/M}`.
5. `interior_box_bucket_typeII_le`: applies `typeII_uncoupled_siftSet_le` to any Cartesian product
   of pairwise-distinct prime buckets (`1..4` buckets in `U_set`, `0..2` buckets in `V_set`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset Filter

section ExtraPrimeCollapse

/-- Collapse `1` extra prime `p ∈ P` (`P ⊆ primeIco z (10^k)`) and `m ∈ siftSet (10^k) (d * p) z`
into `w = p * m ∈ siftSet (10^k) d z` with multiplicity at most `20` (for `z ≥ (10^k)^(1/20)`). -/
lemma collapse_1prime_sift_le {k z d : ℕ} (hd : 1 ≤ d)
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z ≤ p) (f : ℕ → ℝ) :
    ∑ p ∈ P, ∑ m ∈ siftSet (10 ^ k) (d * p) z, |f (d * p * m)| ≤
      20 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)| := by
  set Pairs := P.sigma (fun p => siftSet (10 ^ k) (d * p) z)
  have hmap : ∀ y ∈ Pairs, y.1 * y.2 ∈ siftSet (10 ^ k) d z := by
    intro ⟨p, m⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hp, hm⟩
    have hp' := hP p hp
    rcases mem_siftSet.mp hm with ⟨hm1, _, hlt, hmr⟩
    have hmul_lt : d * (p * m) < 10 ^ k := by rwa [← mul_assoc]
    have hwX : p * m < 10 ^ k := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hd) hmul_lt
    exact mem_siftSet.mpr ⟨Nat.mul_pos hp'.1.one_le hm1, hwX, hmul_lt,
      isRough_mul (prime_isRough_of_ge hp'.1 hp'.2) hmr⟩
  have hfib : ∀ w ∈ siftSet (10 ^ k) d z, (Pairs.filter (fun y => y.1 * y.2 = w)).card ≤ 20 := by
    intro w hw
    set Fw := Pairs.filter (fun y => y.1 * y.2 = w)
    have hinj : Set.InjOn (fun y : Σ _p : ℕ, ℕ => y.1) (Fw : Set _) := by
      intro ⟨p₁, m₁⟩ hy₁ ⟨p₂, m₂⟩ hy₂ heq
      dsimp only at heq
      have hp1_pos : 0 < p₁ := (hP p₁ (Finset.mem_sigma.mp (Finset.mem_filter.mp hy₁).1).1).1.pos
      have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hp1_pos
        ((Finset.mem_filter.mp hy₁).2.trans (by rw [heq]; exact (Finset.mem_filter.mp hy₂).2.symm))
      subst heq; subst hm_eq; rfl
    rw [← Finset.card_image_of_injOn hinj]
    have hw' := mem_siftSet.mp hw
    refine card_prime_divisors_le_20 hw'.1 hw'.2.1 hz20 hw'.2.2.2 _ fun p hp_im => ?_
    rcases Finset.mem_image.mp hp_im with ⟨⟨p', m'⟩, hyF, rfl⟩
    exact ⟨(hP p' (Finset.mem_sigma.mp (Finset.mem_filter.mp hyF).1).1).1,
      ⟨m', (Finset.mem_filter.mp hyF).2.symm⟩⟩
  calc ∑ p ∈ P, ∑ m ∈ siftSet (10 ^ k) (d * p) z, |f (d * p * m)|
      = ∑ y ∈ Pairs, |f (d * (y.1 * y.2))| := by
          rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
    _ = ∑ w ∈ siftSet (10 ^ k) d z, ∑ y ∈ Pairs.filter (fun y => y.1 * y.2 = w), |f (d * (y.1 * y.2))| :=
          (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ w ∈ siftSet (10 ^ k) d z, 20 * |f (d * w)| := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]), Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib w hw) (abs_nonneg _)
    _ = 20 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)| := (Finset.mul_sum _ _ _).symm

/-- Collapse `2` extra primes `p₁ ∈ P₁, p₂ ∈ P₂` into `siftSet (10^k) d z` with multiplicity `≤ 400`. -/
lemma collapse_2primes_sift_le {k z d : ℕ} (hd : 1 ≤ d)
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (P₁ P₂ : Finset ℕ) (hP₁ : ∀ p ∈ P₁, p.Prime ∧ z ≤ p) (hP₂ : ∀ p ∈ P₂, p.Prime ∧ z ≤ p)
    (f : ℕ → ℝ) :
    ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, ∑ m ∈ siftSet (10 ^ k) (d * p₁ * p₂) z, |f (d * p₁ * p₂ * m)| ≤
      400 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)| := by
  have h1 : ∀ p₁ ∈ P₁, ∑ p₂ ∈ P₂, ∑ m ∈ siftSet (10 ^ k) (d * p₁ * p₂) z, |f (d * p₁ * p₂ * m)| ≤
      20 * ∑ w ∈ siftSet (10 ^ k) (d * p₁) z, |f (d * p₁ * w)| := fun p₁ hp₁ =>
    collapse_1prime_sift_le (Nat.mul_pos hd (hP₁ p₁ hp₁).1.one_le) hz20 P₂ hP₂ f
  calc ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, ∑ m ∈ siftSet (10 ^ k) (d * p₁ * p₂) z, |f (d * p₁ * p₂ * m)|
      ≤ ∑ p₁ ∈ P₁, (20 * ∑ w ∈ siftSet (10 ^ k) (d * p₁) z, |f (d * p₁ * w)|) := Finset.sum_le_sum h1
    _ = 20 * ∑ p₁ ∈ P₁, ∑ w ∈ siftSet (10 ^ k) (d * p₁) z, |f (d * p₁ * w)| := (Finset.mul_sum _ _ _).symm
    _ ≤ 20 * (20 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)|) :=
          mul_le_mul_of_nonneg_left (collapse_1prime_sift_le hd hz20 P₁ hP₁ f) (by norm_num)
    _ = 400 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)| := by ring

/-- Collapse `3` extra primes `p₁ ∈ P₁, p₂ ∈ P₂, p₃ ∈ P₃` into `siftSet (10^k) d z` with multiplicity `≤ 8000`. -/
lemma collapse_3primes_sift_le {k z d : ℕ} (hd : 1 ≤ d)
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (P₁ P₂ P₃ : Finset ℕ) (hP₁ : ∀ p ∈ P₁, p.Prime ∧ z ≤ p)
    (hP₂ : ∀ p ∈ P₂, p.Prime ∧ z ≤ p) (hP₃ : ∀ p ∈ P₃, p.Prime ∧ z ≤ p) (f : ℕ → ℝ) :
    ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, ∑ p₃ ∈ P₃, ∑ m ∈ siftSet (10 ^ k) (d * p₁ * p₂ * p₃) z, |f (d * p₁ * p₂ * p₃ * m)| ≤
      8000 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)| := by
  have h1 : ∀ p₁ ∈ P₁, ∑ p₂ ∈ P₂, ∑ p₃ ∈ P₃, ∑ m ∈ siftSet (10 ^ k) (d * p₁ * p₂ * p₃) z, |f (d * p₁ * p₂ * p₃ * m)| ≤
      400 * ∑ w ∈ siftSet (10 ^ k) (d * p₁) z, |f (d * p₁ * w)| := fun p₁ hp₁ =>
    collapse_2primes_sift_le (Nat.mul_pos hd (hP₁ p₁ hp₁).1.one_le) hz20 P₂ P₃ hP₂ hP₃ f
  calc ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, ∑ p₃ ∈ P₃, ∑ m ∈ siftSet (10 ^ k) (d * p₁ * p₂ * p₃) z, |f (d * p₁ * p₂ * p₃ * m)|
      ≤ ∑ p₁ ∈ P₁, (400 * ∑ w ∈ siftSet (10 ^ k) (d * p₁) z, |f (d * p₁ * w)|) := Finset.sum_le_sum h1
    _ = 400 * ∑ p₁ ∈ P₁, ∑ w ∈ siftSet (10 ^ k) (d * p₁) z, |f (d * p₁ * w)| := (Finset.mul_sum _ _ _).symm
    _ ≤ 400 * (20 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)|) :=
          mul_le_mul_of_nonneg_left (collapse_1prime_sift_le hd hz20 P₁ hP₁ f) (by norm_num)
    _ = 8000 * ∑ w ∈ siftSet (10 ^ k) d z, |f (d * w)| := by ring

end ExtraPrimeCollapse

section BoundaryStripBrun

/-- **General Pinned-Prime Boundary-Strip Brun Bound**:
Given ANY finite set `R` of `z`-rough base integers `d_rest` (with multiplicity `≤ C_R_mult` for
`d_rest = r`, reciprocal sum `∑_{x ∈ R} 1 / d_rest x ≤ C_R_inv`), and for each `x ∈ R` a strip
`primeIco (A x) (B x)` satisfying `z ≤ A x ≤ B x ≤ 10^k`, `B x ≤ A x * (10^k)^c_exp`, and
`d_rest x * p ≤ D_max ≤ (10^k)^(6445/10000)` for all `p ∈ primeIco (A x) (B x)`:
the double sum over `x ∈ R` and `p ∈ primeIco (A x) (B x)` of
`∑ m ∈ siftSet (10^k) (d_rest x * p) z, |decimalHarmanWeight a₀ k (d_rest x * p * m)|`
is bounded by `2 * 10^9 * C_R_inv * (6000 * c_exp + 6000 / k) * (9^k / k) + 40 * C_R_mult * 9^k / k^3`! -/
theorem pinned_prime_strip_brun_le {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ {ι : Type*} [DecidableEq ι] (R : Finset ι) (d_rest A B : ι → ℕ)
        (D_max z : ℕ) (c_exp C_R_inv C_R_mult : ℝ),
        0 ≤ c_exp → 0 ≤ C_R_inv → 0 ≤ C_R_mult →
        (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ) →
        (∀ x ∈ R, 1 ≤ d_rest x ∧ isRough z (d_rest x) ∧ z ≤ A x ∧ A x ≤ B x ∧ B x ≤ 10 ^ k ∧
          (B x : ℝ) ≤ (A x : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ c_exp) →
        (∀ r : ℕ, ((R.filter (fun x => d_rest x = r)).card : ℝ) ≤ C_R_mult) →
        (∑ x ∈ R, (1 : ℝ) / (d_rest x : ℝ)) ≤ C_R_inv →
        ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_max),
          ∑ m ∈ siftSet (10 ^ k) (d_rest x * p) z, |decimalHarmanWeight a₀ k (d_rest x * p * m)| ≤
          2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (C_R_inv * (6000 * c_exp + 6000 / (k : ℝ))) +
            40 * C_R_mult * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  obtain ⟨K_br, hK_br500, hK_br⟩ := diag_indexed_brun_le ha₀
  obtain ⟨K_pi, hK_pi500, hK_pi⟩ := eventually_primeIco_inv_bounds
  refine ⟨max K_br K_pi, le_trans hK_br500 (le_max_left _ _), fun k hk {ι} _ R d_rest A B D_max z c_exp C_R_inv C_R_mult
      hc_exp hCR_inv hCR_mult hD_max hz20 hR hR_mult hR_inv => ?_⟩
  have hk_br : K_br ≤ k := le_trans (le_max_left _ _) hk
  have hk_pi : K_pi ≤ k := le_trans (le_max_right _ _) hk
  have hX1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hz2500 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hz20
  have hpi_gen := (hK_pi k hk_pi).1
  set I_idx := R.sigma (fun x => (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_max))
  have hrew : ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_max),
        ∑ m ∈ siftSet (10 ^ k) (d_rest x * p) z, |decimalHarmanWeight a₀ k (d_rest x * p * m)| =
      ∑ y ∈ I_idx, (1 : ℝ) * ∑ m ∈ siftSet (10 ^ k) (d_rest y.1 * y.2) z,
        |decimalHarmanWeight a₀ k (d_rest y.1 * y.2 * m)| := by
    simp_rw [one_mul]
    exact (Finset.sum_sigma R (fun x => (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_max))
      (fun y => ∑ m ∈ siftSet (10 ^ k) (d_rest y.1 * y.2) z, |decimalHarmanWeight a₀ k (d_rest y.1 * y.2 * m)|)).symm
  rw [hrew]
  have hI_prop : ∀ y ∈ I_idx, (0 : ℝ) ≤ 1 ∧ 1 ≤ d_rest y.1 * y.2 ∧ d_rest y.1 * y.2 ≤ D_max ∧
      isRough z (d_rest y.1 * y.2) := by
    intro ⟨x, p⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hx, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hle⟩
    have hx' := hR x hx
    have hp' := Finset.mem_filter.mp hp_ico
    exact ⟨zero_le_one, Nat.mul_pos hx'.1 hp'.2.one_le, hle,
      isRough_mul hx'.2.1 (prime_isRough_of_ge hp'.2 (hx'.2.2.1.trans (Finset.mem_Ico.mp hp'.1).1))⟩
  have hfib : ∀ d ∈ Finset.Icc 1 D_max,
      ∑ _y ∈ I_idx.filter (fun y => d_rest y.1 * y.2 = d), (1 : ℝ) ≤ 20 * C_R_mult := by
    intro d hd
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    set F := I_idx.filter (fun y => d_rest y.1 * y.2 = d)
    by_cases hemp : F = ∅
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨⟨x₀, p₀⟩, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hd_rough : isRough z d := by
      rw [← (Finset.mem_filter.mp hy₀).2]; exact (hI_prop ⟨x₀, p₀⟩ (Finset.mem_filter.mp hy₀).1).2.2.2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_lt : d < 10 ^ k := by
      have h1 : (d : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans hD_max
      have hXgt1 : (1 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by
        have hk500 : 500000 ≤ k := le_trans hK_br500 hk_br
        exact_mod_cast (show 1 < 10 ^ k by
          calc 1 < 10 ^ 1 := by norm_num
            _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) < ((10 ^ k : ℕ) : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (6445 : ℝ) / 10000 < 1)
      exact_mod_cast (h1.trans_lt h2)
    have hP_card : (F.image (fun y : Σ _x : ι, ℕ => y.2)).card ≤ 20 := by
      refine card_prime_divisors_le_20 hd1 hd_lt hz20 hd_rough _ fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨⟨x, p'⟩, hyF, rfl⟩
      have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hyF).1).2).1).2
      exact ⟨hp_pr, ⟨d_rest x, by rw [mul_comm]; exact (Finset.mem_filter.mp hyF).2.symm⟩⟩
    have hcard_fib : (F.card : ℝ) = ∑ p ∈ F.image (fun y : Σ _x : ι, ℕ => y.2),
        ((F.filter (fun y => y.2 = p)).card : ℝ) := by
      rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (f := fun y : Σ _x : ι, ℕ => y.2)
        (fun y hy => Finset.mem_image_of_mem _ hy)]
    rw [hcard_fib]
    calc ∑ p ∈ F.image (fun y : Σ _x : ι, ℕ => y.2), ((F.filter (fun y => y.2 = p)).card : ℝ)
        ≤ ∑ _p ∈ F.image (fun y : Σ _x : ι, ℕ => y.2), C_R_mult := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_image.mp hp with ⟨⟨x₁, p₁⟩, hy₁, rfl⟩
          have hp1_pos : 0 < p₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hy₁).1).2).1).2.pos
          set Fp := F.filter (fun y => y.2 = p₁)
          have hinj_x : Set.InjOn (fun y : Σ _x : ι, ℕ => y.1) (Fp : Set _) := by
            intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            dsimp only at heq; subst heq
            have hb1 : b₁ = p₁ := (Finset.mem_filter.mp h₁).2
            have hb2 : b₂ = p₁ := (Finset.mem_filter.mp h₂).2
            subst hb1; subst hb2; rfl
          have hsub_R : Fp.image (fun y : Σ _x : ι, ℕ => y.1) ⊆ R.filter (fun x => d_rest x = d / p₁) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨⟨x', b'⟩, hy', rfl⟩
            have hyF := (Finset.mem_filter.mp hy').1
            have hb' : b' = p₁ := (Finset.mem_filter.mp hy').2
            have hmul : d_rest x' * p₁ = d := by rw [← hb']; exact (Finset.mem_filter.mp hyF).2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (Finset.mem_filter.mp hyF).1).1,
              by rw [← hmul, Nat.mul_div_cancel _ hp1_pos]⟩
          have hcard_le : Fp.card ≤ (R.filter (fun x => d_rest x = d / p₁)).card := by
            rw [← Finset.card_image_of_injOn hinj_x]; exact Finset.card_le_card hsub_R
          exact (Nat.cast_le.mpr hcard_le).trans (hR_mult (d / p₁))
      _ = ((F.image (fun y : Σ _x : ι, ℕ => y.2)).card : ℝ) * C_R_mult := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 20 * C_R_mult := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP_card) hCR_mult
  have hinv_le : ∑ y ∈ I_idx, (1 : ℝ) / ((d_rest y.1 * y.2 : ℕ) : ℝ) ≤
      C_R_inv * (6000 * c_exp + 6000 / (k : ℝ)) := by
    rw [Finset.sum_sigma]
    calc ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_max),
            (1 : ℝ) / ((d_rest x * p : ℕ) : ℝ)
        ≤ ∑ x ∈ R, (1 / (d_rest x : ℝ)) * ∑ p ∈ primeIco (A x) (B x), (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans_eq ?_
          refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_mul]; ring
      _ ≤ ∑ x ∈ R, (1 / (d_rest x : ℝ)) * (6000 * c_exp + 6000 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hx' := hR x hx
          exact hpi_gen (A x) (B x) c_exp hc_exp (hz2500.trans (Nat.cast_le.mpr hx'.2.2.1))
            hx'.2.2.2.1 hx'.2.2.2.2.1 hx'.2.2.2.2.2
      _ = (∑ x ∈ R, (1 : ℝ) / (d_rest x : ℝ)) * (6000 * c_exp + 6000 / (k : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_R_inv * (6000 * c_exp + 6000 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hR_inv (by positivity)
  have hbr := hK_br k hk_br I_idx (fun y => d_rest y.1 * y.2) (fun _ => 1) D_max z (20 * C_R_mult)
    (C_R_inv * (6000 * c_exp + 6000 / (k : ℝ))) (by positivity) hD_max hz2500 hI_prop hfib hinv_le
  refine hbr.trans_eq ?_
  ring

/-- Helper: given a positive real interval `[lo, hi]` with `hi ≤ lo * X^c` and `z ≤ 10^k`, build
natural interval `[A, B)` containing all `p ∈ primeIco z (10^k)` with `lo ≤ p ≤ hi` and satisfying
`z ≤ A ≤ B ≤ 10^k` and `B ≤ A * X^{c + 1/M}` (whenever `2 ≤ X^{1/M}` and `z ≥ 2`). -/
lemma strip_nat_bounds_of_real {k M z : ℕ} {lo hi c_exp : ℝ}
    (hz2 : 2 ≤ z) (hzX : z ≤ 10 ^ k) (hlo_pos : 0 < lo) (hlo_hi : lo ≤ hi) (hc : 0 ≤ c_exp)
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hhi_le : hi ≤ lo * ((10 ^ k : ℕ) : ℝ) ^ c_exp) :
    let A : ℕ := min (10 ^ k) (max z (Nat.ceil lo))
    let B : ℕ := min (10 ^ k) (max A (⌊hi⌋₊ + 1))
    z ≤ A ∧ A ≤ B ∧ B ≤ 10 ^ k ∧
    (B : ℝ) ≤ (A : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ (c_exp + (1 : ℝ) / (M : ℝ)) ∧
    (∀ p ∈ primeIco z (10 ^ k), lo ≤ (p : ℝ) → (p : ℝ) ≤ hi → p ∈ primeIco A B) := by
  intro A B
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hA_ge_z : z ≤ A := le_min hzX (le_max_left _ _)
  have hA_le_X : A ≤ 10 ^ k := min_le_left _ _
  have hA_ge2 : 2 ≤ A := le_trans hz2 hA_ge_z
  have hB_le_X : B ≤ 10 ^ k := min_le_left _ _
  have hA_le_B : A ≤ B := le_min hA_le_X (le_max_left _ _)
  have hB_le_ratio : (B : ℝ) ≤ (A : ℝ) * X ^ (c_exp + (1 : ℝ) / (M : ℝ)) := by
    by_cases hAX : max z (Nat.ceil lo) ≤ 10 ^ k
    · have hA_eq : A = max z (Nat.ceil lo) := min_eq_right hAX
      have hA_ge_lo : lo ≤ (A : ℝ) := by
        rw [hA_eq]; exact (Nat.le_ceil lo).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hsplit : X ^ (c_exp + (1 : ℝ) / (M : ℝ)) = X ^ c_exp * X ^ ((1 : ℝ) / (M : ℝ)) :=
        Real.rpow_add hXpos _ _
      have hB1 : (B : ℝ) ≤ ((max A (⌊hi⌋₊ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      refine hB1.trans ?_
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · have h1 : 1 ≤ X ^ (c_exp + (1 : ℝ) / (M : ℝ)) := Real.one_le_rpow hX1 (by positivity)
        calc (A : ℝ) = (A : ℝ) * 1 := (mul_one _).symm
          _ ≤ (A : ℝ) * X ^ (c_exp + (1 : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      · have hfl : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (by linarith)
        have hhiA : hi ≤ (A : ℝ) * X ^ c_exp := hhi_le.trans (mul_le_mul_of_nonneg_right hA_ge_lo (by positivity))
        have h1le : (1 : ℝ) ≤ (A : ℝ) * X ^ c_exp :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ A by omega)) (Real.one_le_rpow hX1 hc)
        push_cast
        rw [hsplit]
        calc (⌊hi⌋₊ : ℝ) + 1 ≤ (A : ℝ) * X ^ c_exp + (A : ℝ) * X ^ c_exp := by linarith
          _ = 2 * ((A : ℝ) * X ^ c_exp) := by ring
          _ ≤ X ^ ((1 : ℝ) / (M : ℝ)) * ((A : ℝ) * X ^ c_exp) := mul_le_mul_of_nonneg_right hgap (by positivity)
          _ = (A : ℝ) * (X ^ c_exp * X ^ ((1 : ℝ) / (M : ℝ))) := by ring
    · have hA_eq : A = 10 ^ k := min_eq_left (by omega)
      have hB_eq : B = 10 ^ k := by dsimp [B]; rw [hA_eq]; exact min_eq_left (le_max_left _ _)
      rw [hB_eq, hA_eq]
      have h1 : 1 ≤ X ^ (c_exp + (1 : ℝ) / (M : ℝ)) := Real.one_le_rpow hX1 (by positivity)
      calc X = X * 1 := (mul_one _).symm
        _ ≤ X * X ^ (c_exp + (1 : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmem : ∀ p ∈ primeIco z (10 ^ k), lo ≤ (p : ℝ) → (p : ℝ) ≤ hi → p ∈ primeIco A B := by
    intro p hp hlo_p hp_hi
    have hp' := Finset.mem_filter.mp hp
    have hico := Finset.mem_Ico.mp hp'.1
    have hp_ge_A : A ≤ p := le_trans (min_le_right _ _) (max_le hico.1 (Nat.ceil_le.mpr hlo_p))
    have hp_lt_fl : p < ⌊hi⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor hp_hi)
    have hp_lt_B : p < B := lt_min hico.2 (lt_of_lt_of_le hp_lt_fl (le_max_right _ _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge_A, hp_lt_B⟩, hp'.2⟩
  exact ⟨hA_ge_z, hA_le_B, hB_le_X, hB_le_ratio, hmem⟩

end BoundaryStripBrun

section InteriorBoxTypeII

/-- **Uncoupled Interior Box Lemma**:
Given `U_set, V_set` where every `u ∈ U_set` is `z`-rough (`z ≥ X^{1/20}`), `|α_u u| = 1`,
`∑_{u ∈ U_set} 1 / u ≤ 256`, every `v ∈ V_set` is either `1`, a prime `≥ z`, or a product of `2`
distinct primes `≥ z` (with `v < 10^k` and `∑_{v ∈ V_set} 1 / v ≤ 16`), and all `u ∈ U_set` lie in
Case A `[X^{0.36005}, X^{0.42495}]` or all lie in Case B `[X^{0.57505}, X^{0.63991}]`:
calling `typeII_uncoupled_siftSet_le` with `C_w = 1, C_mult = 500, C_UV = 4096` bounds the
off-diagonal sum! -/
lemma interior_box_mult_le_500 {k z L : ℕ} (hzL : z ≤ L)
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (V_set : Finset ℕ) (hV : ∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧
      (v = 1 ∨ v.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ v = p * q))
    (m : ℕ) (hm : m < 10 ^ k) :
    ∑ _v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |(1 : ℝ)| ≤ 500 := by
  simp only [abs_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  set F := V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v))
  by_cases hemp : F = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; norm_num
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hv₀' := Finset.mem_filter.mp hv₀
  have hv₀_prop := hV v₀ hv₀'.1
  have hm1 : 1 ≤ m := by
    have hmul : v₀ * (m / v₀) = m := Nat.mul_div_cancel' hv₀'.2.1
    have hpos : 1 ≤ v₀ * (m / v₀) := Nat.mul_pos hv₀_prop.1 (by omega)
    omega
  have hm_rough : isRough z m := by
    rw [← Nat.mul_div_cancel' hv₀'.2.1]
    exact isRough_mul hv₀_prop.2.1 (isRough_of_le hzL hv₀'.2.2.2)
  have hpf20 : m.primeFactors.card ≤ 20 := primeFactors_card_le_20 hm1 hm hz20 hm_rough
  set P := m.primeFactors
  have hsub : F ⊆ {1} ∪ P ∪ (P ×ˢ P).image (fun x => x.1 * x.2) := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hvdvd : v ∣ m := hv'.2.1
    rcases (hV v hv'.1).2.2 with rfl | hv_pr | ⟨p, q, hp, hq, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hv_pr, hvdvd, by omega⟩))
    · have hp_mem : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_right p q) hvdvd, by omega⟩
      have hq_mem : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_mul_left q p) hvdvd, by omega⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp_mem, hq_mem⟩, rfl⟩)
  have hcard : F.card ≤ 1 + P.card + P.card * P.card := by
    calc F.card ≤ ({1} ∪ P ∪ (P ×ˢ P).image (fun x => x.1 * x.2)).card := Finset.card_le_card hsub
      _ ≤ ({1} ∪ P).card + ((P ×ˢ P).image (fun x => x.1 * x.2)).card := Finset.card_union_le _ _
      _ ≤ (({1} : Finset ℕ).card + P.card) + (P ×ˢ P).card :=
            Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ = 1 + P.card + P.card * P.card := by simp [Finset.card_product]
  have h500 : F.card ≤ 500 := by
    have hsq : P.card * P.card ≤ 20 * 20 := Nat.mul_le_mul hpf20 hpf20
    omega
  exact_mod_cast h500

/-- Injectivity of multiplication on `P₁ ×ˢ P₂` for disjoint prime sets `P₁, P₂`. -/
lemma prime_prod_inj_2 {P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime) (hdisj : Disjoint P₁ P₂) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((P₁ ×ˢ P₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
  dsimp only at heq
  rcases Finset.mem_product.mp h₁ with ⟨hp₁, hq₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hp₂, hq₂⟩
  have hp1_pr := hP₁ p₁ hp₁; have hp2_pr := hP₁ p₂ hp₂; have hq2_pr := hP₂ q₂ hq₂
  have hdvd : p₁ ∣ p₂ * q₂ := ⟨q₁, heq.symm⟩
  rcases hp1_pr.dvd_mul.mp hdvd with h12 | h1q
  · have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp1_pr hp2_pr).mp h12
    subst hp_eq
    have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hp1_pr.pos heq
    subst hq_eq; rfl
  · have hpq : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp1_pr hq2_pr).mp h1q
    subst hpq; exact absurd hq₂ (Finset.disjoint_left.mp hdisj hp₁)

/-- Injectivity of multiplication on `(P₁ ×ˢ P₂) ×ˢ P₃` for pairwise disjoint prime sets. -/
lemma prime_prod_inj_3 {P₁ P₂ P₃ : Finset ℕ}
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime) (hP₃ : ∀ p ∈ P₃, p.Prime)
    (hd12 : Disjoint P₁ P₂) (hd13 : Disjoint P₁ P₃) (hd23 : Disjoint P₂ P₃) :
    Set.InjOn (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2)
      ((((P₁ ×ˢ P₂) ×ˢ P₃ : Finset ((ℕ × ℕ) × ℕ))) : Set ((ℕ × ℕ) × ℕ)) := by
  intro ⟨⟨a₁, b₁⟩, c₁⟩ h₁ ⟨⟨a₂, b₂⟩, c₂⟩ h₂ heq
  dsimp only at heq
  rcases Finset.mem_product.mp h₁ with ⟨hab₁, hc₁⟩
  rcases Finset.mem_product.mp hab₁ with ⟨ha₁, hb₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hab₂, hc₂⟩
  rcases Finset.mem_product.mp hab₂ with ⟨ha₂, hb₂⟩
  have ha1p := hP₁ a₁ ha₁; have ha2p := hP₁ a₂ ha₂
  have hb2p := hP₂ b₂ hb₂; have hc2p := hP₃ c₂ hc₂
  have hdvd : a₁ ∣ (a₂ * b₂) * c₂ := ⟨b₁ * c₁, by linarith [mul_assoc a₁ b₁ c₁]⟩
  have ha_eq : a₁ = a₂ := by
    rcases ha1p.dvd_mul.mp hdvd with hab | hc
    · rcases ha1p.dvd_mul.mp hab with ha | hb
      · exact (Nat.prime_dvd_prime_iff_eq ha1p ha2p).mp ha
      · exact absurd ((Nat.prime_dvd_prime_iff_eq ha1p hb2p).mp hb ▸ hb₂)
          (Finset.disjoint_left.mp hd12 ha₁)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq ha1p hc2p).mp hc ▸ hc₂)
        (Finset.disjoint_left.mp hd13 ha₁)
  subst ha_eq
  have hbc : b₁ * c₁ = b₂ * c₂ := Nat.eq_of_mul_eq_mul_left ha1p.pos (by linarith [mul_assoc a₁ b₁ c₁, mul_assoc a₁ b₂ c₂])
  have h2 := prime_prod_inj_2 hP₂ hP₃ hd23 (Finset.mem_product.mpr (⟨hb₁, hc₁⟩ : (b₁, c₁).1 ∈ P₂ ∧ (b₁, c₁).2 ∈ P₃))
    (Finset.mem_product.mpr (⟨hb₂, hc₂⟩ : (b₂, c₂).1 ∈ P₂ ∧ (b₂, c₂).2 ∈ P₃)) hbc
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl

/-- Injectivity of multiplication on `((P₁ ×ˢ P₂) ×ˢ P₃) ×ˢ P₄` for pairwise disjoint prime sets. -/
lemma prime_prod_inj_4 {P₁ P₂ P₃ P₄ : Finset ℕ}
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime) (hP₃ : ∀ p ∈ P₃, p.Prime) (hP₄ : ∀ p ∈ P₄, p.Prime)
    (hd12 : Disjoint P₁ P₂) (hd13 : Disjoint P₁ P₃) (hd14 : Disjoint P₁ P₄)
    (hd23 : Disjoint P₂ P₃) (hd24 : Disjoint P₂ P₄) (hd34 : Disjoint P₃ P₄) :
    Set.InjOn (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1 * x.1.1.2 * x.1.2 * x.2)
      (((((P₁ ×ˢ P₂) ×ˢ P₃) ×ˢ P₄ : Finset (((ℕ × ℕ) × ℕ) × ℕ))) : Set (((ℕ × ℕ) × ℕ) × ℕ)) := by
  intro ⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩ h₁ ⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩ h₂ heq
  dsimp only at heq
  rcases Finset.mem_product.mp h₁ with ⟨habc₁, hd₁⟩
  rcases Finset.mem_product.mp habc₁ with ⟨hab₁, hc₁⟩
  rcases Finset.mem_product.mp hab₁ with ⟨ha₁, hb₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨habc₂, hd₂⟩
  rcases Finset.mem_product.mp habc₂ with ⟨hab₂, hc₂⟩
  rcases Finset.mem_product.mp hab₂ with ⟨ha₂, hb₂⟩
  have ha1p := hP₁ a₁ ha₁; have ha2p := hP₁ a₂ ha₂
  have hb2p := hP₂ b₂ hb₂; have hc2p := hP₃ c₂ hc₂; have hd2p := hP₄ d₂ hd₂
  have hdvd : a₁ ∣ ((a₂ * b₂) * c₂) * d₂ := ⟨b₁ * c₁ * d₁, by linarith [mul_assoc a₁ b₁ c₁]⟩
  have ha_eq : a₁ = a₂ := by
    rcases ha1p.dvd_mul.mp hdvd with habc | hd
    · rcases ha1p.dvd_mul.mp habc with hab | hc
      · rcases ha1p.dvd_mul.mp hab with ha | hb
        · exact (Nat.prime_dvd_prime_iff_eq ha1p ha2p).mp ha
        · exact absurd ((Nat.prime_dvd_prime_iff_eq ha1p hb2p).mp hb ▸ hb₂)
            (Finset.disjoint_left.mp hd12 ha₁)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq ha1p hc2p).mp hc ▸ hc₂)
          (Finset.disjoint_left.mp hd13 ha₁)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq ha1p hd2p).mp hd ▸ hd₂)
        (Finset.disjoint_left.mp hd14 ha₁)
  subst ha_eq
  have hbcd : b₁ * c₁ * d₁ = b₂ * c₂ * d₂ :=
    Nat.eq_of_mul_eq_mul_left ha1p.pos (by linarith [mul_assoc a₁ b₁ c₁, mul_assoc a₁ b₂ c₂])
  have h3 := prime_prod_inj_3 hP₂ hP₃ hP₄ hd23 hd24 hd34
    (Finset.mem_product.mpr (⟨Finset.mem_product.mpr (⟨hb₁, hc₁⟩ : (b₁, c₁).1 ∈ P₂ ∧ (b₁, c₁).2 ∈ P₃), hd₁⟩ :
      ((b₁, c₁), d₁).1 ∈ P₂ ×ˢ P₃ ∧ ((b₁, c₁), d₁).2 ∈ P₄))
    (Finset.mem_product.mpr (⟨Finset.mem_product.mpr (⟨hb₂, hc₂⟩ : (b₂, c₂).1 ∈ P₂ ∧ (b₂, c₂).2 ∈ P₃), hd₂⟩ :
      ((b₂, c₂), d₂).1 ∈ P₂ ×ˢ P₃ ∧ ((b₂, c₂), d₂).2 ∈ P₄)) hbcd
  rcases Prod.mk.inj h3 with ⟨hbc_eq, rfl⟩
  rcases Prod.mk.inj hbc_eq with ⟨rfl, rfl⟩; rfl

/-- Distinct prime buckets (`j₁ ≠ j₂`) are disjoint. -/
lemma primeBucket_disjoint {X M j₁ j₂ : ℕ} (hX1 : 1 ≤ X) (hM : 1 ≤ M) (hne : j₁ ≠ j₂) :
    Disjoint (primeBucket X M j₁) (primeBucket X M j₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := mem_primeBucket.mp hp₁
  have h2 := mem_primeBucket.mp hp₂
  exact hne (bucketEdge_idx_unique hX1 hM ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩)

/-- **Pinned 1-Prime Strip Brun Corollary**:
Sum of `∑ m ∈ siftSet (10^k) p z, |w (p * m)|` over `p ∈ primeIco z (10^k)` with
`lo ≤ p ≤ hi` (`lo > 0`, `hi ≤ lo * X^c_exp`, `p ≤ D_max ≤ X^{6445/10000}`). -/
lemma strip_1prime_brun_le {a₀ k M D_max z : ℕ} {lo hi c_exp : ℝ}
    (hz2 : 2 ≤ z) (hzX : z ≤ 10 ^ k) (hlo_pos : 0 < lo) (hlo_hi : lo ≤ hi) (hc : 0 ≤ c_exp)
    (hD_max : (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hhi_le : hi ≤ lo * ((10 ^ k : ℕ) : ℝ) ^ c_exp)
    (hpin : ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (d_rest A B : ι → ℕ)
      (D_m z' : ℕ) (ce CRi CRm : ℝ), 0 ≤ ce → 0 ≤ CRi → 0 ≤ CRm →
      (D_m : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z' : ℝ) →
      (∀ x ∈ R, 1 ≤ d_rest x ∧ isRough z' (d_rest x) ∧ z' ≤ A x ∧ A x ≤ B x ∧ B x ≤ 10 ^ k ∧
        (B x : ℝ) ≤ (A x : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ce) →
      (∀ r : ℕ, ((R.filter (fun x => d_rest x = r)).card : ℝ) ≤ CRm) →
      (∑ x ∈ R, (1 : ℝ) / (d_rest x : ℝ)) ≤ CRi →
      ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_m),
        ∑ m ∈ siftSet (10 ^ k) (d_rest x * p) z', |decimalHarmanWeight a₀ k (d_rest x * p * m)| ≤
        2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (CRi * (6000 * ce + 6000 / (k : ℝ))) +
          40 * CRm * (9 : ℝ) ^ k / (k : ℝ) ^ 3) :
    ∑ p ∈ (primeIco z (10 ^ k)).filter (fun p => p ≤ D_max ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi),
      ∑ m ∈ siftSet (10 ^ k) p z, |decimalHarmanWeight a₀ k (p * m)| ≤
      2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        40 * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  have hnb := strip_nat_bounds_of_real hz2 hzX hlo_pos hlo_hi hc hgap hhi_le
  set A : ℕ := min (10 ^ k) (max z (Nat.ceil lo))
  set B : ℕ := min (10 ^ k) (max A (⌊hi⌋₊ + 1))
  have hsub : (primeIco z (10 ^ k)).filter (fun p => p ≤ D_max ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi) ⊆
      (primeIco A B).filter (fun p => p ≤ D_max) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hle, hlo_p, hp_hi⟩
    exact Finset.mem_filter.mpr ⟨hnb.2.2.2.2 p hp_ico hlo_p hp_hi, hle⟩
  have h1 : ∑ p ∈ (primeIco z (10 ^ k)).filter (fun p => p ≤ D_max ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi),
        ∑ m ∈ siftSet (10 ^ k) p z, |decimalHarmanWeight a₀ k (p * m)| ≤
      ∑ _x ∈ ({()} : Finset Unit), ∑ p ∈ (primeIco A B).filter (fun p => 1 * p ≤ D_max),
        ∑ m ∈ siftSet (10 ^ k) (1 * p) z, |decimalHarmanWeight a₀ k (1 * p * m)| := by
    simp only [Finset.sum_singleton, one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 := hpin ({()} : Finset Unit) (fun _ => 1) (fun _ => A) (fun _ => B) D_max z
    (c_exp + 1 / (M : ℝ)) 1 1 (by positivity) zero_le_one zero_le_one hD_max hz20
    (fun _ _ => ⟨le_refl 1, isRough_one z, hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.1⟩)
    (fun r => by
      have hle : (({()} : Finset Unit).filter (fun _ => 1 = r)).card ≤ ({()} : Finset Unit).card :=
        Finset.card_filter_le _ _
      exact_mod_cast hle)
    (by simp)
  exact h1.trans (h2.trans_eq (by ring))

/-- **Pinned 2-Prime Strip Brun Corollary**:
Sum over `q ∈ primeIco z (10^k)` and `p ∈ primeIco z (10^k)` with `q * p ≤ D_max ≤ X^{6445/10000}`
and `lo q ≤ p ≤ hi q` (`lo q > 0`, `hi q ≤ lo q * X^{c_exp}`)! Covers `p * q ≈ Z`, `p * q^2 ≈ Z`,
AND `r ≤ p' ≤ r * X^{c_exp}` in ONE unified lemma! -/
lemma strip_2prime_brun_le {a₀ k M D_max z : ℕ} {c_exp : ℝ} (lo hi : ℕ → ℝ)
    (hz2 : 2 ≤ z) (hzX : z ≤ 10 ^ k) (hc : 0 ≤ c_exp)
    (hD_max : (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hsum_inv : ∑ q ∈ primeIco z (10 ^ k), (1 : ℝ) / (q : ℝ) ≤ 4)
    (hlo_hi : ∀ q ∈ primeIco z (10 ^ k), 0 < lo q ∧ lo q ≤ hi q ∧
      hi q ≤ lo q * ((10 ^ k : ℕ) : ℝ) ^ c_exp)
    (hpin : ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (d_rest A B : ι → ℕ)
      (D_m z' : ℕ) (ce CRi CRm : ℝ), 0 ≤ ce → 0 ≤ CRi → 0 ≤ CRm →
      (D_m : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z' : ℝ) →
      (∀ x ∈ R, 1 ≤ d_rest x ∧ isRough z' (d_rest x) ∧ z' ≤ A x ∧ A x ≤ B x ∧ B x ≤ 10 ^ k ∧
        (B x : ℝ) ≤ (A x : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ce) →
      (∀ r : ℕ, ((R.filter (fun x => d_rest x = r)).card : ℝ) ≤ CRm) →
      (∑ x ∈ R, (1 : ℝ) / (d_rest x : ℝ)) ≤ CRi →
      ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_m),
        ∑ m ∈ siftSet (10 ^ k) (d_rest x * p) z', |decimalHarmanWeight a₀ k (d_rest x * p * m)| ≤
        2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (CRi * (6000 * ce + 6000 / (k : ℝ))) +
          40 * CRm * (9 : ℝ) ^ k / (k : ℝ) ^ 3) :
    ∑ q ∈ primeIco z (10 ^ k),
      ∑ p ∈ (primeIco z (10 ^ k)).filter (fun p => q * p ≤ D_max ∧ lo q ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi q),
        ∑ m ∈ siftSet (10 ^ k) (q * p) z, |decimalHarmanWeight a₀ k (q * p * m)| ≤
      8 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        40 * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  let A : ℕ → ℕ := fun q => min (10 ^ k) (max z (Nat.ceil (lo q)))
  let B : ℕ → ℕ := fun q => min (10 ^ k) (max (A q) (⌊hi q⌋₊ + 1))
  have h1 : ∑ q ∈ primeIco z (10 ^ k),
        ∑ p ∈ (primeIco z (10 ^ k)).filter (fun p => q * p ≤ D_max ∧ lo q ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi q),
          ∑ m ∈ siftSet (10 ^ k) (q * p) z, |decimalHarmanWeight a₀ k (q * p * m)| ≤
      ∑ q ∈ primeIco z (10 ^ k),
        ∑ p ∈ (primeIco (A q) (B q)).filter (fun p => q * p ≤ D_max),
          ∑ m ∈ siftSet (10 ^ k) (q * p) z, |decimalHarmanWeight a₀ k (q * p * m)| := by
    refine Finset.sum_le_sum fun q hq => ?_
    have ⟨hlo_p, hlo_h, hhi_l⟩ := hlo_hi q hq
    have hnb := strip_nat_bounds_of_real hz2 hzX hlo_p hlo_h hc hgap hhi_l
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hle, hlo_q, hp_hi⟩
    exact Finset.mem_filter.mpr ⟨hnb.2.2.2.2 p hp_ico hlo_q hp_hi, hle⟩
  have h2 := hpin (primeIco z (10 ^ k)) (fun q => q) A B D_max z (c_exp + 1 / (M : ℝ)) 4 1
    (by positivity) (by norm_num) zero_le_one hD_max hz20
    (fun q hq => by
      have hq' := Finset.mem_filter.mp hq
      have ⟨hlo_p, hlo_h, hhi_l⟩ := hlo_hi q hq
      have hnb := strip_nat_bounds_of_real hz2 hzX hlo_p hlo_h hc hgap hhi_l
      exact ⟨hq'.2.one_le, prime_isRough_of_ge hq'.2 (Finset.mem_Ico.mp hq'.1).1,
        hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.1⟩)
    (fun r => by
      have hsub : (primeIco z (10 ^ k)).filter (fun q => q = r) ⊆ {r} := fun q hq =>
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp))
    hsum_inv
  exact h1.trans (h2.trans_eq (by ring))

/-- **Pinned 3-Prime Strip Brun Corollary**:
Sum over `a, b ∈ primeIco z (10^k)` and `p ∈ primeIco z (10^k)` with `a * b * p ≤ D_max ≤ X^{6445/10000}`
and `lo (a, b) ≤ p ≤ hi (a, b)`. -/
lemma strip_3prime_brun_le {a₀ k M D_max z : ℕ} {c_exp : ℝ} (lo hi : ℕ × ℕ → ℝ)
    (hz2 : 2 ≤ z) (hzX : z ≤ 10 ^ k) (hc : 0 ≤ c_exp)
    (hD_max : (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hsum_inv : ∑ q ∈ primeIco z (10 ^ k), (1 : ℝ) / (q : ℝ) ≤ 4)
    (hlo_hi : ∀ x ∈ (primeIco z (10 ^ k)) ×ˢ (primeIco z (10 ^ k)),
      0 < lo x ∧ lo x ≤ hi x ∧ hi x ≤ lo x * ((10 ^ k : ℕ) : ℝ) ^ c_exp)
    (hpin : ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (d_rest A B : ι → ℕ)
      (D_m z' : ℕ) (ce CRi CRm : ℝ), 0 ≤ ce → 0 ≤ CRi → 0 ≤ CRm →
      (D_m : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z' : ℝ) →
      (∀ x ∈ R, 1 ≤ d_rest x ∧ isRough z' (d_rest x) ∧ z' ≤ A x ∧ A x ≤ B x ∧ B x ≤ 10 ^ k ∧
        (B x : ℝ) ≤ (A x : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ce) →
      (∀ r : ℕ, ((R.filter (fun x => d_rest x = r)).card : ℝ) ≤ CRm) →
      (∑ x ∈ R, (1 : ℝ) / (d_rest x : ℝ)) ≤ CRi →
      ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_m),
        ∑ m ∈ siftSet (10 ^ k) (d_rest x * p) z', |decimalHarmanWeight a₀ k (d_rest x * p * m)| ≤
        2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (CRi * (6000 * ce + 6000 / (k : ℝ))) +
          40 * CRm * (9 : ℝ) ^ k / (k : ℝ) ^ 3) :
    ∑ a ∈ primeIco z (10 ^ k), ∑ b ∈ primeIco z (10 ^ k),
      ∑ p ∈ (primeIco z (10 ^ k)).filter (fun p => a * b * p ≤ D_max ∧ lo (a, b) ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi (a, b)),
        ∑ m ∈ siftSet (10 ^ k) (a * b * p) z, |decimalHarmanWeight a₀ k (a * b * p * m)| ≤
      32 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        80 * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  set P := primeIco z (10 ^ k)
  let A : ℕ × ℕ → ℕ := fun x => min (10 ^ k) (max z (Nat.ceil (lo x)))
  let B : ℕ × ℕ → ℕ := fun x => min (10 ^ k) (max (A x) (⌊hi x⌋₊ + 1))
  have h1 : ∑ a ∈ P, ∑ b ∈ P,
        ∑ p ∈ P.filter (fun p => a * b * p ≤ D_max ∧ lo (a, b) ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi (a, b)),
          ∑ m ∈ siftSet (10 ^ k) (a * b * p) z, |decimalHarmanWeight a₀ k (a * b * p * m)| ≤
      ∑ x ∈ P ×ˢ P, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => (x.1 * x.2) * p ≤ D_max),
        ∑ m ∈ siftSet (10 ^ k) ((x.1 * x.2) * p) z, |decimalHarmanWeight a₀ k ((x.1 * x.2) * p * m)| := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    have ⟨hlo_p, hlo_h, hhi_l⟩ := hlo_hi (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
    have hnb := strip_nat_bounds_of_real hz2 hzX hlo_p hlo_h hc hgap hhi_l
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hle, hlo_q, hp_hi⟩
    exact Finset.mem_filter.mpr ⟨hnb.2.2.2.2 p hp_ico hlo_q hp_hi, hle⟩
  have hinv_P2 : ∑ x ∈ P ×ˢ P, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) ≤ 16 := by
    rw [Finset.sum_product]
    have hrew : ∑ a ∈ P, ∑ b ∈ P, (1 : ℝ) / ((a * b : ℕ) : ℝ) =
        (∑ a ∈ P, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ P, (1 : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [Nat.cast_mul]; ring
    rw [hrew]
    have hnn : 0 ≤ ∑ a ∈ P, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ a ∈ P, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ P, (1 : ℝ) / (b : ℝ))
        ≤ 4 * 4 := mul_le_mul hsum_inv hsum_inv hnn (by norm_num)
      _ = 16 := by norm_num
  have h2 := hpin (P ×ˢ P) (fun x => x.1 * x.2) A B D_max z (c_exp + 1 / (M : ℝ)) 16 2
    (by positivity) (by norm_num) (by norm_num) hD_max hz20
    (fun x hx => by
      rcases Finset.mem_product.mp hx with ⟨ha, hb⟩
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      have ⟨hlo_p, hlo_h, hhi_l⟩ := hlo_hi x hx
      have hnb := strip_nat_bounds_of_real hz2 hzX hlo_p hlo_h hc hgap hhi_l
      exact ⟨Nat.mul_pos ha'.2.one_le hb'.2.one_le,
        isRough_mul (prime_isRough_of_ge ha'.2 (Finset.mem_Ico.mp ha'.1).1)
          (prime_isRough_of_ge hb'.2 (Finset.mem_Ico.mp hb'.1).1),
        hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.1⟩)
    (fun r => by
      exact_mod_cast card_prime_pair_mul_eq_le_two (P ×ˢ P) r fun x hx =>
        ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2,
         (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2⟩)
    hinv_P2
  exact h1.trans (h2.trans_eq (by ring))

/-- **Pinned 4-Prime Strip Brun Corollary**:
Sum over `a, b, c ∈ primeIco z (10^k)` and `p ∈ primeIco z (10^k)` with `a * b * c * p ≤ D_max ≤ X^{6445/10000}`
and `lo ((a, b), c) ≤ p ≤ hi ((a, b), c)`. -/
lemma strip_4prime_brun_le {a₀ k M D_max z : ℕ} {c_exp : ℝ} (lo hi : (ℕ × ℕ) × ℕ → ℝ)
    (hz2 : 2 ≤ z) (hzX : z ≤ 10 ^ k) (hc : 0 ≤ c_exp)
    (hD_max : (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hsum_inv : ∑ q ∈ primeIco z (10 ^ k), (1 : ℝ) / (q : ℝ) ≤ 4)
    (hlo_hi : ∀ x ∈ ((primeIco z (10 ^ k)) ×ˢ (primeIco z (10 ^ k))) ×ˢ (primeIco z (10 ^ k)),
      0 < lo x ∧ lo x ≤ hi x ∧ hi x ≤ lo x * ((10 ^ k : ℕ) : ℝ) ^ c_exp)
    (hpin : ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (d_rest A B : ι → ℕ)
      (D_m z' : ℕ) (ce CRi CRm : ℝ), 0 ≤ ce → 0 ≤ CRi → 0 ≤ CRm →
      (D_m : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z' : ℝ) →
      (∀ x ∈ R, 1 ≤ d_rest x ∧ isRough z' (d_rest x) ∧ z' ≤ A x ∧ A x ≤ B x ∧ B x ≤ 10 ^ k ∧
        (B x : ℝ) ≤ (A x : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ce) →
      (∀ r : ℕ, ((R.filter (fun x => d_rest x = r)).card : ℝ) ≤ CRm) →
      (∑ x ∈ R, (1 : ℝ) / (d_rest x : ℝ)) ≤ CRi →
      ∑ x ∈ R, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => d_rest x * p ≤ D_m),
        ∑ m ∈ siftSet (10 ^ k) (d_rest x * p) z', |decimalHarmanWeight a₀ k (d_rest x * p * m)| ≤
        2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (CRi * (6000 * ce + 6000 / (k : ℝ))) +
          40 * CRm * (9 : ℝ) ^ k / (k : ℝ) ^ 3) :
    ∑ a ∈ primeIco z (10 ^ k), ∑ b ∈ primeIco z (10 ^ k), ∑ c ∈ primeIco z (10 ^ k),
      ∑ p ∈ (primeIco z (10 ^ k)).filter (fun p => a * b * c * p ≤ D_max ∧ lo ((a, b), c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi ((a, b), c)),
        ∑ m ∈ siftSet (10 ^ k) (a * b * c * p) z, |decimalHarmanWeight a₀ k (a * b * c * p * m)| ≤
      128 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        240 * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  set P := primeIco z (10 ^ k)
  let A : (ℕ × ℕ) × ℕ → ℕ := fun x => min (10 ^ k) (max z (Nat.ceil (lo x)))
  let B : (ℕ × ℕ) × ℕ → ℕ := fun x => min (10 ^ k) (max (A x) (⌊hi x⌋₊ + 1))
  have h1 : ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P,
        ∑ p ∈ P.filter (fun p => a * b * c * p ≤ D_max ∧ lo ((a, b), c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi ((a, b), c)),
          ∑ m ∈ siftSet (10 ^ k) (a * b * c * p) z, |decimalHarmanWeight a₀ k (a * b * c * p * m)| ≤
      ∑ x ∈ (P ×ˢ P) ×ˢ P, ∑ p ∈ (primeIco (A x) (B x)).filter (fun p => (x.1.1 * x.1.2 * x.2) * p ≤ D_max),
        ∑ m ∈ siftSet (10 ^ k) ((x.1.1 * x.1.2 * x.2) * p) z, |decimalHarmanWeight a₀ k ((x.1.1 * x.1.2 * x.2) * p * m)| := by
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc_m => ?_
    have ⟨hlo_p, hlo_h, hhi_l⟩ := hlo_hi ((a, b), c) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hc_m⟩)
    have hnb := strip_nat_bounds_of_real hz2 hzX hlo_p hlo_h hc hgap hhi_l
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hle, hlo_q, hp_hi⟩
    exact Finset.mem_filter.mpr ⟨hnb.2.2.2.2 p hp_ico hlo_q hp_hi, hle⟩
  have hinv_P3 : ∑ x ∈ (P ×ˢ P) ×ˢ P, (1 : ℝ) / ((x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) ≤ 64 := by
    rw [Finset.sum_product, Finset.sum_product]
    have hrew : ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, (1 : ℝ) / ((a * b * c : ℕ) : ℝ) =
        (∑ a ∈ P, (1 : ℝ) / (a : ℝ)) * ((∑ b ∈ P, (1 : ℝ) / (b : ℝ)) * (∑ c ∈ P, (1 : ℝ) / (c : ℝ))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
    rw [hrew]
    have hnn : 0 ≤ ∑ a ∈ P, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ a ∈ P, (1 : ℝ) / (a : ℝ)) * ((∑ b ∈ P, (1 : ℝ) / (b : ℝ)) * (∑ c ∈ P, (1 : ℝ) / (c : ℝ)))
        ≤ 4 * (4 * 4) := mul_le_mul hsum_inv (mul_le_mul hsum_inv hsum_inv hnn (by norm_num)) (by positivity) (by norm_num)
      _ = 64 := by norm_num
  have hmult6 : ∀ r : ℕ, ((((P ×ˢ P) ×ˢ P).filter (fun x => x.1.1 * x.1.2 * x.2 = r)).card : ℝ) ≤ 6 := by
    intro r
    set F := ((P ×ˢ P) ×ˢ P).filter (fun x => x.1.1 * x.1.2 * x.2 = r)
    by_cases hemp : F = ∅
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; norm_num
    obtain ⟨⟨⟨a₀, b₀⟩, c₀⟩, h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have h0' := Finset.mem_filter.mp h0
    rcases Finset.mem_product.mp h0'.1 with ⟨hab₀, hc₀⟩
    rcases Finset.mem_product.mp hab₀ with ⟨ha₀, hb₀⟩
    have ha0p := (Finset.mem_filter.mp ha₀).2; have hb0p := (Finset.mem_filter.mp hb₀).2
    have hc0p := (Finset.mem_filter.mp hc₀).2
    have hr_eq : a₀ * b₀ * c₀ = r := h0'.2
    have hsub_c : F.image (fun x : (ℕ × ℕ) × ℕ => x.2) ⊆ {a₀, b₀, c₀} := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨⟨a, b⟩, c'⟩, hxF, rfl⟩
      have hx' := Finset.mem_filter.mp hxF
      have hcp := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.1).2).2
      have hdvd : c' ∣ a₀ * b₀ * c₀ := ⟨a * b, by linarith [hx'.2, hr_eq, mul_comm (a * b) c']⟩
      rcases hcp.dvd_mul.mp hdvd with hab | hc_d
      · rcases hcp.dvd_mul.mp hab with ha_d | hb_d
        · rw [(Nat.prime_dvd_prime_iff_eq hcp ha0p).mp ha_d]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hcp hb0p).mp hb_d]; simp
      · rw [(Nat.prime_dvd_prime_iff_eq hcp hc0p).mp hc_d]; simp
    have hcard_c : (F.image (fun x : (ℕ × ℕ) × ℕ => x.2)).card ≤ 3 := by
      have h1 : ({a₀, b₀, c₀} : Finset ℕ).card ≤ 3 := by
        calc ({a₀, b₀, c₀} : Finset ℕ).card ≤ ({b₀, c₀} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({c₀} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      exact (Finset.card_le_card hsub_c).trans h1
    have hcard_fib : F.card = ∑ c ∈ F.image (fun x : (ℕ × ℕ) × ℕ => x.2), (F.filter (fun x => x.2 = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    have hnat : F.card ≤ 6 := by
      rw [hcard_fib]
      calc ∑ c ∈ F.image (fun x : (ℕ × ℕ) × ℕ => x.2), (F.filter (fun x => x.2 = c)).card
          ≤ ∑ _c ∈ F.image (fun x : (ℕ × ℕ) × ℕ => x.2), 2 := by
            refine Finset.sum_le_sum fun c hc => ?_
            rcases Finset.mem_image.mp hc with ⟨⟨⟨_, _⟩, c'⟩, hx₁, rfl⟩
            have hc'p := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).2).2
            set Fc := F.filter (fun x => x.2 = c')
            have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => x.1) (Fc : Set _) := by
              intro ⟨ab₁, d₁⟩ h₁ ⟨ab₂, d₂⟩ h₂ heq
              dsimp only at heq; subst heq
              have hd1 := (Finset.mem_filter.mp h₁).2; have hd2 := (Finset.mem_filter.mp h₂).2
              subst hd1; subst hd2; rfl
            rw [← Finset.card_image_of_injOn hinj]
            have hsub2 : Fc.image (fun x : (ℕ × ℕ) × ℕ => x.1) ⊆ (P ×ˢ P).filter (fun ab => ab.1 * ab.2 = r / c') := by
              intro ab hab
              rcases Finset.mem_image.mp hab with ⟨⟨ab', d'⟩, hmem, rfl⟩
              have hF' := (Finset.mem_filter.mp hmem).1
              have hd' : d' = c' := (Finset.mem_filter.mp hmem).2
              have hmul : ab'.1 * ab'.2 * c' = r := by rw [← hd']; exact (Finset.mem_filter.mp hF').2
              exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hF').1).1,
                by rw [← hmul, Nat.mul_div_cancel _ hc'p.pos]⟩
            exact (Finset.card_le_card hsub2).trans (card_prime_pair_mul_eq_le_two (P ×ˢ P) (r / c') fun y hy =>
              ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2,
               (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2⟩)
        _ = (F.image (fun x : (ℕ × ℕ) × ℕ => x.2)).card * 2 := by simp
        _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 hcard_c
        _ = 6 := by norm_num
    exact_mod_cast hnat
  have h2 := hpin ((P ×ˢ P) ×ˢ P) (fun x => x.1.1 * x.1.2 * x.2) A B D_max z (c_exp + 1 / (M : ℝ)) 64 6
    (by positivity) (by norm_num) (by norm_num) hD_max hz20
    (fun x hx => by
      rcases Finset.mem_product.mp hx with ⟨hab, hc_m⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb; have hc' := Finset.mem_filter.mp hc_m
      have ⟨hlo_p, hlo_h, hhi_l⟩ := hlo_hi x hx
      have hnb := strip_nat_bounds_of_real hz2 hzX hlo_p hlo_h hc hgap hhi_l
      exact ⟨Nat.mul_pos (Nat.mul_pos ha'.2.one_le hb'.2.one_le) hc'.2.one_le,
        isRough_mul (isRough_mul (prime_isRough_of_ge ha'.2 (Finset.mem_Ico.mp ha'.1).1)
          (prime_isRough_of_ge hb'.2 (Finset.mem_Ico.mp hb'.1).1))
          (prime_isRough_of_ge hc'.2 (Finset.mem_Ico.mp hc'.1).1),
        hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.1⟩)
    hmult6 hinv_P3
  exact h1.trans (h2.trans_eq (by ring))

/-- **Good Uncoupled 3-Bucket Type II Box Bound** (generalizes both `u = p * r, v = q` and `u = q * r, v = p`):
Given 3 pairwise disjoint prime sets `B₁, B₂, B₃ ⊆ primeIco z (10^k)` with `u = B₁ * B₂` in Case A or Case B
and `v = B₃`, bounds `|∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ n ∈ (siftSet (10^k) (a*b*c) L).erase 1, w(a*b*c*n)|`
using `typeII_uncoupled_siftSet_le` with `C_w = 1, C_mult = 500, C_UV = 4096`! -/
lemma good_box_2_1_typeII_le {a₀ k z L : ℕ} {ε' : ℝ}
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hzL : z ≤ L)
    (hsum_inv : ∑ p ∈ primeIco z (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (B₁ B₂ B₃ : Finset ℕ)
    (hB₁ : B₁ ⊆ primeIco z (10 ^ k)) (hB₂ : B₂ ⊆ primeIco z (10 ^ k)) (hB₃ : B₃ ⊆ primeIco z (10 ^ k))
    (hd12 : Disjoint B₁ B₂)
    (hU_case : (∀ a ∈ B₁, ∀ b ∈ B₂, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ a ∈ B₁, ∀ b ∈ B₂, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)))
    (htII : ∀ (z' L' : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z' : ℝ) → z' ≤ L' →
      ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z' u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z' v ∧ |β_v v| ≤ 1) →
      (∀ m : ℕ, m < 10 ^ k → ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L' (m / v)), |β_v v| ≤ 500) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L').erase 1,
          α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ))) :
    |∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ n ∈ (siftSet (10 ^ k) (a * b * c) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ)) := by
  set U_set := (B₁ ×ˢ B₂).image (fun x => x.1 * x.2)
  have hB1p : ∀ p ∈ B₁, p.Prime := fun p hp => (Finset.mem_filter.mp (hB₁ hp)).2
  have hB2p : ∀ p ∈ B₂, p.Prime := fun p hp => (Finset.mem_filter.mp (hB₂ hp)).2
  have hinj := prime_prod_inj_2 hB1p hB2p hd12
  have hrew : ∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ n ∈ (siftSet (10 ^ k) (a * b * c) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * n) =
      ∑ u ∈ U_set, ∑ v ∈ B₃, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        (1 : ℝ) * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
    simp_rw [one_mul]
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
  rw [hrew]
  have hinv_sub : ∀ B : Finset ℕ, B ⊆ primeIco z (10 ^ k) → ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 4 := fun B hB =>
    (Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => by positivity).trans hsum_inv
  have hU_inv : ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) ≤ 16 := by
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
    have heq : ∑ a ∈ B₁, ∑ b ∈ B₂, (1 : ℝ) / ((a * b : ℕ) : ℝ) =
        (∑ a ∈ B₁, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B₂, (1 : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [Nat.cast_mul]; ring
    rw [heq]
    have hnn2 : 0 ≤ ∑ b ∈ B₂, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ a ∈ B₁, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B₂, (1 : ℝ) / (b : ℝ))
        ≤ 4 * 4 := mul_le_mul (hinv_sub B₁ hB₁) (hinv_sub B₂ hB₂) hnn2 (by norm_num)
      _ = 16 := by norm_num
  have hV_inv : ∑ v ∈ B₃, (1 : ℝ) / (v : ℝ) ≤ 4 := hinv_sub B₃ hB₃
  refine htII z L U_set B₃ (fun _ => 1) (fun _ => 1) hz hzL ?_ ?_ ?_ ?_ ?_ (hV_inv.trans (by norm_num))
  · rcases hU_case with hA | hB
    · left; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
      exact hA a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
    · right; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
      exact hB a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
    have ha := Finset.mem_filter.mp (hB₁ (Finset.mem_product.mp hab).1)
    have hb := Finset.mem_filter.mp (hB₂ (Finset.mem_product.mp hab).2)
    exact ⟨Nat.mul_pos ha.2.one_le hb.2.one_le,
      isRough_mul (prime_isRough_of_ge ha.2 (Finset.mem_Ico.mp ha.1).1)
        (prime_isRough_of_ge hb.2 (Finset.mem_Ico.mp hb.1).1), by norm_num⟩
  · intro v hv; have hv' := Finset.mem_filter.mp (hB₃ hv)
    exact ⟨hv'.2.one_le, prime_isRough_of_ge hv'.2 (Finset.mem_Ico.mp hv'.1).1, by norm_num⟩
  · intro m hm
    exact interior_box_mult_le_500 hzL hz20 B₃ (fun v hv => by
      have hv' := Finset.mem_filter.mp (hB₃ hv)
      exact ⟨hv'.2.one_le, prime_isRough_of_ge hv'.2 (Finset.mem_Ico.mp hv'.1).1, Or.inr (Or.inl hv'.2)⟩) m hm
  · have hnnV : 0 ≤ ∑ v ∈ B₃, (1 : ℝ) / (v : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul hU_inv hV_inv hnnV (by norm_num)).trans (by norm_num)

/-- **Good Uncoupled 4-Bucket Type II Box Bound** (unified for ALL 3 partitions: 2+2, 3+1, and 4+0!). -/
lemma good_box_2_2_typeII_le {a₀ k z L : ℕ} {ε' : ℝ}
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hzL : z ≤ L)
    (hsum_inv : ∑ p ∈ primeIco z (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (B₁ B₂ B₃ B₄ : Finset ℕ)
    (hB₁ : B₁ ⊆ primeIco z (10 ^ k)) (hB₂ : B₂ ⊆ primeIco z (10 ^ k))
    (hB₃ : B₃ ⊆ primeIco z (10 ^ k)) (hB₄ : B₄ ⊆ primeIco z (10 ^ k))
    (hd12 : Disjoint B₁ B₂) (hd34 : Disjoint B₃ B₄)
    (hU_case : (∀ a ∈ B₁, ∀ b ∈ B₂, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ a ∈ B₁, ∀ b ∈ B₂, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)))
    (htII : ∀ (z' L' : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z' : ℝ) → z' ≤ L' →
      ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z' u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z' v ∧ |β_v v| ≤ 1) →
      (∀ m : ℕ, m < 10 ^ k → ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L' (m / v)), |β_v v| ≤ 500) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L').erase 1,
          α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ))) :
    |∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (a * b * c * d) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * d * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ)) := by
  set U_set := (B₁ ×ˢ B₂).image (fun x => x.1 * x.2)
  set V_set := (B₃ ×ˢ B₄).image (fun x => x.1 * x.2)
  have hinjU := prime_prod_inj_2 (fun p hp => (Finset.mem_filter.mp (hB₁ hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hB₂ hp)).2) hd12
  have hinjV := prime_prod_inj_2 (fun p hp => (Finset.mem_filter.mp (hB₃ hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hB₄ hp)).2) hd34
  have hrew : ∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (a * b * c * d) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * d * n) =
      ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        (1 : ℝ) * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
    simp_rw [one_mul]
    rw [Finset.sum_image (fun x hx y hy h => hinjU hx hy h), Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_image (fun x hx y hy h => hinjV hx hy h), Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have hmul : a * b * (c * d) = a * b * c * d := by ring
    rw [hmul]
  rw [hrew]
  have hinv_sub : ∀ B : Finset ℕ, B ⊆ primeIco z (10 ^ k) → ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 4 := fun B hB =>
    (Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => by positivity).trans hsum_inv
  have hpair_inv : ∀ (X₁ X₂ : Finset ℕ) (hX₁ : X₁ ⊆ primeIco z (10 ^ k)) (hX₂ : X₂ ⊆ primeIco z (10 ^ k))
      (hd : Disjoint X₁ X₂), ∑ u ∈ (X₁ ×ˢ X₂).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (u : ℝ) ≤ 16 := by
    intro X₁ X₂ hX₁ hX₂ hd
    have hinj := prime_prod_inj_2 (fun p hp => (Finset.mem_filter.mp (hX₁ hp)).2)
      (fun p hp => (Finset.mem_filter.mp (hX₂ hp)).2) hd
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
    have heq : ∑ a ∈ X₁, ∑ b ∈ X₂, (1 : ℝ) / ((a * b : ℕ) : ℝ) =
        (∑ a ∈ X₁, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ X₂, (1 : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [Nat.cast_mul]; ring
    rw [heq]
    have hnn2 : 0 ≤ ∑ b ∈ X₂, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul (hinv_sub X₁ hX₁) (hinv_sub X₂ hX₂) hnn2 (by norm_num)).trans (by norm_num)
  have hU_inv : ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) ≤ 16 := hpair_inv B₁ B₂ hB₁ hB₂ hd12
  have hV_inv : ∑ v ∈ V_set, (1 : ℝ) / (v : ℝ) ≤ 16 := hpair_inv B₃ B₄ hB₃ hB₄ hd34
  refine htII z L U_set V_set (fun _ => 1) (fun _ => 1) hz hzL ?_ ?_ ?_ ?_ ?_ (hV_inv.trans (by norm_num))
  · rcases hU_case with hA | hB
    · left; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
      exact hA a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
    · right; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
      exact hB a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
    have ha := Finset.mem_filter.mp (hB₁ (Finset.mem_product.mp hab).1)
    have hb := Finset.mem_filter.mp (hB₂ (Finset.mem_product.mp hab).2)
    exact ⟨Nat.mul_pos ha.2.one_le hb.2.one_le,
      isRough_mul (prime_isRough_of_ge ha.2 (Finset.mem_Ico.mp ha.1).1)
        (prime_isRough_of_ge hb.2 (Finset.mem_Ico.mp hb.1).1), by norm_num⟩
  · intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨c, d⟩, hcd, rfl⟩
    have hc := Finset.mem_filter.mp (hB₃ (Finset.mem_product.mp hcd).1)
    have hd := Finset.mem_filter.mp (hB₄ (Finset.mem_product.mp hcd).2)
    exact ⟨Nat.mul_pos hc.2.one_le hd.2.one_le,
      isRough_mul (prime_isRough_of_ge hc.2 (Finset.mem_Ico.mp hc.1).1)
        (prime_isRough_of_ge hd.2 (Finset.mem_Ico.mp hd.1).1), by norm_num⟩
  · intro m hm
    exact interior_box_mult_le_500 hzL hz20 V_set (fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨⟨c, d⟩, hcd, rfl⟩
      have hc := Finset.mem_filter.mp (hB₃ (Finset.mem_product.mp hcd).1)
      have hd := Finset.mem_filter.mp (hB₄ (Finset.mem_product.mp hcd).2)
      exact ⟨Nat.mul_pos hc.2.one_le hd.2.one_le,
        isRough_mul (prime_isRough_of_ge hc.2 (Finset.mem_Ico.mp hc.1).1)
          (prime_isRough_of_ge hd.2 (Finset.mem_Ico.mp hd.1).1),
        Or.inr (Or.inr ⟨c, d, hc.2, hd.2, rfl⟩)⟩) m hm
  · have hnnV : 0 ≤ ∑ v ∈ V_set, (1 : ℝ) / (v : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul hU_inv hV_inv hnnV (by norm_num)).trans (by norm_num)

lemma good_box_3_1_typeII_le {a₀ k z L : ℕ} {ε' : ℝ}
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hzL : z ≤ L)
    (hsum_inv : ∑ p ∈ primeIco z (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (B₁ B₂ B₃ B₄ : Finset ℕ)
    (hB₁ : B₁ ⊆ primeIco z (10 ^ k)) (hB₂ : B₂ ⊆ primeIco z (10 ^ k))
    (hB₃ : B₃ ⊆ primeIco z (10 ^ k)) (hB₄ : B₄ ⊆ primeIco z (10 ^ k))
    (hd12 : Disjoint B₁ B₂) (hd13 : Disjoint B₁ B₃) (hd23 : Disjoint B₂ B₃)
    (hU_case : (∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c ∈ B₃,
        ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b * c : ℕ) : ℝ) ∧
        ((a * b * c : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c ∈ B₃,
        ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b * c : ℕ) : ℝ) ∧
        ((a * b * c : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)))
    (htII : ∀ (z' L' : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z' : ℝ) → z' ≤ L' →
      ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z' u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z' v ∧ |β_v v| ≤ 1) →
      (∀ m : ℕ, m < 10 ^ k → ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L' (m / v)), |β_v v| ≤ 500) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L').erase 1,
          α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ))) :
    |∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (a * b * c * d) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * d * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ)) := by
  set U_set := ((B₁ ×ˢ B₂) ×ˢ B₃).image (fun x => x.1.1 * x.1.2 * x.2)
  have hinjU := prime_prod_inj_3 (fun p hp => (Finset.mem_filter.mp (hB₁ hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hB₂ hp)).2) (fun p hp => (Finset.mem_filter.mp (hB₃ hp)).2) hd12 hd13 hd23
  have hrew : ∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (a * b * c * d) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * d * n) =
      ∑ u ∈ U_set, ∑ v ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        (1 : ℝ) * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
    simp_rw [one_mul]
    rw [Finset.sum_image (fun x hx y hy h => hinjU hx hy h), Finset.sum_product, Finset.sum_product]
  rw [hrew]
  have hinv_sub : ∀ B : Finset ℕ, B ⊆ primeIco z (10 ^ k) → ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 4 := fun B hB =>
    (Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => by positivity).trans hsum_inv
  have hU_inv : ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) ≤ 64 := by
    rw [Finset.sum_image (fun x hx y hy h => hinjU hx hy h), Finset.sum_product, Finset.sum_product]
    have heq : ∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, (1 : ℝ) / ((a * b * c : ℕ) : ℝ) =
        (∑ a ∈ B₁, (1 : ℝ) / (a : ℝ)) * ((∑ b ∈ B₂, (1 : ℝ) / (b : ℝ)) * (∑ c ∈ B₃, (1 : ℝ) / (c : ℝ))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
    rw [heq]
    have hnn2 : 0 ≤ ∑ b ∈ B₂, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hnn3 : 0 ≤ ∑ c ∈ B₃, (1 : ℝ) / (c : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul (hinv_sub B₁ hB₁) (mul_le_mul (hinv_sub B₂ hB₂) (hinv_sub B₃ hB₃) hnn3 (by norm_num))
      (by positivity) (by norm_num)).trans (by norm_num)
  have hV_inv : ∑ v ∈ B₄, (1 : ℝ) / (v : ℝ) ≤ 4 := hinv_sub B₄ hB₄
  refine htII z L U_set B₄ (fun _ => 1) (fun _ => 1) hz hzL ?_ ?_ ?_ ?_ ?_ (hV_inv.trans (by norm_num))
  · rcases hU_case with hA | hB
    · left; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
      rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
      exact hA a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2 c hc
    · right; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
      rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
      exact hB a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2 c hc
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
    rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
    have ha := Finset.mem_filter.mp (hB₁ (Finset.mem_product.mp hab).1)
    have hb := Finset.mem_filter.mp (hB₂ (Finset.mem_product.mp hab).2)
    have hc' := Finset.mem_filter.mp (hB₃ hc)
    exact ⟨Nat.mul_pos (Nat.mul_pos ha.2.one_le hb.2.one_le) hc'.2.one_le,
      isRough_mul (isRough_mul (prime_isRough_of_ge ha.2 (Finset.mem_Ico.mp ha.1).1)
        (prime_isRough_of_ge hb.2 (Finset.mem_Ico.mp hb.1).1))
        (prime_isRough_of_ge hc'.2 (Finset.mem_Ico.mp hc'.1).1), by norm_num⟩
  · intro v hv; have hv' := Finset.mem_filter.mp (hB₄ hv)
    exact ⟨hv'.2.one_le, prime_isRough_of_ge hv'.2 (Finset.mem_Ico.mp hv'.1).1, by norm_num⟩
  · intro m hm
    exact interior_box_mult_le_500 hzL hz20 B₄ (fun v hv => by
      have hv' := Finset.mem_filter.mp (hB₄ hv)
      exact ⟨hv'.2.one_le, prime_isRough_of_ge hv'.2 (Finset.mem_Ico.mp hv'.1).1, Or.inr (Or.inl hv'.2)⟩) m hm
  · have hnnV : 0 ≤ ∑ v ∈ B₄, (1 : ℝ) / (v : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul hU_inv hV_inv hnnV (by norm_num)).trans (by norm_num)

lemma good_box_4_0_typeII_le {a₀ k z L : ℕ} {ε' : ℝ}
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hzL : z ≤ L)
    (hsum_inv : ∑ p ∈ primeIco z (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (B₁ B₂ B₃ B₄ : Finset ℕ)
    (hB₁ : B₁ ⊆ primeIco z (10 ^ k)) (hB₂ : B₂ ⊆ primeIco z (10 ^ k))
    (hB₃ : B₃ ⊆ primeIco z (10 ^ k)) (hB₄ : B₄ ⊆ primeIco z (10 ^ k))
    (hd12 : Disjoint B₁ B₂) (hd13 : Disjoint B₁ B₃) (hd14 : Disjoint B₁ B₄)
    (hd23 : Disjoint B₂ B₃) (hd24 : Disjoint B₂ B₄) (hd34 : Disjoint B₃ B₄)
    (hU_case : (∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c ∈ B₃, ∀ d ∈ B₄,
        ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b * c * d : ℕ) : ℝ) ∧
        ((a * b * c * d : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c ∈ B₃, ∀ d ∈ B₄,
        ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b * c * d : ℕ) : ℝ) ∧
        ((a * b * c * d : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)))
    (htII : ∀ (z' L' : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z' : ℝ) → z' ≤ L' →
      ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z' u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z' v ∧ |β_v v| ≤ 1) →
      (∀ m : ℕ, m < 10 ^ k → ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L' (m / v)), |β_v v| ≤ 500) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L').erase 1,
          α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ))) :
    |∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (a * b * c * d) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * d * n)| ≤ ε' * ((9 : ℝ) ^ k / (k : ℝ)) := by
  set U_set := (((B₁ ×ˢ B₂) ×ˢ B₃) ×ˢ B₄).image (fun x => x.1.1.1 * x.1.1.2 * x.1.2 * x.2)
  have hinjU := prime_prod_inj_4 (fun p hp => (Finset.mem_filter.mp (hB₁ hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hB₂ hp)).2) (fun p hp => (Finset.mem_filter.mp (hB₃ hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hB₄ hp)).2) hd12 hd13 hd14 hd23 hd24 hd34
  have hrew : ∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, ∑ n ∈ (siftSet (10 ^ k) (a * b * c * d) L).erase 1,
        decimalHarmanWeight a₀ k (a * b * c * d * n) =
      ∑ u ∈ U_set, ∑ v ∈ ({1} : Finset ℕ), ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        (1 : ℝ) * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
    simp_rw [Finset.sum_singleton, mul_one, one_mul]
    rw [Finset.sum_image (fun x hx y hy h => hinjU hx hy h), Finset.sum_product, Finset.sum_product, Finset.sum_product]
  rw [hrew]
  have hinv_sub : ∀ B : Finset ℕ, B ⊆ primeIco z (10 ^ k) → ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 4 := fun B hB =>
    (Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => by positivity).trans hsum_inv
  have hU_inv : ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) ≤ 256 := by
    rw [Finset.sum_image (fun x hx y hy h => hinjU hx hy h), Finset.sum_product, Finset.sum_product, Finset.sum_product]
    have heq : ∑ a ∈ B₁, ∑ b ∈ B₂, ∑ c ∈ B₃, ∑ d ∈ B₄, (1 : ℝ) / ((a * b * c * d : ℕ) : ℝ) =
        (∑ a ∈ B₁, (1 : ℝ) / (a : ℝ)) * ((∑ b ∈ B₂, (1 : ℝ) / (b : ℝ)) *
          ((∑ c ∈ B₃, (1 : ℝ) / (c : ℝ)) * (∑ d ∈ B₄, (1 : ℝ) / (d : ℝ)))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
    rw [heq]
    have hnn3 : 0 ≤ ∑ c ∈ B₃, (1 : ℝ) / (c : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hnn4 : 0 ≤ ∑ d ∈ B₄, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul (hinv_sub B₁ hB₁)
      (mul_le_mul (hinv_sub B₂ hB₂) (mul_le_mul (hinv_sub B₃ hB₃) (hinv_sub B₄ hB₄) hnn4 (by norm_num))
        (by positivity) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)
  refine htII z L U_set {1} (fun _ => 1) (fun _ => 1) hz hzL ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rcases hU_case with hA | hB
    · left; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, habcd, rfl⟩
      rcases Finset.mem_product.mp habcd with ⟨habc, hd⟩
      rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
      exact hA a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2 c hc d hd
    · right; intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, habcd, rfl⟩
      rcases Finset.mem_product.mp habcd with ⟨habc, hd⟩
      rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
      exact hB a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2 c hc d hd
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, habcd, rfl⟩
    rcases Finset.mem_product.mp habcd with ⟨habc, hd⟩
    rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
    have ha := Finset.mem_filter.mp (hB₁ (Finset.mem_product.mp hab).1)
    have hb := Finset.mem_filter.mp (hB₂ (Finset.mem_product.mp hab).2)
    have hc' := Finset.mem_filter.mp (hB₃ hc)
    have hd' := Finset.mem_filter.mp (hB₄ hd)
    exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.2.one_le hb.2.one_le) hc'.2.one_le) hd'.2.one_le,
      isRough_mul (isRough_mul (isRough_mul (prime_isRough_of_ge ha.2 (Finset.mem_Ico.mp ha.1).1)
        (prime_isRough_of_ge hb.2 (Finset.mem_Ico.mp hb.1).1))
        (prime_isRough_of_ge hc'.2 (Finset.mem_Ico.mp hc'.1).1))
        (prime_isRough_of_ge hd'.2 (Finset.mem_Ico.mp hd'.1).1), by norm_num⟩
  · intro v hv; rw [Finset.mem_singleton.mp hv]; exact ⟨le_refl 1, isRough_one z, by norm_num⟩
  · intro m hm
    exact interior_box_mult_le_500 hzL hz20 {1} (fun v hv => by
      rw [Finset.mem_singleton.mp hv]; exact ⟨le_refl 1, isRough_one z, Or.inl rfl⟩) m hm
  · simp only [Finset.sum_singleton, Nat.cast_one, div_one, mul_one]; exact hU_inv.trans (by norm_num)

end InteriorBoxTypeII

end Maynard2019PrimesMissingDecimalDigit
