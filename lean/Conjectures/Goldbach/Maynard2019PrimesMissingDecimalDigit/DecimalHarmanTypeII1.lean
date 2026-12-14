import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanBridgeCore

/-!
# Harman Type II Bounds (Part 1: Shared Diagonal/Strip Machinery & Terms 1–3)

Proves:
1. Shared bucket-diagonal Brun bound (`prime_pair_same_bucket_brun_le`) and boundary-strip Brun
   bounds (`prime_strip_1_brun_le`, `prime_strip_2_brun_le`, `prime_strip_3_brun_le`,
   `prime_strip_4_brun_le`), which close all diagonal and boundary-straddling boxes across Terms 1–7.
2. `eventually_harmanTypeII_term1_le` (Term 1: `p ∈ [z₂, z₃)`).
3. `eventually_harmanTypeII_pair_le` (Terms 2 & 3: `pairSet` with `inTypeII (p * q)`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset Filter

section SharedTypeIIHelpers

/-- Prime bucket `primeIco (bucketEdge X M j) (bucketEdge X M (j + 1))`. -/
noncomputable def primeBucket (X M j : ℕ) : Finset ℕ :=
  primeIco (bucketEdge X M j) (bucketEdge X M (j + 1))

lemma mem_primeBucket {X M j p : ℕ} :
    p ∈ primeBucket X M j ↔ bucketEdge X M j ≤ p ∧ p < bucketEdge X M (j + 1) ∧ p.Prime := by
  simp only [primeBucket, primeIco, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Pointwise geometric bracket for any `p ∈ primeBucket (10^k) M j` with `bucketEdge (10^k) M j ≥ X^{1/2500}`. -/
lemma primeBucket_bounds {k M j p : ℕ} (hM : 1 ≤ M)
    (hA : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hp : p ∈ primeBucket (10 ^ k) M j) :
    (bucketEdge (10 ^ k) M j : ℝ) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (bucketEdge (10 ^ k) M (j + 1) : ℝ) ∧
    (bucketEdge (10 ^ k) M (j + 1) : ℝ) ≤ (p : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)) ∧
    (p : ℝ) ≤ (bucketEdge (10 ^ k) M j : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)) := by
  rcases mem_primeBucket.mp hp with ⟨hlo, hhi, _⟩
  have hloR : (bucketEdge (10 ^ k) M j : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo
  have hhiR : (p : ℝ) ≤ (bucketEdge (10 ^ k) M (j + 1) : ℝ) := by exact_mod_cast hhi.le
  have hrat := bucketEdge_succ_le_rpow hM hA hgap
  refine ⟨hloR, hhiR, hrat.trans (mul_le_mul_of_nonneg_right hloR (by positivity)), hhiR.trans hrat⟩

/-- Prime reciprocal sum on a single bucket `primeBucket (10^k) M j` when `bucketEdge (10^k) M j ≥ X^{1/2500}`. -/
lemma sum_inv_primeBucket_le {k M j : ℕ} (hM : 1 ≤ M) (hj : j < M)
    (hA : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hpi_gen : ∀ (A B : ℕ) (c : ℝ), 0 ≤ c → ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (A : ℝ) →
      A ≤ B → B ≤ 10 ^ k → (B : ℝ) ≤ (A : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ c →
      ∑ p ∈ primeIco A B, (1 : ℝ) / (p : ℝ) ≤ 6000 * c + 6000 / (k : ℝ)) :
    ∑ p ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (p : ℝ) ≤ 12000 / (M : ℝ) + 6000 / (k : ℝ) := by
  have hX1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hAB : bucketEdge (10 ^ k) M j ≤ bucketEdge (10 ^ k) M (j + 1) :=
    bucketEdge_mono hX1 hM (Nat.le_succ j)
  have hBX : bucketEdge (10 ^ k) M (j + 1) ≤ 10 ^ k := by
    conv_rhs => rw [← bucketEdge_self (X := 10 ^ k) hM]
    exact bucketEdge_mono hX1 hM (by omega)
  have hrat := bucketEdge_succ_le_rpow hM hA hgap
  have h1 := hpi_gen (bucketEdge (10 ^ k) M j) (bucketEdge (10 ^ k) M (j + 1)) ((2 : ℝ) / (M : ℝ))
    (by positivity) hA hAB hBX hrat
  refine h1.trans_eq ?_
  ring

/-- For a `z`-rough integer `n < 10^k` with `z ≥ (10^k)^(1/20)`, the number of prime divisors of `n`
is at most `20`. -/
lemma card_prime_divisors_le_20 {k z n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ)) (hr : isRough z n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : S.card ≤ 20 := by
  have hsub : S ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2, by omega⟩
  exact (Finset.card_le_card hsub).trans (primeFactors_card_le_20 hn1 hn_lt hz hr)

/-- Multiplicity of ordered pairs of primes `(p, q)` with `p * q = d` is at most `2`. -/
lemma card_prime_pair_mul_eq_le_two (S : Finset (ℕ × ℕ)) (d : ℕ)
    (hS : ∀ x ∈ S, x.1.Prime ∧ x.2.Prime) :
    (S.filter (fun x => x.1 * x.2 = d)).card ≤ 2 := by
  by_cases hemp : (S.filter (fun x => x.1 * x.2 = d)) = ∅
  · rw [hemp, Finset.card_empty]; omega
  obtain ⟨⟨p₀, q₀⟩, h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have h0' := Finset.mem_filter.mp h0
  have hp₀ : p₀.Prime := (hS (p₀, q₀) h0'.1).1
  have hq₀ : q₀.Prime := (hS (p₀, q₀) h0'.1).2
  have hd_eq : p₀ * q₀ = d := h0'.2
  have hsub : S.filter (fun x => x.1 * x.2 = d) ⊆ {(p₀, q₀), (q₀, p₀)} := by
    intro ⟨p, q⟩ hx
    have hx' := Finset.mem_filter.mp hx
    have hp : p.Prime := (hS (p, q) hx'.1).1
    have hq : q.Prime := (hS (p, q) hx'.1).2
    have hmul : p * q = p₀ * q₀ := hx'.2.trans hd_eq.symm
    have hdvd : p ∣ p₀ * q₀ := ⟨q, hmul.symm⟩
    rcases hp.dvd_mul.mp hdvd with hpp₀ | hpq₀
    · have h1 : p = p₀ := (Nat.prime_dvd_prime_iff_eq hp hp₀).mp hpp₀
      subst h1
      have h2 : q = q₀ := Nat.eq_of_mul_eq_mul_left hp.pos hmul
      subst h2
      simp
    · have h1 : p = q₀ := (Nat.prime_dvd_prime_iff_eq hp hq₀).mp hpq₀
      subst h1
      have h2 : q = p₀ := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      subst h2
      simp
  exact (Finset.card_le_card hsub).trans (by
    exact (Finset.card_insert_le _ _).trans (by simp))

/-- **Same-Bucket Pair Diagonal Brun Bound**:
Sum of `∑ m ∈ siftSet (10^k) (x * y) z, |decimalHarmanWeight a₀ k (x * y * m)|` over ALL buckets
`j < M` with `L_j ≥ z` and ALL prime pairs `(x, y) ∈ primeBucket (10^k) M j × primeBucket (10^k) M j`
satisfying `x * y ≤ D_max ≤ (10^k)^(6445/10000)` is `O(1 / M + 1 / k) * (9^k / k)`! -/
theorem prime_pair_same_bucket_brun_le {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ (M : ℕ), 1 ≤ M →
      ∃ K_M : ℕ, K₀ ≤ K_M ∧ ∀ k : ℕ, K_M ≤ k →
        ∀ (D_max z : ℕ),
          (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
          ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
          ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j),
            ∑ x ∈ primeBucket (10 ^ k) M j, ∑ y ∈ primeBucket (10 ^ k) M j,
              (if x * y ≤ D_max then
                ∑ m ∈ siftSet (10 ^ k) (x * y) z, |decimalHarmanWeight a₀ k (x * y * m)| else 0) ≤
            (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) *
              ((9 : ℝ) ^ k / (k : ℝ)) := by
  obtain ⟨K_br, hK_br500, hK_br⟩ := diag_indexed_brun_le ha₀
  obtain ⟨K_pi, hK_pi500, hK_pi⟩ := eventually_primeIco_inv_bounds
  refine ⟨max K_br K_pi, le_trans hK_br500 (le_max_left _ _), fun M hM => ?_⟩
  obtain ⟨K_gap, hK_gap⟩ := eventually_poly_le_pow10_rpow (2 : ℝ) 0 (show (0 : ℝ) < 1 / (M : ℝ) by positivity)
  refine ⟨max (max K_br K_pi) K_gap, le_max_left _ _, fun k hk D_max z hD_max hz => ?_⟩
  have hk_br : K_br ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_gap : K_gap ≤ k := le_trans (le_max_right _ _) hk
  have hk500 : 500000 ≤ k := le_trans hK_br500 hk_br
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) := by
    have h := hK_gap k hk_gap; rwa [pow_zero, mul_one] at h
  have hpi_gen := (hK_pi k hk_pi).1
  set J_set := (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j)
  set I_triples : Finset (ℕ × ℕ × ℕ) :=
    ((J_set.sigma (fun j => (primeBucket (10 ^ k) M j) ×ˢ (primeBucket (10 ^ k) M j))).image
      (fun t => (t.1, t.2.1, t.2.2))).filter (fun t => t.2.1 * t.2.2 ≤ D_max)
  have hrew : ∑ j ∈ J_set, ∑ x ∈ primeBucket (10 ^ k) M j, ∑ y ∈ primeBucket (10 ^ k) M j,
        (if x * y ≤ D_max then
          ∑ m ∈ siftSet (10 ^ k) (x * y) z, |decimalHarmanWeight a₀ k (x * y * m)| else 0) =
      ∑ t ∈ I_triples, (1 : ℝ) * ∑ m ∈ siftSet (10 ^ k) (t.2.1 * t.2.2) z,
        |decimalHarmanWeight a₀ k (t.2.1 * t.2.2 * m)| := by
    simp_rw [one_mul]
    symm
    dsimp only [I_triples]
    rw [Finset.sum_filter]
    rw [Finset.sum_image (fun a _ b _ h => by
      rcases a with ⟨j₁, x₁, y₁⟩; rcases b with ⟨j₂, x₂, y₂⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product]
  rw [hrew]
  have hI_prop : ∀ t ∈ I_triples, (0 : ℝ) ≤ 1 ∧ 1 ≤ t.2.1 * t.2.2 ∧ t.2.1 * t.2.2 ≤ D_max ∧
      isRough z (t.2.1 * t.2.2) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨him, hle⟩
    rcases Finset.mem_image.mp him with ⟨⟨j, x, y⟩, hsig, rfl⟩
    rcases Finset.mem_sigma.mp hsig with ⟨hj, hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hjz : z ≤ bucketEdge (10 ^ k) M j := (Finset.mem_filter.mp hj).2
    have hx' := mem_primeBucket.mp hx
    have hy' := mem_primeBucket.mp hy
    refine ⟨zero_le_one, Nat.mul_pos hx'.2.2.one_le hy'.2.2.one_le, hle,
      isRough_mul (prime_isRough_of_ge hx'.2.2 (hjz.trans hx'.1))
        (prime_isRough_of_ge hy'.2.2 (hjz.trans hy'.1))⟩
  have hfib : ∀ d ∈ Finset.Icc 1 D_max,
      ∑ _t ∈ I_triples.filter (fun t => t.2.1 * t.2.2 = d), (1 : ℝ) ≤ 2 := by
    intro d _
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hX1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    set F := I_triples.filter (fun t => t.2.1 * t.2.2 = d)
    have hinj_proj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2)) (F : Set (ℕ × ℕ × ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1 with ⟨him₁, _⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1 with ⟨him₂, _⟩
      rcases Finset.mem_image.mp him₁ with ⟨⟨j₁, x₁, y₁⟩, hsig₁, rfl⟩
      rcases Finset.mem_image.mp him₂ with ⟨⟨j₂, x₂, y₂⟩, hsig₂, rfl⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hx₁ := mem_primeBucket.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hsig₁).2).1
      have hx₂ := mem_primeBucket.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hsig₂).2).1
      have hj_eq : j₁ = j₂ := bucketEdge_idx_unique hX1 hM ⟨hx₁.1, hx₁.2.1⟩ ⟨hx₂.1, hx₂.2.1⟩
      rw [hj_eq]
    have hcard_eq : F.card = (F.image (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2))).card :=
      (Finset.card_image_of_injOn hinj_proj).symm
    have hcard_le : (F.image (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2))).card ≤ 2 := by
      have hsub : F.image (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2)) ⊆
          (F.image (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2))).filter (fun p => p.1 * p.2 = d) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨t, htF, rfl⟩
        exact Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp htF).2⟩
      refine (Finset.card_le_card hsub).trans (card_prime_pair_mul_eq_le_two _ d ?_)
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, htF, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp htF).1).1 with ⟨⟨j, x, y⟩, hsig, rfl⟩
      rcases Finset.mem_product.mp (Finset.mem_sigma.mp hsig).2 with ⟨hx, hy⟩
      exact ⟨(mem_primeBucket.mp hx).2.2, (mem_primeBucket.mp hy).2.2⟩
    exact_mod_cast (hcard_eq.trans_le hcard_le)
  have hinv_le : ∑ t ∈ I_triples, (1 : ℝ) / ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤
      (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by
    have hsub_sum : ∑ t ∈ I_triples, (1 : ℝ) / ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤
        ∑ j ∈ J_set, (∑ x ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (x : ℝ)) ^ 2 := by
      have h1 : ∑ t ∈ I_triples, (1 : ℝ) / ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤
          ∑ j ∈ J_set, ∑ x ∈ primeBucket (10 ^ k) M j, ∑ y ∈ primeBucket (10 ^ k) M j,
            (1 : ℝ) / ((x * y : ℕ) : ℝ) := by
        rw [Finset.sum_filter]
        rw [Finset.sum_image (fun a _ b _ h => by
          rcases a with ⟨j₁, x₁, y₁⟩; rcases b with ⟨j₂, x₂, y₂⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact le_rfl
        · positivity
      refine h1.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Nat.cast_mul]; ring
    refine hsub_sum.trans ?_
    calc ∑ j ∈ J_set, (∑ x ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (x : ℝ)) ^ 2
        ≤ ∑ _j ∈ J_set, (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_filter.mp hj
          have hA : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ) :=
            hz.trans (by exact_mod_cast hj'.2)
          have hbd := sum_inv_primeBucket_le hM (Finset.mem_range.mp hj'.1) hA hgap hpi_gen
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hbd 2
      _ = (J_set.card : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by
          have hcard : J_set.card ≤ M := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hbr := hK_br k hk_br I_triples (fun t => t.2.1 * t.2.2) (fun _ => 1) D_max z 2
    ((M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2) (by norm_num) hD_max hz hI_prop hfib hinv_le
  refine hbr.trans ?_
  have hsq_le : (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 ≤
      2 * (12000 / (M : ℝ)) ^ 2 + 2 * (6000 / (k : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (12000 / (M : ℝ) - 6000 / (k : ℝ)) ^ 2 := sq_nonneg _
    linarith
  have hM_mul : (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 ≤
      (2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2 := by
    calc (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2
        ≤ (M : ℝ) * (2 * (12000 / (M : ℝ)) ^ 2 + 2 * (6000 / (k : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le hMpos.le
      _ = (2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2 := by
          field_simp [hMpos.ne', hkpos.ne']
  have hterm1 : 2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) *
        ((M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2) ≤
      (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have hcoeff : 2 * (10 : ℝ) ^ 9 * ((2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2) ≤
        4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 := by
      have h1 : 2 * (10 : ℝ) ^ 9 * ((2 * 12000 ^ 2) / (M : ℝ)) ≤ 4 * (10 : ℝ) ^ 18 / (M : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hMpos.le
      have h2 : 2 * (10 : ℝ) ^ 9 * ((2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2) ≤
          4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 := by
        rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnum : 2 * (10 : ℝ) ^ 9 * (2 * 6000 ^ 2) ≤ 4 * (10 : ℝ) ^ 18 := by norm_num
        have hmul := mul_le_mul_of_nonneg_right hnum hMpos.le
        linarith
      linarith
    calc 2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * ((M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2)
        ≤ 2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) *
            ((2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hM_mul (by positivity)
      _ = (2 * (10 : ℝ) ^ 9 * ((2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2)) *
            ((9 : ℝ) ^ k / (k : ℝ)) := by ring
      _ ≤ (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2) *
            ((9 : ℝ) ^ k / (k : ℝ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hterm2 : 2 * (2 : ℝ) * (9 : ℝ) ^ k / (k : ℝ) ^ 3 = (4 / (k : ℝ) ^ 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
  linarith

end SharedTypeIIHelpers

section Term1AndPairTerms

/-- **Harman Type II — Term 1**:
For any `ε > 0`, eventually `|∑ p ∈ primeIco C.z₂ C.z₃, siftSum (decimalHarmanWeight a₀ k) C.X p p| ≤ ε * (9^k / k)`. -/
theorem eventually_harmanTypeII_term1_le {a₀ : ℕ} (ha₀ : a₀ < 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ 10 ^ k),
      let C := maynardDecimalCutoffs (10 ^ k) hX
      |∑ p ∈ primeIco C.z₂ C.z₃, siftSum (decimalHarmanWeight a₀ k) C.X p p| ≤
        ε * ((9 : ℝ) ^ k / (k : ℝ)) := by
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = 1000 := ⟨1000, rfl⟩
  have hM1 : 1 ≤ M := by omega
  obtain ⟨K_cut, _, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds
  obtain ⟨K_sm, _, hK_sm⟩ := harmanWeight_small_d_sum_le ha₀ (ε := ε / 4) (C_w := 2) (by positivity) (by norm_num)
  obtain ⟨K_eng, _, hK_eng⟩ := typeII_uncoupled_siftSet_le ha₀
    (ε := ε / (2 * (M : ℝ))) (C_w := 1) (C_mult := 1) (C_UV := 4)
    (by positivity) le_rfl le_rfl (by norm_num)
  obtain ⟨K_gap, hK_gap⟩ := eventually_poly_le_pow10_rpow (2 : ℝ) 0 (show (0 : ℝ) < 1 / (M : ℝ) by positivity)
  obtain ⟨K_p3, hK_p3⟩ := eventually_poly_le_pow10_rpow (2 : ℝ) 0 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨max (max (max K_cut K_pi) (max K_sm K_eng)) (max (max K_gap K_p3) 500000),
    le_trans (le_max_right _ _) (le_max_right _ _), fun k hk hX => ?_⟩
  intro C
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_sm : K_sm ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_eng : K_eng ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_gap : K_gap ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_p3 : K_p3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX1N : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hCX : C.X = 10 ^ k := rfl
  have hcut := hK_cut k hk_cut hX
  have hz1_lo : X ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hcut.2.2.2.1
  have hz2_lo : X ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ) := hcut.2.2.2.2.2.2.1
  have hz3_hi : (C.z₃ : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) := hcut.2.2.2.2.2.2.2.2.2.1
  have hgap : (2 : ℝ) ≤ X ^ ((1 : ℝ) / (M : ℝ)) := by
    have h := hK_gap k hk_gap; rwa [pow_zero, mul_one] at h
  have hX_100 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 100) := by
    have h := hK_p3 k hk_p3; rwa [pow_zero, mul_one] at h
  -- Partition `primeIco C.z₂ C.z₃` by bucket `j < M`
  let U_b : ℕ → Finset ℕ := fun j => (primeIco C.z₂ C.z₃).filter (fun p => p ∈ primeBucket (10 ^ k) M j)
  have hpart_sum : ∑ p ∈ primeIco C.z₂ C.z₃, siftSum (decimalHarmanWeight a₀ k) C.X p p =
      ∑ j ∈ Finset.range M, ∑ p ∈ U_b j, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p := by
    rw [hCX]
    have hinner : ∀ p ∈ primeIco C.z₂ C.z₃,
        siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p =
        ∑ j ∈ Finset.range M, if p ∈ primeBucket (10 ^ k) M j then
          siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p else 0 := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hp1 : 1 ≤ p := hp'.2.one_le
      have hpX : p < 10 ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp hp'.1).2 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X)))
      obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 hp1 hpX
      symm; rw [Finset.sum_eq_single j₀]
      · rw [if_pos (mem_primeBucket.mpr ⟨hlo, hhi, hp'.2⟩)]
      · intro j hj hne
        rw [if_neg]; intro hmem
        have hm := mem_primeBucket.mp hmem
        exact hne (bucketEdge_idx_unique hX1N hM1 ⟨hm.1, hm.2.1⟩ ⟨hlo, hhi⟩)
      · intro hnot; exact absurd (Finset.mem_range.mpr hj₀) hnot
    calc ∑ p ∈ primeIco C.z₂ C.z₃, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p
        = ∑ p ∈ primeIco C.z₂ C.z₃, ∑ j ∈ Finset.range M,
            if p ∈ primeBucket (10 ^ k) M j then siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p else 0 :=
          Finset.sum_congr rfl hinner
      _ = ∑ j ∈ Finset.range M, ∑ p ∈ primeIco C.z₂ C.z₃,
            if p ∈ primeBucket (10 ^ k) M j then siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range M, ∑ p ∈ U_b j, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_filter]
  -- Split each bucket `j` at `L_{j+1} = bucketEdge (10^k) M (j + 1)`
  have hsplit_j : ∀ j ∈ Finset.range M,
      ∑ p ∈ U_b j, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) p p =
        (∑ p ∈ U_b j, decimalHarmanWeight a₀ k p) +
        (∑ p ∈ U_b j, ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (p * n)) +
        (∑ p ∈ U_b j, ∑ n ∈ (siftSet (10 ^ k) p p \
            siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (p * n)) := by
    intro j _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 := (Finset.mem_filter.mp hp).1
    have hpb := mem_primeBucket.mp (Finset.mem_filter.mp hp).2
    have hpX : p < 10 ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1).2
      (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X)))
    have hsp := siftSum_split_cutoff (decimalHarmanWeight a₀ k) hpb.2.2.one_le hpb.2.1.le (X := 10 ^ k)
    rwa [if_pos hpX] at hsp
  -- Part A: `n = 1` terms (`p < C.z₃ < 10^(k - k/30000)`)
  have hpow_sm : X ^ ((9 : ℝ) / 10) < ((10 ^ (k - k / 30000) : ℕ) : ℝ) := by
    have hexp : (9 : ℝ) / 10 * (k : ℝ) < ((k - k / 30000 : ℕ) : ℝ) := by
      have hk_div : k / 30000 ≤ k := Nat.div_le_self k 30000
      have h1 : 30000 * (k / 30000) ≤ k := Nat.mul_div_le k 30000
      have h1R : 30000 * ((k / 30000 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have hsub : ((k - k / 30000 : ℕ) : ℝ) = (k : ℝ) - ((k / 30000 : ℕ) : ℝ) := Nat.cast_sub hk_div
      have hk500R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
      linarith
    dsimp [X]; rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm ((k : ℝ))]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hn1_bd : |∑ j ∈ Finset.range M, ∑ p ∈ U_b j, decimalHarmanWeight a₀ k p| ≤
      (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have hrew : ∑ j ∈ Finset.range M, ∑ p ∈ U_b j, decimalHarmanWeight a₀ k p =
        ∑ p ∈ primeIco C.z₂ C.z₃, (1 : ℝ) * decimalHarmanWeight a₀ k p := by
      simp_rw [one_mul]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Finset.mem_biUnion, Finset.mem_range, U_b, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp
          have hp' := Finset.mem_filter.mp hp
          have hpX : p < 10 ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp hp'.1).2
            (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X)))
          obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 hp'.2.one_le hpX
          exact ⟨j₀, hj₀, hp, mem_primeBucket.mpr ⟨hlo, hhi, hp'.2⟩⟩
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp₁ hp₂
        have h1 := mem_primeBucket.mp (Finset.mem_filter.mp hp₁).2
        have h2 := mem_primeBucket.mp (Finset.mem_filter.mp hp₂).2
        exact hne (bucketEdge_idx_unique hX1N hM1 ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩)
    rw [hrew]
    refine hK_sm k hk_sm (primeIco C.z₂ C.z₃) (fun _ => 1) fun p hp => ⟨?_, by norm_num⟩
    have hp_lt : (p : ℝ) < X ^ ((9 : ℝ) / 10) := by
      have hp3 : (p : ℝ) < (C.z₃ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      exact hp3.trans_le (hz3_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
    exact_mod_cast (hp_lt.trans hpow_sm)
  -- Part B: Diagonal terms (`p, n` with `p * n < X^{0.9}` because `p < z₃` and `n = p'` prime `< L_{j+1}`)
  have hdiag_bd : |∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
        ∑ n ∈ (siftSet (10 ^ k) p p \ siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (p * n)| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    -- Every `(p, n)` in the diagonal has `p * n < 10^(k - k/30000)` and `n` is a prime `≥ p`,
    -- so each `x = p * n` has multiplicity `≤ 2`!
    set S_diag := ((Finset.range M).sigma (fun j =>
      (U_b j).sigma (fun p => (siftSet (10 ^ k) p p \ siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1)))
    have hprod_small : ∀ t ∈ S_diag, t.2.1 * t.2.2 < 10 ^ (k - k / 30000) ∧ t.2.1.Prime ∧ t.2.2.Prime := by
      intro ⟨j, p, n⟩ ht
      rcases Finset.mem_sigma.mp ht with ⟨hj, hpn⟩
      rcases Finset.mem_sigma.mp hpn with ⟨hp, hn⟩
      have hp_ico := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hp_b := mem_primeBucket.mp (Finset.mem_filter.mp hp).2
      have hne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
      rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2 with ⟨hn_s, hn_notL⟩
      rcases mem_siftSet.mp hn_s with ⟨hn1, _, hpn_lt, hnr⟩
      -- Show `n` is prime: if `n` were composite, `n ≥ p^2`, so `p * n ≥ p^3 ≥ z₂^3 > X`!
      have hn_prime : n.Prime := by
        by_contra hnp
        have hm := Nat.minFac_prime hne1
        have hq_ge : p ≤ n.minFac := hnr n.minFac hm (Nat.minFac_dvd n)
        have hsq : n.minFac * n.minFac ≤ n := (sq n.minFac).symm ▸ Nat.minFac_sq_le_self hn1 hnp
        have hp3_le : p * p * p ≤ p * n := by
          calc p * p * p = p * (p * p) := by ring
            _ ≤ p * (n.minFac * n.minFac) := Nat.mul_le_mul_left p (Nat.mul_le_mul hq_ge hq_ge)
            _ ≤ p * n := Nat.mul_le_mul_left p hsq
        have hz2_p : X ^ ((36005 : ℝ) / 100000) ≤ (p : ℝ) :=
          hz2_lo.trans (by exact_mod_cast (Finset.mem_Ico.mp hp_ico.1).1)
        have hp3_gt : X < ((p * p * p : ℕ) : ℝ) := by
          push_cast
          have h1 : X ^ ((108015 : ℝ) / 100000) ≤ (p : ℝ) * (p : ℝ) * (p : ℝ) := by
            have hcube := mul_le_mul (mul_le_mul hz2_p hz2_p (by positivity) (by positivity))
              hz2_p (by positivity) (by positivity)
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos] at hcube
            exact (by convert hcube using 2; norm_num)
          have hXgt : X < X ^ ((108015 : ℝ) / 100000) := by
            have hXgt1 : 1 < X := by
              have : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 100) := hX_100
              have : X ^ ((1 : ℝ) / 100) ≤ X :=
                (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X)
              linarith
            simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (1 : ℝ) < 108015 / 100000)
          exact hXgt.trans_le h1
        have hp3_lt : ((p * p * p : ℕ) : ℝ) < X := by
          dsimp [X]; exact_mod_cast (lt_of_le_of_lt hp3_le hpn_lt)
        linarith
      -- Since `n` is prime and `n ∉ siftSet X p L_{j+1}`, `n < L_{j+1}`!
      have hn_lt_L : n < bucketEdge (10 ^ k) M (j + 1) := by
        by_contra hge
        push_neg at hge
        exact hn_notL (mem_siftSet.mpr ⟨hn1, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n hp_b.2.2.pos) hpn_lt,
          hpn_lt, prime_isRough_of_ge hn_prime hge⟩)
      -- Both `p` and `n` are `< L_{j+1} ≤ p * X^{2/M} ≤ X^{0.42495 + 0.002} < X^{0.45}`, so `p * n < X^{0.9}`!
      have hA_lo : X ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ) := by
        have hlo_p : X ^ ((36005 : ℝ) / 100000) ≤ (p : ℝ) :=
          hz2_lo.trans (by exact_mod_cast (Finset.mem_Ico.mp hp_ico.1).1)
        have hB_le : (p : ℝ) ≤ X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) :=
          (by exact_mod_cast hp_b.2.1.le : (p : ℝ) ≤ (bucketEdge (10 ^ k) M (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
        have hsplit : X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
          rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
        have hXj : X ^ ((35 : ℝ) / 100) ≤ X ^ ((j : ℝ) / (M : ℝ)) := by
          have h1 : X ^ ((35 : ℝ) / 100) * X ^ ((1 : ℝ) / (M : ℝ)) ≤ X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
            rw [← Real.rpow_add hXpos, ← hsplit]
            exact (Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hM_eq]; norm_num)).trans (hlo_p.trans hB_le)
          exact le_of_mul_le_mul_right h1 (by positivity)
        have hfl := Nat.lt_floor_add_one (X ^ ((j : ℝ) / (M : ℝ)))
        have h2 : 2 * X ^ ((1 : ℝ) / 2500) ≤ X ^ ((35 : ℝ) / 100) := by
          have hmul := mul_le_mul_of_nonneg_right hX_100 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2500))
          rw [← Real.rpow_add hXpos] at hmul
          exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
        have hX25 : 1 ≤ X ^ ((1 : ℝ) / 2500) := Real.one_le_rpow hX1 (by norm_num)
        dsimp [bucketEdge]; linarith
      have hpb_bds := primeBucket_bounds hM1 hA_lo hgap (Finset.mem_filter.mp hp).2
      have hp_hi : (p : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) :=
        (by exact_mod_cast (Finset.mem_Ico.mp hp_ico.1).2.le : (p : ℝ) ≤ (C.z₃ : ℝ)).trans hz3_hi
      have hn_hi : (n : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) * X ^ ((2 : ℝ) / (M : ℝ)) :=
        (Nat.cast_le.mpr hn_lt_L.le).trans (hpb_bds.2.2.1.trans (mul_le_mul_of_nonneg_right hp_hi (by positivity)))
      have hpn_lt9 : ((p * n : ℕ) : ℝ) < X ^ ((9 : ℝ) / 10) := by
        rw [Nat.cast_mul]
        calc (p : ℝ) * (n : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) * (X ^ ((42495 : ℝ) / 100000) * X ^ ((2 : ℝ) / (M : ℝ))) :=
              mul_le_mul hp_hi hn_hi (by positivity) (by positivity)
          _ = X ^ ((42495 : ℝ) / 100000 + (42495 : ℝ) / 100000 + (2 : ℝ) / (M : ℝ)) := by
              rw [← mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
          _ < X ^ ((9 : ℝ) / 10) := by
              have hXgt1 : 1 < X := by
                have : X ^ ((1 : ℝ) / 100) ≤ X :=
                  (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X)
                linarith
              exact Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by rw [hM_eq]; norm_num)
      exact ⟨by exact_mod_cast (hpn_lt9.trans hpow_sm), hp_b.2.2, hn_prime⟩
    let α_d : ℕ → ℝ := fun x => ((S_diag.filter (fun t => t.2.1 * t.2.2 = x)).card : ℝ)
    let S_img : Finset ℕ := S_diag.image (fun t => t.2.1 * t.2.2)
    have hrew_d : ∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
          ∑ n ∈ (siftSet (10 ^ k) p p \ siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n) =
        ∑ x ∈ S_img, α_d x * decimalHarmanWeight a₀ k x := by
      have h1 : ∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
            ∑ n ∈ (siftSet (10 ^ k) p p \ siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              decimalHarmanWeight a₀ k (p * n) =
          ∑ t ∈ S_diag, decimalHarmanWeight a₀ k (t.2.1 * t.2.2) := by
        dsimp [S_diag]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_sigma]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun t : Σ _j : ℕ, Σ _p : ℕ, ℕ => t.2.1 * t.2.2)
        (fun t ht => Finset.mem_image_of_mem (fun t : Σ _j : ℕ, Σ _p : ℕ, ℕ => t.2.1 * t.2.2) ht)]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [α_d]
      rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hrew_d]
    refine hK_sm k hk_sm S_img α_d fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨t₀, ht₀, rfl⟩
    refine ⟨(hprod_small t₀ ht₀).1, ?_⟩
    dsimp [α_d]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    set F := S_diag.filter (fun t => t.2.1 * t.2.2 = t₀.2.1 * t₀.2.2)
    have hinj : Set.InjOn (fun t : Σ _j : ℕ, Σ _p : ℕ, ℕ => (t.2.1, t.2.2)) (F : Set _) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases t₁ with ⟨j₁, p₁, n₁⟩; rcases t₂ with ⟨j₂, p₂, n₂⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have hp₁ := mem_primeBucket.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp ht₁).1).2).1).2
      have hp₂ := mem_primeBucket.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp ht₂).1).2).1).2
      have hj_eq : j₁ = j₂ := bucketEdge_idx_unique hX1N hM1 ⟨hp₁.1, hp₁.2.1⟩ ⟨hp₂.1, hp₂.2.1⟩
      subst hj_eq; rfl
    have hcard_le : F.card ≤ 2 := by
      rw [← Finset.card_image_of_injOn hinj]
      have hsub : F.image (fun t : Σ _j : ℕ, Σ _p : ℕ, ℕ => (t.2.1, t.2.2)) ⊆
          (F.image (fun t : Σ _j : ℕ, Σ _p : ℕ, ℕ => (t.2.1, t.2.2))).filter (fun q => q.1 * q.2 = t₀.2.1 * t₀.2.2) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨t, htF, rfl⟩
        exact Finset.mem_filter.mpr ⟨hq, (Finset.mem_filter.mp htF).2⟩
      refine (Finset.card_le_card hsub).trans (card_prime_pair_mul_eq_le_two _ _ ?_)
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, htF, rfl⟩
      exact (hprod_small t (Finset.mem_filter.mp htF).1).2
    exact_mod_cast hcard_le
  -- Part C: Off-diagonal `n ∈ (siftSet (10^k) p L_{j+1}).erase 1` via `typeII_uncoupled_siftSet_le`!
  have hoff_bd : |∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
        ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (p * n)| ≤ (ε / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_j : ∀ j ∈ Finset.range M,
        |∑ p ∈ U_b j, ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n)| ≤
          (ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
      intro j _
      by_cases hemp : U_b j = ∅
      · rw [hemp, Finset.sum_empty, abs_zero]; positivity
      obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1
      have hp₀_b := mem_primeBucket.mp (Finset.mem_filter.mp hp₀).2
      have hL_ge : C.z₁ ≤ bucketEdge (10 ^ k) M (j + 1) :=
        le_trans C.h12 (le_trans hp₀_ico.1 hp₀_b.2.1.le)
      have hrew : ∑ p ∈ U_b j, ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n) =
          ∑ u ∈ U_b j, ∑ v ∈ ({1} : Finset ℕ),
            ∑ n ∈ (siftSet (10 ^ k) (u * v) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              (1 : ℝ) * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [hrew]
      refine hK_eng k hk_eng C.z₁ (bucketEdge (10 ^ k) M (j + 1)) (U_b j) {1} (fun _ => 1) (fun _ => 1)
        hz1_lo hL_ge (Or.inl fun u hu => ?_) (fun u hu => ?_) (fun v hv => ?_) (fun m _ => ?_) ?_ ?_
      · have hu' := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        exact ⟨hz2_lo.trans (Nat.cast_le.mpr hu'.1), (Nat.cast_le.mpr hu'.2.le).trans hz3_hi⟩
      · have hu' := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
        exact ⟨hu'.2.one_le, prime_isRough_of_ge hu'.2 (C.h12.trans (Finset.mem_Ico.mp hu'.1).1), by norm_num⟩
      · rw [Finset.mem_singleton.mp hv]; exact ⟨le_rfl, isRough_one _, by norm_num⟩
      · calc ∑ v ∈ ({1} : Finset ℕ).filter _, |(1 : ℝ)| ≤ ∑ _v ∈ ({1} : Finset ℕ), (1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
          _ = 1 := by simp
      · have hsub : U_b j ⊆ primeIco C.z₁ (10 ^ k) := fun u hu => by
          have hu' := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
          have hico := Finset.mem_Ico.mp hu'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨C.h12.trans hico.1,
            lt_of_lt_of_le hico.2 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X)))⟩, hu'.2⟩
        have hsumU : ∑ u ∈ U_b j, (1 : ℝ) / (u : ℝ) ≤ 4 := by
          have hz1_eq : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
            dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
          calc ∑ u ∈ U_b j, (1 : ℝ) / (u : ℝ) ≤ ∑ p ∈ primeIco C.z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ ≤ 4 := by rw [hz1_eq]; exact (hK_pi k hk_pi).2.1
        simp only [Finset.sum_singleton, Nat.cast_one, div_one, mul_one]; exact hsumU
      · simp
    calc ∑ j ∈ Finset.range M, |∑ p ∈ U_b j, ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n)|
        ≤ ∑ _j ∈ Finset.range M, ((ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ))) := Finset.sum_le_sum hsum_j
      _ = (M : ℝ) * ((ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (ε / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by
          have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          field_simp [hMne]
  -- Combine Parts A, B, C
  rw [hpart_sum, Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have htri : |(∑ j ∈ Finset.range M, ∑ p ∈ U_b j, decimalHarmanWeight a₀ k p) +
        (∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
          ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n)) +
        (∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
          ∑ n ∈ (siftSet (10 ^ k) p p \ siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n))| ≤
      |∑ j ∈ Finset.range M, ∑ p ∈ U_b j, decimalHarmanWeight a₀ k p| +
      |∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
          ∑ n ∈ (siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n)| +
      |∑ j ∈ Finset.range M, ∑ p ∈ U_b j,
          ∑ n ∈ (siftSet (10 ^ k) p p \ siftSet (10 ^ k) p (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (p * n)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Helper: collapse the diagonal bucket piece of Terms 2 & 3 into `prime_pair_same_bucket_brun_le`. -/
private lemma pair_diag_collapse_le {a₀ k M : ℕ} (hM1 : 1 ≤ M) (hM10000 : 10000 ≤ M)
    (hX : 2 ^ 40 ≤ 10 ^ k)
    (hz₀_lo : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (⌊((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊ : ℝ))
    (hz₀_lt_z1 : ⌊((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊ < (maynardDecimalCutoffs (10 ^ k) hX).z₁)
    (hz1_20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ ((maynardDecimalCutoffs (10 ^ k) hX).z₁ : ℝ))
    (hz1_lo647 : ((10 ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ ((maynardDecimalCutoffs (10 ^ k) hX).z₁ : ℝ))
    (hz6_hi : ((maynardDecimalCutoffs (10 ^ k) hX).z₆ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (S_pair : Finset (ℕ × ℕ))
    (hS_info : ∀ x ∈ S_pair, x.1.Prime ∧ x.2.Prime ∧ (maynardDecimalCutoffs (10 ^ k) hX).z₁ ≤ x.2 ∧
      x.2 < x.1 ∧ x.1 * x.2 < (maynardDecimalCutoffs (10 ^ k) hX).z₆ ∧ x.1 * x.2 < 10 ^ k) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let D_max : ℕ := ⌊X ^ ((6445 : ℝ) / 10000)⌋₊
    let z₀ : ℕ := ⌊X ^ ((1 : ℝ) / 2000)⌋₊
    |∑ j ∈ Finset.range M, ∑ x ∈ S_pair.filter (fun x => x.2 ∈ primeBucket (10 ^ k) M j),
        ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
            siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤
      20 * ∑ j ∈ (Finset.range M).filter (fun j => z₀ ≤ bucketEdge (10 ^ k) M j),
        ∑ q ∈ primeBucket (10 ^ k) M j, ∑ p' ∈ primeBucket (10 ^ k) M j,
          (if q * p' ≤ D_max then
            ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, |decimalHarmanWeight a₀ k (q * p' * w)| else 0) := by
  intro X D_max z₀
  set C := maynardDecimalCutoffs (10 ^ k) hX
  let P_b : ℕ → Finset (ℕ × ℕ) := fun j => S_pair.filter (fun x => x.2 ∈ primeBucket (10 ^ k) M j)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hstep1 : |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
        ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
            siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤
      ∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
        ∑ p' ∈ primeIco x.2 (bucketEdge (10 ^ k) M (j + 1)),
          ∑ m ∈ siftSet (10 ^ k) (x.1 * x.2 * p') x.2,
            |decimalHarmanWeight a₀ k (x.1 * x.2 * p' * m)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    have hi := hS_info x (Finset.mem_filter.mp hx).1
    exact abs_sum_siftSet_sdiff_le (decimalHarmanWeight a₀ k) (Nat.mul_pos hi.1.one_le hi.2.1.one_le)
  refine hstep1.trans ?_
  have hterm_j : ∀ j ∈ Finset.range M,
      ∑ x ∈ P_b j, ∑ p' ∈ primeIco x.2 (bucketEdge (10 ^ k) M (j + 1)),
        ∑ m ∈ siftSet (10 ^ k) (x.1 * x.2 * p') x.2,
          |decimalHarmanWeight a₀ k (x.1 * x.2 * p' * m)| ≤
      if z₀ ≤ bucketEdge (10 ^ k) M j then
        20 * ∑ q ∈ primeBucket (10 ^ k) M j, ∑ p' ∈ primeBucket (10 ^ k) M j,
          (if q * p' ≤ D_max then
            ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, |decimalHarmanWeight a₀ k (q * p' * w)| else 0)
      else 0 := by
    intro j _
    by_cases hemp : P_b j = ∅
    · rw [hemp, Finset.sum_empty]
      split_ifs
      · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        · exact le_rfl
      · exact le_rfl
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hi₀ := hS_info x₀ (Finset.mem_filter.mp hx₀).1
    have hqb₀ := mem_primeBucket.mp (Finset.mem_filter.mp hx₀).2
    have hLj_ge_z₀ : z₀ ≤ bucketEdge (10 ^ k) M j := by
      have hq_lo : X ^ ((647 : ℝ) / 10000) ≤ (x₀.2 : ℝ) :=
        hz1_lo647.trans (by exact_mod_cast hi₀.2.2.1)
      have hB_le : (x₀.2 : ℝ) ≤ X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) :=
        (by exact_mod_cast hqb₀.2.1.le : (x₀.2 : ℝ) ≤ (bucketEdge (10 ^ k) M (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
      have hsplit : X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
        rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
      have hXj : X ^ ((1 : ℝ) / 2000) ≤ X ^ ((j : ℝ) / (M : ℝ)) := by
        have h1 : X ^ ((1 : ℝ) / 2000) * X ^ ((1 : ℝ) / (M : ℝ)) ≤ X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
          rw [← Real.rpow_add hXpos, ← hsplit]
          have hexp : (1 : ℝ) / 2000 + (1 : ℝ) / (M : ℝ) ≤ (647 : ℝ) / 10000 := by
            have hM10 : (10000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM10000
            have hinvM : (1 : ℝ) / (M : ℝ) ≤ 1 / 10000 :=
              one_div_le_one_div_of_le (by norm_num) hM10
            linarith
          exact (Real.rpow_le_rpow_of_exponent_le hX1 hexp).trans (hq_lo.trans hB_le)
        exact le_of_mul_le_mul_right h1 (by positivity)
      exact Nat.floor_mono hXj
    rw [if_pos hLj_ge_z₀]
    have hA_lo : X ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ) :=
      hz₀_lo.trans (by exact_mod_cast hLj_ge_z₀)
    have hqp_le_D : ∀ x ∈ P_b j, ∀ p' ∈ primeIco x.2 (bucketEdge (10 ^ k) M (j + 1)),
        x.2 * p' ≤ D_max := fun x hx p' hp' => by
      have hi := hS_info x (Finset.mem_filter.mp hx).1
      have hqb := primeBucket_bounds hM1 hA_lo hgap (Finset.mem_filter.mp hx).2
      have hq_sq : ((x.2 * x.2 : ℕ) : ℝ) ≤ (C.z₆ : ℝ) := by
        exact_mod_cast (le_trans (Nat.mul_le_mul_right x.2 hi.2.2.2.1.le) hi.2.2.2.2.1.le)
      have hp'_le : (p' : ℝ) ≤ (x.2 : ℝ) * X ^ ((2 : ℝ) / (M : ℝ)) :=
        (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp').1).2.le).trans hqb.2.2.1
      apply Nat.le_floor
      rw [Nat.cast_mul]
      calc (x.2 : ℝ) * (p' : ℝ) ≤ (x.2 : ℝ) * ((x.2 : ℝ) * X ^ ((2 : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hp'_le (by positivity)
        _ = ((x.2 * x.2 : ℕ) : ℝ) * X ^ ((2 : ℝ) / (M : ℝ)) := by rw [Nat.cast_mul]; ring
        _ ≤ X ^ ((63991 : ℝ) / 100000) * X ^ ((2 : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right (hq_sq.trans hz6_hi) (by positivity)
        _ = X ^ ((63991 : ℝ) / 100000 + (2 : ℝ) / (M : ℝ)) := (Real.rpow_add hXpos _ _).symm
        _ ≤ X ^ ((6445 : ℝ) / 10000) := by
            refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
            have hM10 : (10000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM10000
            have h2M : (2 : ℝ) / (M : ℝ) ≤ 2 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM10
            linarith
    have hfib_q : ∑ x ∈ P_b j, ∑ p' ∈ primeIco x.2 (bucketEdge (10 ^ k) M (j + 1)),
          ∑ m ∈ siftSet (10 ^ k) (x.1 * x.2 * p') x.2,
            |decimalHarmanWeight a₀ k (x.1 * x.2 * p' * m)| =
        ∑ q ∈ primeBucket (10 ^ k) M j,
          ∑ x ∈ (P_b j).filter (fun x => x.2 = q),
            ∑ p' ∈ primeIco q (bucketEdge (10 ^ k) M (j + 1)),
              ∑ m ∈ siftSet (10 ^ k) (x.1 * q * p') q,
                |decimalHarmanWeight a₀ k (x.1 * q * p' * m)| := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => (Finset.mem_filter.mp hx).2)]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hfib_q, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mul_sum]
    have hswap_p' : ∑ x ∈ (P_b j).filter (fun x => x.2 = q),
          ∑ p' ∈ primeIco q (bucketEdge (10 ^ k) M (j + 1)),
            ∑ m ∈ siftSet (10 ^ k) (x.1 * q * p') q,
              |decimalHarmanWeight a₀ k (x.1 * q * p' * m)| =
        ∑ p' ∈ primeIco q (bucketEdge (10 ^ k) M (j + 1)),
          ∑ x ∈ (P_b j).filter (fun x => x.2 = q),
            ∑ m ∈ siftSet (10 ^ k) (x.1 * q * p') q,
              |decimalHarmanWeight a₀ k (x.1 * q * p' * m)| := Finset.sum_comm
    rw [hswap_p']
    have hsub_p' : primeIco q (bucketEdge (10 ^ k) M (j + 1)) ⊆ primeBucket (10 ^ k) M j := fun p' hp' => by
      have hp'' := Finset.mem_filter.mp hp'
      have hico := Finset.mem_Ico.mp hp''.1
      exact mem_primeBucket.mpr ⟨(mem_primeBucket.mp hq).1.trans hico.1, hico.2, hp''.2⟩
    refine (Finset.sum_le_sum (f := fun p' => ∑ x ∈ (P_b j).filter (fun x => x.2 = q),
        ∑ m ∈ siftSet (10 ^ k) (x.1 * q * p') q, |decimalHarmanWeight a₀ k (x.1 * q * p' * m)|)
      (g := fun p' => 20 * (if q * p' ≤ D_max then
        ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, |decimalHarmanWeight a₀ k (q * p' * w)| else 0)) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_p' (fun _ _ _ => by
        split_ifs
        · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        · simp))
    intro p' hp'
    by_cases hqp_empty : ((P_b j).filter (fun x => x.2 = q)) = ∅
    · rw [hqp_empty, Finset.sum_empty]
      split_ifs
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · simp
    obtain ⟨x₁, hx₁⟩ := Finset.nonempty_iff_ne_empty.mpr hqp_empty
    have hx₁' := Finset.mem_filter.mp hx₁
    have hp'_ico : p' ∈ primeIco x₁.2 (bucketEdge (10 ^ k) M (j + 1)) := by rwa [hx₁'.2]
    have hqp_D : q * p' ≤ D_max := by rw [← hx₁'.2]; exact hqp_le_D x₁ hx₁'.1 p' hp'_ico
    rw [if_pos hqp_D]
    set Px := (P_b j).filter (fun x => x.2 = q)
    set Pairs := Px.sigma (fun x => siftSet (10 ^ k) (x.1 * q * p') q)
    have hmap_w : ∀ y ∈ Pairs, y.1.1 * y.2 ∈ siftSet (10 ^ k) (q * p') z₀ := by
      intro ⟨x, m⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨hx, hm⟩
      have hi := hS_info x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hx2 : x.2 = q := (Finset.mem_filter.mp hx).2
      rcases mem_siftSet.mp hm with ⟨hm1, _, hlt, hmr⟩
      have hmul_lt : q * p' * (x.1 * m) < 10 ^ k := by
        have heq : q * p' * (x.1 * m) = x.1 * q * p' * m := by ring
        rw [heq]; exact hlt
      have hw1 : 1 ≤ x.1 * m := Nat.mul_pos hi.1.one_le hm1
      have hwX : x.1 * m < 10 ^ k :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos (mem_primeBucket.mp hq).2.2.pos (Finset.mem_filter.mp hp').2.pos)) hmul_lt
      have hwr : isRough z₀ (x.1 * m) :=
        isRough_mul (prime_isRough_of_ge hi.1 (hz₀_lt_z1.le.trans (hi.2.2.1.trans hi.2.2.2.1.le)))
          (isRough_of_le (hz₀_lt_z1.le.trans (hx2 ▸ hi.2.2.1)) hmr)
      exact mem_siftSet.mpr ⟨hw1, hwX, hmul_lt, hwr⟩
    have hfib_w : ∀ w ∈ siftSet (10 ^ k) (q * p') z₀,
        (Pairs.filter (fun y => y.1.1 * y.2 = w)).card ≤ 20 := by
      intro w hw
      set Fw := Pairs.filter (fun y => y.1.1 * y.2 = w)
      have hinj_p : Set.InjOn (fun y : Σ _x : ℕ × ℕ, ℕ => y.1.1) (Fw : Set _) := by
        intro ⟨x₁, m₁⟩ hy₁ ⟨x₂, m₂⟩ hy₂ heq
        dsimp only at heq
        have hx1q : x₁.2 = q := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hy₁).1).1).2
        have hx2q : x₂.2 = q := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hy₂).1).1).2
        have hx_eq : x₁ = x₂ := Prod.ext heq (hx1q.trans hx2q.symm)
        have hp1_pos : 0 < x₁.1 := (hS_info x₁ (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp (Finset.mem_filter.mp hy₁).1).1).1).1).1.pos
        have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hp1_pos
          ((Finset.mem_filter.mp hy₁).2.trans (by rw [heq]; exact (Finset.mem_filter.mp hy₂).2.symm))
        subst hx_eq; subst hm_eq; rfl
      rw [← Finset.card_image_of_injOn hinj_p]
      by_cases hemp_f : Fw = ∅
      · rw [hemp_f, Finset.image_empty, Finset.card_empty]; omega
      obtain ⟨⟨x_w, m_w⟩, hy_w⟩ := Finset.nonempty_iff_ne_empty.mpr hemp_f
      have hi_w := hS_info x_w (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hy_w).1).1).1).1
      have hx_wq : x_w.2 = q := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hy_w).1).1).2
      have hm_wr := (mem_siftSet.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hy_w).1).2).2.2.2
      have hw_rough_z1 : isRough C.z₁ w := by
        rw [← (Finset.mem_filter.mp hy_w).2]
        exact isRough_mul (prime_isRough_of_ge hi_w.1 (hi_w.2.2.1.trans hi_w.2.2.2.1.le))
          (isRough_of_le (hx_wq ▸ hi_w.2.2.1) hm_wr)
      have hw' := mem_siftSet.mp hw
      refine card_prime_divisors_le_20 hw'.1 hw'.2.1 hz1_20 hw_rough_z1 _ fun p hp_im => ?_
      rcases Finset.mem_image.mp hp_im with ⟨⟨x, m⟩, hyF, rfl⟩
      have hi := hS_info x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hyF).1).1).1).1
      exact ⟨hi.1, ⟨m, (Finset.mem_filter.mp hyF).2.symm⟩⟩
    calc ∑ x ∈ Px, ∑ m ∈ siftSet (10 ^ k) (x.1 * q * p') q, |decimalHarmanWeight a₀ k (x.1 * q * p' * m)|
        = ∑ y ∈ Pairs, |decimalHarmanWeight a₀ k (q * p' * (y.1.1 * y.2))| := by
          rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => by
            congr 2; ring
      _ = ∑ w ∈ siftSet (10 ^ k) (q * p') z₀,
            ∑ y ∈ Pairs.filter (fun y => y.1.1 * y.2 = w), |decimalHarmanWeight a₀ k (q * p' * (y.1.1 * y.2))| :=
          (Finset.sum_fiberwise_of_maps_to hmap_w _).symm
      _ ≤ ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, 20 * |decimalHarmanWeight a₀ k (q * p' * w)| := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]), Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_w w hw) (abs_nonneg _)
      _ = 20 * ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, |decimalHarmanWeight a₀ k (q * p' * w)| :=
          (Finset.mul_sum _ _ _).symm
  calc ∑ j ∈ Finset.range M, ∑ x ∈ P_b j, ∑ p' ∈ primeIco x.2 (bucketEdge (10 ^ k) M (j + 1)),
          ∑ m ∈ siftSet (10 ^ k) (x.1 * x.2 * p') x.2, |decimalHarmanWeight a₀ k (x.1 * x.2 * p' * m)|
      ≤ ∑ j ∈ Finset.range M, if z₀ ≤ bucketEdge (10 ^ k) M j then
          20 * ∑ q ∈ primeBucket (10 ^ k) M j, ∑ p' ∈ primeBucket (10 ^ k) M j,
            (if q * p' ≤ D_max then ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, |decimalHarmanWeight a₀ k (q * p' * w)| else 0)
        else 0 := Finset.sum_le_sum hterm_j
    _ = 20 * ∑ j ∈ (Finset.range M).filter (fun j => z₀ ≤ bucketEdge (10 ^ k) M j),
          ∑ q ∈ primeBucket (10 ^ k) M j, ∑ p' ∈ primeBucket (10 ^ k) M j,
            (if q * p' ≤ D_max then ∑ w ∈ siftSet (10 ^ k) (q * p') z₀, |decimalHarmanWeight a₀ k (q * p' * w)| else 0) := by
        rw [← Finset.sum_filter, Finset.mul_sum]

/-- Helper: `n = 1` and off-diagonal bucket parts for Terms 2 & 3. -/
private lemma pair_n1_and_off_le {a₀ k M : ℕ} (hM1 : 1 ≤ M) (hk500 : 500000 ≤ k) (hX : 2 ^ 40 ≤ 10 ^ k)
    {ε : ℝ} (hε : 0 < ε)
    (hz1_lo : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ ((maynardDecimalCutoffs (10 ^ k) hX).z₁ : ℝ))
    (hz2_lo : ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((maynardDecimalCutoffs (10 ^ k) hX).z₂ : ℝ))
    (hz3_hi : ((maynardDecimalCutoffs (10 ^ k) hX).z₃ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_lo : ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((maynardDecimalCutoffs (10 ^ k) hX).z₅ : ℝ))
    (hz6_hi : ((maynardDecimalCutoffs (10 ^ k) hX).z₆ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hsum_p_z1 : ∑ p ∈ primeIco (maynardDecimalCutoffs (10 ^ k) hX).z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (hsm : ∀ (S : Finset ℕ) (α : ℕ → ℝ), (∀ d ∈ S, d < 10 ^ (k - k / 30000) ∧ |α d| ≤ 2) →
      |∑ d ∈ S, α d * decimalHarmanWeight a₀ k d| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)))
    (heng : ∀ (z L : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → z ≤ L →
      ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ 1) →
      (∀ m < 10 ^ k, ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ 1) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 16 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 16 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
          α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤ (ε / (8 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)))
    (S_pair : Finset (ℕ × ℕ))
    (hS_info : ∀ x ∈ S_pair, x.1.Prime ∧ x.2.Prime ∧ (maynardDecimalCutoffs (10 ^ k) hX).z₁ ≤ x.2 ∧
      x.2 < x.1 ∧ x.1 * x.2 < (maynardDecimalCutoffs (10 ^ k) hX).z₆ ∧ x.1 * x.2 < 10 ^ k ∧
      inTypeII (maynardDecimalCutoffs (10 ^ k) hX) (x.1 * x.2)) :
    let P_b : ℕ → Finset (ℕ × ℕ) := fun j => S_pair.filter (fun x => x.2 ∈ primeBucket (10 ^ k) M j)
    |∑ j ∈ Finset.range M, ∑ x ∈ P_b j, decimalHarmanWeight a₀ k (x.1 * x.2)| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) ∧
    |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
        ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤ (ε / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by
  intro P_b
  set C := maynardDecimalCutoffs (10 ^ k) hX
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX1N : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hpow_sm : X ^ ((9 : ℝ) / 10) < ((10 ^ (k - k / 30000) : ℕ) : ℝ) := by
    have hexp : (9 : ℝ) / 10 * (k : ℝ) < ((k - k / 30000 : ℕ) : ℝ) := by
      have hk_div : k / 30000 ≤ k := Nat.div_le_self k 30000
      have h1 : 30000 * (k / 30000) ≤ k := Nat.mul_div_le k 30000
      have h1R : 30000 * ((k / 30000 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have hsub : ((k - k / 30000 : ℕ) : ℝ) = (k : ℝ) - ((k / 30000 : ℕ) : ℝ) := Nat.cast_sub hk_div
      have hk500R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
      linarith
    dsimp [X]; rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm ((k : ℝ))]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hinj_pair : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (S_pair : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hi₁ := hS_info x₁ hx₁
    have hi₂ := hS_info x₂ hx₂
    have hdvd : x₁.1 ∣ x₂.1 * x₂.2 := ⟨x₁.2, heq.symm⟩
    rcases hi₁.1.dvd_mul.mp hdvd with h1 | h2
    · have hp : x₁.1 = x₂.1 := (Nat.prime_dvd_prime_iff_eq hi₁.1 hi₂.1).mp h1
      have hq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hi₁.1.pos (heq.trans (by rw [hp]))
      exact Prod.ext hp hq
    · have h12 : x₁.1 = x₂.2 := (Nat.prime_dvd_prime_iff_eq hi₁.1 hi₂.2.1).mp h2
      have h21 : x₁.2 = x₂.1 := Nat.eq_of_mul_eq_mul_left hi₁.1.pos (heq.trans (by rw [mul_comm, h12]))
      have := hi₁.2.2.2.1; have := hi₂.2.2.2.1; omega
  have hn1_bd : |∑ j ∈ Finset.range M, ∑ x ∈ P_b j, decimalHarmanWeight a₀ k (x.1 * x.2)| ≤
      (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    set S_img : Finset ℕ := S_pair.image (fun x => x.1 * x.2)
    have hsum_eq : ∑ j ∈ Finset.range M, ∑ x ∈ P_b j, decimalHarmanWeight a₀ k (x.1 * x.2) =
        ∑ d ∈ S_img, (1 : ℝ) * decimalHarmanWeight a₀ k d := by
      simp_rw [one_mul]
      dsimp only [S_img]
      rw [Finset.sum_image (fun x hx y hy h => hinj_pair hx hy h)]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_biUnion, Finset.mem_range, P_b, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hx, _⟩; exact hx
        · intro hx
          have hi := hS_info x hx
          have hqX : x.2 < 10 ^ k := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hi.1.pos) hi.2.2.2.2.2.1
          obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 hi.2.1.one_le hqX
          exact ⟨j₀, hj₀, hx, mem_primeBucket.mpr ⟨hlo, hhi, hi.2.1⟩⟩
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        have h1 := mem_primeBucket.mp (Finset.mem_filter.mp hx₁).2
        have h2 := mem_primeBucket.mp (Finset.mem_filter.mp hx₂).2
        exact hne (bucketEdge_idx_unique hX1N hM1 ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩)
    rw [hsum_eq]
    exact hsm S_img (fun _ => 1) fun d hd => by
      refine ⟨?_, by norm_num⟩
      rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
      have hlt6 : ((x.1 * x.2 : ℕ) : ℝ) < X ^ ((9 : ℝ) / 10) := by
        have h1 : ((x.1 * x.2 : ℕ) : ℝ) < (C.z₆ : ℝ) := by exact_mod_cast (hS_info x hx).2.2.2.2.1
        exact h1.trans_le (hz6_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
      exact_mod_cast (hlt6.trans hpow_sm)
  have hoff_bd : |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
        ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤ (ε / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_j : ∀ j ∈ Finset.range M,
        |∑ x ∈ P_b j, ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤
          (ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
      intro j _
      let P_A := (P_b j).filter (fun x => C.z₂ ≤ x.1 * x.2 ∧ x.1 * x.2 < C.z₃)
      let P_B := (P_b j).filter (fun x => C.z₅ ≤ x.1 * x.2 ∧ x.1 * x.2 < C.z₆)
      have hdisj : Disjoint P_A P_B := by
        rw [Finset.disjoint_left]; intro x hA hB
        have h1 := (Finset.mem_filter.mp hA).2.2
        have h2 := (Finset.mem_filter.mp hB).2.1
        have := C.h34; have := C.h45; omega
      have hunion : P_b j = P_A ∪ P_B := by
        ext x; simp only [P_A, P_B, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases (hS_info x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2 with hA | hB
          · exact Or.inl ⟨hx, hA⟩
          · exact Or.inr ⟨hx, hB⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [hunion, Finset.sum_union hdisj]
      refine (abs_add_le _ _).trans ?_
      have hpart_case : ∀ (P_sub : Finset (ℕ × ℕ)), P_sub ⊆ P_b j →
          ((∀ x ∈ P_sub, X ^ ((36005 : ℝ) / 100000) ≤ ((x.1 * x.2 : ℕ) : ℝ) ∧
              ((x.1 * x.2 : ℕ) : ℝ) ≤ X ^ ((42495 : ℝ) / 100000)) ∨
           (∀ x ∈ P_sub, X ^ ((57505 : ℝ) / 100000) ≤ ((x.1 * x.2 : ℕ) : ℝ) ∧
              ((x.1 * x.2 : ℕ) : ℝ) ≤ X ^ ((63991 : ℝ) / 100000))) →
          |∑ x ∈ P_sub, ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤
            (ε / (8 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
        intro P_sub hPsub hcase
        by_cases hemp : P_sub = ∅
        · rw [hemp, Finset.sum_empty, abs_zero]; positivity
        obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hx₀_b := hPsub hx₀
        have hL_ge : C.z₁ ≤ bucketEdge (10 ^ k) M (j + 1) :=
          le_trans (hS_info x₀ (Finset.mem_filter.mp hx₀_b).1).2.2.1
            (mem_primeBucket.mp (Finset.mem_filter.mp hx₀_b).2).2.1.le
        set U_sub : Finset ℕ := P_sub.image (fun x => x.1 * x.2)
        have hinj_sub : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (P_sub : Set (ℕ × ℕ)) :=
          hinj_pair.mono (fun x hx => (Finset.mem_filter.mp (hPsub hx)).1)
        have hrew : ∑ x ∈ P_sub, ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              decimalHarmanWeight a₀ k (x.1 * x.2 * n) =
            ∑ u ∈ U_sub, ∑ v ∈ ({1} : Finset ℕ),
              ∑ n ∈ (siftSet (10 ^ k) (u * v) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
                (1 : ℝ) * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj_sub hx hy h)]
          refine Finset.sum_congr rfl fun x _ => by simp
        rw [hrew]
        refine heng C.z₁ (bucketEdge (10 ^ k) M (j + 1)) U_sub {1} (fun _ => 1) (fun _ => 1)
          hz1_lo hL_ge ?_ ?_ (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact ⟨le_rfl, isRough_one _, by norm_num⟩)
          (fun m _ => by
            calc ∑ v ∈ ({1} : Finset ℕ).filter _, |(1 : ℝ)| ≤ ∑ _v ∈ ({1} : Finset ℕ), (1 : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
              _ = 1 := by simp) ?_ (by simp)
        · rcases hcase with hA | hB
          · exact Or.inl fun u hu => by rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact hA x hx
          · exact Or.inr fun u hu => by rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact hB x hx
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          have hi := hS_info x (Finset.mem_filter.mp (hPsub hx)).1
          exact ⟨Nat.mul_pos hi.1.one_le hi.2.1.one_le,
            isRough_mul (prime_isRough_of_ge hi.1 (hi.2.2.1.trans hi.2.2.2.1.le))
              (prime_isRough_of_ge hi.2.1 hi.2.2.1), by norm_num⟩
        · simp only [Finset.sum_singleton, Nat.cast_one, div_one, mul_one]
          rw [Finset.sum_image (fun x hx y hy h => hinj_sub hx hy h)]
          have hsub_prod : P_sub ⊆ primeIco C.z₁ (10 ^ k) ×ˢ primeIco C.z₁ (10 ^ k) := fun x hx => by
            have hi := hS_info x (Finset.mem_filter.mp (hPsub hx)).1
            have hpX : x.1 < 10 ^ k := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hi.2.1.pos) hi.2.2.2.2.2.1
            have hqX : x.2 < 10 ^ k := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hi.1.pos) hi.2.2.2.2.2.1
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.2.2.1.trans hi.2.2.2.1.le, hpX⟩, hi.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.2.2.1, hqX⟩, hi.2.1⟩⟩
          calc ∑ x ∈ P_sub, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
              ≤ ∑ x ∈ primeIco C.z₁ (10 ^ k) ×ˢ primeIco C.z₁ (10 ^ k), (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_prod (fun _ _ _ => by positivity)
            _ = (∑ p ∈ primeIco C.z₁ (10 ^ k), (1 : ℝ) / (p : ℝ)) *
                (∑ q ∈ primeIco C.z₁ (10 ^ k), (1 : ℝ) / (q : ℝ)) := by
                rw [Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [Nat.cast_mul]; ring
            _ ≤ 4 * 4 := mul_le_mul hsum_p_z1 hsum_p_z1 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
            _ = 16 := by norm_num
      have hA_bd := hpart_case P_A (Finset.filter_subset _ _) (Or.inl fun x hx => by
        have h := (Finset.mem_filter.mp hx).2
        exact ⟨hz2_lo.trans (Nat.cast_le.mpr h.1), (Nat.cast_le.mpr h.2.le).trans hz3_hi⟩)
      have hB_bd := hpart_case P_B (Finset.filter_subset _ _) (Or.inr fun x hx => by
        have h := (Finset.mem_filter.mp hx).2
        exact ⟨hz5_lo.trans (Nat.cast_le.mpr h.1), (Nat.cast_le.mpr h.2.le).trans hz6_hi⟩)
      have hsum2 : (ε / (8 * (M : ℝ)) + ε / (8 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) ≤
          (ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by
          have hrew : ε / (8 * (M : ℝ)) + ε / (8 * (M : ℝ)) = ε / (4 * (M : ℝ)) := by ring
          rw [hrew]; exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)) (by positivity)
      linarith
    calc ∑ j ∈ Finset.range M, |∑ x ∈ P_b j,
            ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              decimalHarmanWeight a₀ k (x.1 * x.2 * n)|
        ≤ ∑ _j ∈ Finset.range M, ((ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ))) := Finset.sum_le_sum hsum_j
      _ = (M : ℝ) * ((ε / (2 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (ε / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by field_simp [hMpos.ne']
  exact ⟨hn1_bd, hoff_bd⟩

/-- **Harman Type II — Terms 2 & 3 (Unified Pair Lemma)**:
For any `ε > 0` and `(a_fn, b_fn)` selecting either `(C.z₁, C.z₂)` or `(C.z₃, C.z₄)`,
eventually `|∑ x ∈ (pairSet C a b).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)),
siftSum (decimalHarmanWeight a₀ k) C.X (x.1 * x.2) x.2| ≤ ε * (9^k / k)`. -/
theorem eventually_harmanTypeII_pair_le {a₀ : ℕ} (ha₀ : a₀ < 10) (useUpper : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ 10 ^ k),
      let C := maynardDecimalCutoffs (10 ^ k) hX
      let a := if useUpper then C.z₃ else C.z₁
      let b := if useUpper then C.z₄ else C.z₂
      |∑ x ∈ (pairSet C a b).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)),
          siftSum (decimalHarmanWeight a₀ k) C.X (x.1 * x.2) x.2| ≤
        ε * ((9 : ℝ) ^ k / (k : ℝ)) := by
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max (Nat.ceil (400 * (10 : ℝ) ^ 18 / ε)) 10000 := ⟨_, rfl⟩
  have hM10000 : 10000 ≤ M := by rw [hM_eq]; exact le_max_right _ _
  have hM1 : 1 ≤ M := by omega
  have hM_eps : 400 * (10 : ℝ) ^ 18 / ε ≤ (M : ℝ) := by
    rw [hM_eq]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  clear hM_eq
  obtain ⟨K_cut, _, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds
  obtain ⟨K_sm, _, hK_sm⟩ := harmanWeight_small_d_sum_le ha₀ (ε := ε / 4) (C_w := 2) (by positivity) (by norm_num)
  obtain ⟨K_eng, _, hK_eng⟩ := typeII_uncoupled_siftSet_le ha₀
    (ε := ε / (8 * (M : ℝ))) (C_w := 1) (C_mult := 1) (C_UV := 16)
    (by positivity) le_rfl le_rfl (by norm_num)
  obtain ⟨_, _, hK_diag_M⟩ := prime_pair_same_bucket_brun_le ha₀
  obtain ⟨K_diag, _, hK_diag⟩ := hK_diag_M M hM1
  obtain ⟨K_gap, hK_gap⟩ := eventually_poly_le_pow10_rpow (2 : ℝ) 0 (show (0 : ℝ) < 1 / (M : ℝ) by positivity)
  set K_k2 : ℕ := Nat.ceil (Real.sqrt (10 ^ 22 * (M : ℝ) / ε)) + 500000
  refine ⟨max (max (max K_cut K_pi) (max K_sm K_eng)) (max (max K_diag K_gap) K_k2),
    le_trans (by dsimp [K_k2]; omega) (le_trans (le_max_right _ _) (le_max_right _ _)), fun k hk hX => ?_⟩
  intro C a b
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_sm : K_sm ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_eng : K_eng ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_diag : K_diag ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_gap : K_gap ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_k2 : K_k2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hk500 : 500000 ≤ k := le_trans (by dsimp [K_k2]; omega) hk_k2
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX1N : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  rcases hK_cut k hk_cut hX with ⟨hz₀_lo, _, hz₀_lt_z1, hz1_20, hz1_lo647, _, hz2_lo, _, _, hz3_hi, hz5_lo, _, _, hz6_hi, _, _, _, _⟩
  have hz1_lo : X ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hz1_20
  have hgap : (2 : ℝ) ≤ X ^ ((1 : ℝ) / (M : ℝ)) := by
    have h := hK_gap k hk_gap; rwa [pow_zero, mul_one] at h
  have hz1_eq : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
    dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
  have hsum_p_z1 : ∑ p ∈ primeIco C.z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4 := by
    rw [hz1_eq]; exact (hK_pi k hk_pi).2.1
  obtain ⟨S_pair, hS_pair_eq⟩ :
      ∃ S : Finset (ℕ × ℕ), S = (pairSet C a b).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)) :=
    ⟨_, rfl⟩
  rw [← hS_pair_eq]
  have hS_info : ∀ x ∈ S_pair, x.1.Prime ∧ x.2.Prime ∧ C.z₁ ≤ x.2 ∧ x.2 < x.1 ∧
      x.1 * x.2 < C.z₆ ∧ x.1 * x.2 < 10 ^ k ∧ inTypeII C (x.1 * x.2) := fun x hx => by
    rw [hS_pair_eq] at hx
    rcases Finset.mem_filter.mp hx with ⟨hpair, _, hT2⟩
    rcases mem_pairSet.mp hpair with ⟨hp, hq⟩
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    have hq_ico := Finset.mem_Ico.mp hq'.1
    have hlt6 : x.1 * x.2 < C.z₆ := by
      rcases hT2 with ⟨_, h3⟩ | ⟨_, h6⟩
      · exact lt_of_lt_of_le h3 (le_trans C.h34 (le_trans C.h45 C.h56))
      · exact h6
    exact ⟨hp'.2, hq'.2, hq_ico.1, hq_ico.2, hlt6, lt_of_lt_of_le hlt6 C.h6X, hT2⟩
  clear hS_pair_eq
  let P_b : ℕ → Finset (ℕ × ℕ) := fun j => S_pair.filter (fun x => x.2 ∈ primeBucket (10 ^ k) M j)
  have hpart_q : ∑ x ∈ S_pair, siftSum (decimalHarmanWeight a₀ k) C.X (x.1 * x.2) x.2 =
      ∑ j ∈ Finset.range M, ∑ x ∈ P_b j, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 := by
    have hCX : C.X = 10 ^ k := rfl
    rw [hCX]
    have hinner : ∀ x ∈ S_pair,
        siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 =
        ∑ j ∈ Finset.range M, if x.2 ∈ primeBucket (10 ^ k) M j then
          siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 else 0 := fun x hx => by
      have hi := hS_info x hx
      have hqX : x.2 < 10 ^ k := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hi.1.pos) hi.2.2.2.2.2.1
      obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 hi.2.1.one_le hqX
      symm; rw [Finset.sum_eq_single j₀]
      · rw [if_pos (mem_primeBucket.mpr ⟨hlo, hhi, hi.2.1⟩)]
      · intro j _ hne
        rw [if_neg]; intro hmem
        have hm := mem_primeBucket.mp hmem
        exact hne (bucketEdge_idx_unique hX1N hM1 ⟨hm.1, hm.2.1⟩ ⟨hlo, hhi⟩)
      · intro hnot; exact absurd (Finset.mem_range.mpr hj₀) hnot
    calc ∑ x ∈ S_pair, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2
        = ∑ x ∈ S_pair, ∑ j ∈ Finset.range M, if x.2 ∈ primeBucket (10 ^ k) M j then
            siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 else 0 := Finset.sum_congr rfl hinner
      _ = ∑ j ∈ Finset.range M, ∑ x ∈ S_pair, if x.2 ∈ primeBucket (10 ^ k) M j then
            siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range M, ∑ x ∈ P_b j, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 := by
          refine Finset.sum_congr rfl fun j _ => by symm; dsimp only [P_b]; rw [Finset.sum_filter]
  have hsplit_j : ∀ j ∈ Finset.range M,
      ∑ x ∈ P_b j, siftSum (decimalHarmanWeight a₀ k) (10 ^ k) (x.1 * x.2) x.2 =
        (∑ x ∈ P_b j, decimalHarmanWeight a₀ k (x.1 * x.2)) +
        (∑ x ∈ P_b j, ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)) +
        (∑ x ∈ P_b j, ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
            siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)) := by
    intro j _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hi := hS_info x (Finset.mem_filter.mp hx).1
    have hqb := mem_primeBucket.mp (Finset.mem_filter.mp hx).2
    have hsp := siftSum_split_cutoff (decimalHarmanWeight a₀ k) (Nat.mul_pos hi.1.one_le hi.2.1.one_le) hqb.2.1.le (X := 10 ^ k)
    rwa [if_pos hi.2.2.2.2.2.1] at hsp
  have ⟨hn1_bd, hoff_bd⟩ := pair_n1_and_off_le hM1 hk500 hX hε hz1_lo hz2_lo hz3_hi hz5_lo hz6_hi
    hsum_p_z1 (hK_sm k hk_sm) (hK_eng k hk_eng) S_pair hS_info
  have hdiag_bd : |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
        ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
            siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (x.1 * x.2 * n)| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    set D_max : ℕ := ⌊X ^ ((6445 : ℝ) / 10000)⌋₊
    have hD_max_le : (D_max : ℝ) ≤ X ^ ((6445 : ℝ) / 10000) := Nat.floor_le (by positivity)
    have hcol := pair_diag_collapse_le (a₀ := a₀) hM1 hM10000 hX hz₀_lo hz₀_lt_z1 hz1_20 hz1_lo647 hz6_hi hgap S_pair
      (fun x hx => let hi := hS_info x hx; ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1⟩)
    have hdiag_call := hK_diag k hk_diag D_max ⌊X ^ ((1 : ℝ) / 2000)⌋₊ hD_max_le hz₀_lo
    have hcoeff_small : 20 * (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) ≤
        ε / 4 := by
      have h1 : 80 * (10 : ℝ) ^ 18 / (M : ℝ) ≤ ε / 5 := by
        rw [div_le_iff₀ hMpos]
        have h := (div_le_iff₀ hε).mp hM_eps
        linarith
      have hk_sq : 10 ^ 22 * (M : ℝ) / ε ≤ (k : ℝ) ^ 2 := by
        have hk_ge_sq : Real.sqrt (10 ^ 22 * (M : ℝ) / ε) ≤ (k : ℝ) := by
          have h1' : (K_k2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_k2
          have h2' : Real.sqrt (10 ^ 22 * (M : ℝ) / ε) ≤ (K_k2 : ℝ) := by
            dsimp [K_k2]; push_cast; linarith [Nat.le_ceil (Real.sqrt (10 ^ 22 * (M : ℝ) / ε))]
          linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_ge_sq 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have h2 : (80 * (10 : ℝ) ^ 18 * (M : ℝ) + 80) / (k : ℝ) ^ 2 ≤ ε / 20 := by
        rw [div_le_iff₀ (by positivity)]
        have h := (div_le_iff₀ hε).mp hk_sq
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        have hrew2 : ε / 20 * (k : ℝ) ^ 2 = (1 / 20) * ((k : ℝ) ^ 2 * ε) := by ring
        linarith
      have hrew : 20 * (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) =
          80 * (10 : ℝ) ^ 18 / (M : ℝ) + (80 * (10 : ℝ) ^ 18 * (M : ℝ) + 80) / (k : ℝ) ^ 2 := by ring
      linarith
    calc |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
            ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
                siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              decimalHarmanWeight a₀ k (x.1 * x.2 * n)|
        ≤ 20 * ((4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) *
            ((9 : ℝ) ^ k / (k : ℝ))) :=
          hcol.trans (mul_le_mul_of_nonneg_left hdiag_call (by norm_num))
      _ = (20 * (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2)) *
            ((9 : ℝ) ^ k / (k : ℝ)) := by ring
      _ ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := mul_le_mul_of_nonneg_right hcoeff_small (by positivity)
  -- Combine Parts A, B, C
  rw [hpart_q, Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have htri : |(∑ j ∈ Finset.range M, ∑ x ∈ P_b j, decimalHarmanWeight a₀ k (x.1 * x.2)) +
        (∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
          ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (x.1 * x.2 * n)) +
        (∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
          ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
              siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (x.1 * x.2 * n))| ≤
      |∑ j ∈ Finset.range M, ∑ x ∈ P_b j, decimalHarmanWeight a₀ k (x.1 * x.2)| +
      |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
          ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (x.1 * x.2 * n)| +
      |∑ j ∈ Finset.range M, ∑ x ∈ P_b j,
          ∑ n ∈ (siftSet (10 ^ k) (x.1 * x.2) x.2 \
              siftSet (10 ^ k) (x.1 * x.2) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (x.1 * x.2 * n)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end Term1AndPairTerms

end Maynard2019PrimesMissingDecimalDigit
