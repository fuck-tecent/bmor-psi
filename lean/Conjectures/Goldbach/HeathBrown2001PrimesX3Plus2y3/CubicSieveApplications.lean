import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.SieveBoundsCubic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.LargeModuliTypeIDifference

/-!
# Module 8N: Concrete Selberg Sieve Applications for a^3 + 2*b^3

Applies the abstract optimal Selberg upper bound sieve (Module 8K) and the
large-moduli Type I equidistribution bound up to D <= N^(2 - delta) (Module 7I)
directly to the cubic sequence {a^3 + 2*b^3 : (a, b) in [1, N]^2, gcd(a, b) = 1}:

1. Positive-density prime set cubicSievePrimes z and downward-closed level family
   cubicSieveLevelSet z D, with proof that sifting coprimeBox N by all primes <= z
   coincides identically with sifting by cubicSievePrimes z.
2. Concrete Selberg upper bound selberg_upper_bound_cubic_box on coprimeBox N,
   together with power-saving remainder bound selberg_upper_bound_cubic_box_power_saving
   for D^2 <= N^(2 - delta).
3. Explicit lower bounds on the Selberg denominator cubicSelbergG z D:
   positivity, sum over squarefree z-smooth integers <= D, and prime sum bound.
4. Fixed-divisor Selberg upper bound selberg_upper_bound_cubic_divSet on
   coprimeCubicDivSet N q and thin-strip prime-factor upper bound
   thin_strip_prime_factor_bound for Harman-Buchstab sieve applications.
-/

namespace HeathBrown2001

open Finset Filter Topology

noncomputable section

/-! ## Section 1: Positive-Density Sieve Primes and Squarefree Products -/

/-- Primes p in [2, z] with strictly positive Type I density typeIDensity p > 0. -/
def cubicSievePrimes (z : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 z).filter Nat.Prime).filter (fun p => 0 < typeIDensity p)

/-- Downward-closed Selberg level family of subsets T of cubicSievePrimes z
    whose product is at most D. -/
def cubicSieveLevelSet (z D : ℕ) : Finset (Finset ℕ) :=
  (cubicSievePrimes z).powerset.filter (fun T => ∏ p ∈ T, p ≤ D)

lemma mem_cubicSievePrimes {z p : ℕ} (hp : p ∈ cubicSievePrimes z) :
    p.Prime ∧ 2 ≤ p ∧ p ≤ z ∧ 0 < typeIDensity p ∧ typeIDensity p < 1 := by
  simp only [cubicSievePrimes, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.1.2, hp.1.1.1, hp.1.1.2, hp.2, typeIDensity_prime_lt_one hp.1.2⟩

lemma cubicSieveLevelSet_sub {z D : ℕ} (T : Finset ℕ) (hT : T ∈ cubicSieveLevelSet z D) :
    T ⊆ cubicSievePrimes z :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1

lemma cubicSieveLevelSet_prod_le {z D : ℕ} (T : Finset ℕ) (hT : T ∈ cubicSieveLevelSet z D) :
    ∏ p ∈ T, p ≤ D :=
  (Finset.mem_filter.mp hT).2

lemma prod_le_prod_of_subset_primes {U T : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hTU : T ⊆ U) :
    ∏ p ∈ T, p ≤ ∏ p ∈ U, p := by
  have hdisj : Disjoint T (U \ T) := Finset.disjoint_sdiff
  have hunion : T ∪ (U \ T) = U := Finset.union_sdiff_of_subset hTU
  rw [← hunion, Finset.prod_union hdisj]
  have hge1 : 1 ≤ ∏ p ∈ U \ T, p :=
    Finset.one_le_prod (fun p hp => (hU p (Finset.mem_sdiff.mp hp).1).one_le)
  exact Nat.le_mul_of_pos_right _ hge1

lemma cubicSieveLevelSet_down {z D : ℕ} (U : Finset ℕ) (hU : U ∈ cubicSieveLevelSet z D)
    (T : Finset ℕ) (hTU : T ⊆ U) : T ∈ cubicSieveLevelSet z D := by
  have hU_sub := cubicSieveLevelSet_sub U hU
  have hU_le := cubicSieveLevelSet_prod_le U hU
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hTU hU_sub), ?_⟩
  have hU_prime : ∀ p ∈ U, p.Prime := fun p hp => (mem_cubicSievePrimes (hU_sub hp)).1
  exact le_trans (prod_le_prod_of_subset_primes hU_prime hTU) hU_le

lemma empty_mem_cubicSieveLevelSet {z D : ℕ} (hD : 1 ≤ D) :
    (∅ : Finset ℕ) ∈ cubicSieveLevelSet z D := by
  simp only [cubicSieveLevelSet, Finset.mem_filter, Finset.mem_powerset,
    Finset.empty_subset, Finset.prod_empty, true_and]
  exact hD

/-- Any finite set of primes has a squarefree, positive product whose primeFactors equal the set. -/
lemma squarefree_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have hq_prime : q.Prime := hT q (Finset.mem_insert_self q S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime := hS_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hq_prime hp_prime).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hq_prime.squarefree, ih hS_prime⟩

lemma prod_primes_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    0 < ∏ p ∈ T, p :=
  Finset.prod_pos (fun p hp => (hT p hp).pos)

lemma primeFactors_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have hq_prime : q.Prime := hT q (Finset.mem_insert_self q S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Nat.primeFactors_mul hq_prime.ne_zero (prod_primes_pos hS_prime).ne',
      hq_prime.primeFactors, ih hS_prime, Finset.singleton_union]

lemma prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (m : ℕ) :
    (∏ p ∈ T, p) ∣ m ↔ ∀ p ∈ T, p ∣ m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have hq_prime : q.Prime := hT q (Finset.mem_insert_self q S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime := hS_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hq_prime hp_prime).mpr hne
    have hmul_iff : q * (∏ p ∈ S, p) ∣ m ↔ q ∣ m ∧ (∏ p ∈ S, p) ∣ m :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmul_iff, ih hS_prime]
    simp only [Finset.mem_insert, forall_eq_or_imp]

lemma typeIDensity_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    typeIDensity (∏ p ∈ T, p) = ∏ p ∈ T, typeIDensity p := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, typeIDensity, rhoCubic_one, Nat.cast_one,
      Nat.primeFactors_one, one_mul]
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hq_prime : q.Prime := hT q (Finset.mem_insert_self q S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime := hS_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hq_prime hp_prime).mpr hne
    rw [typeIDensity_mul_of_coprime hq_prime.ne_zero (prod_primes_pos hS_prime).ne' hcop, ih hS_prime]

/-- A prime p with typeIDensity p = 0 never divides a^3 + 2*b^3 for coprime (a, b). -/
lemma not_dvd_cubic_of_typeIDensity_eq_zero {p a b : ℕ} (hp : p.Prime)
    (hdens : typeIDensity p = 0) (hcop : Nat.Coprime a b) :
    ¬ p ∣ a ^ 3 + 2 * b ^ 3 := by
  intro hdvd
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r, ⟨hr_mem, _⟩, _⟩ := exists_unique_root_of_coprime_dvd hcop hdvd
  have hcard_pos : 0 < (cubicCongRoots p).card := Finset.card_pos.mpr ⟨r, hr_mem⟩
  have hrho_pos : 0 < rhoCubic p := by rw [rhoCubic_eq_card]; exact hcard_pos
  have hpos : 0 < typeIDensity p := by
    rw [typeIDensity_prime hp]
    exact div_pos (by exact_mod_cast hrho_pos) (by positivity)
  linarith

/-- Sifting coprimeBox N by all primes p <= z coincides with sifting by cubicSievePrimes z. -/
lemma coprimeBox_sift_eq_cubicSievePrimes (N z : ℕ) :
    (coprimeBox N).filter (fun ab =>
      ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) =
    (coprimeBox N).filter (fun ab =>
      ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) := by
  ext ab
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hab, hall⟩
    refine ⟨hab, fun p hp => hall p ?_⟩
    exact (Finset.mem_filter.mp hp).1
  · rintro ⟨hab, hall⟩
    refine ⟨hab, fun p hp => ?_⟩
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    by_cases hpos : 0 < typeIDensity p
    · exact hall p (Finset.mem_filter.mpr ⟨hp, hpos⟩)
    · have hzero : typeIDensity p = 0 :=
        le_antisymm (not_lt.mp hpos) (typeIDensity_nonneg p)
      exact not_dvd_cubic_of_typeIDensity_eq_zero hp_prime hzero (Finset.mem_filter.mp hab).2

/-! ## Section 2: Concrete Selberg Upper Bound on coprimeBox N -/

/-- The Selberg denominator G(z, D) = sum_{U in cubicSieveLevelSet z D} prod_{p in U} w(p)/(1 - w(p)). -/
def cubicSelbergG (z D : ℕ) : ℝ :=
  ∑ U ∈ cubicSieveLevelSet z D, ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p))

lemma one_le_cubicSelbergG {z D : ℕ} (hD : 1 ≤ D) : 1 ≤ cubicSelbergG z D := by
  unfold cubicSelbergG
  have hterm_nn : ∀ U ∈ cubicSieveLevelSet z D,
      0 ≤ ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p)) := by
    intro U hU
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hmem := mem_cubicSievePrimes (cubicSieveLevelSet_sub U hU hp)
    exact div_nonneg hmem.2.2.2.1.le (sub_pos.mpr hmem.2.2.2.2).le
  calc (1 : ℝ) = ∏ p ∈ (∅ : Finset ℕ), (typeIDensity p / (1 - typeIDensity p)) := by simp
    _ ≤ ∑ U ∈ cubicSieveLevelSet z D, ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p)) :=
        Finset.single_le_sum hterm_nn (empty_mem_cubicSieveLevelSet hD)

lemma cubicSelbergG_pos {z D : ℕ} (hD : 1 ≤ D) : 0 < cubicSelbergG z D :=
  lt_of_lt_of_le zero_lt_one (one_le_cubicSelbergG hD)

/-- For T₁, T₂ in cubicSieveLevelSet z D, the product over T₁ ∪ T₂ is squarefree and <= D^2. -/
lemma prod_union_le_sq {z D : ℕ} {T₁ T₂ : Finset ℕ}
    (h1 : T₁ ∈ cubicSieveLevelSet z D) (h2 : T₂ ∈ cubicSieveLevelSet z D) :
    ∏ p ∈ T₁ ∪ T₂, p ≤ D ^ 2 := by
  have hsub : ∏ p ∈ T₁ ∪ T₂, p ≤ (∏ p ∈ T₁, p) * (∏ p ∈ T₂, p) := by
    have hunion : T₁ ∪ T₂ = T₁ ∪ (T₂ \ T₁) := (Finset.union_sdiff_self_eq_union).symm
    rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
    have hT₂_prime : ∀ p ∈ T₂, p.Prime := fun p hp =>
      (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₂ h2 hp)).1
    exact Nat.mul_le_mul_left _ (prod_le_prod_of_subset_primes hT₂_prime Finset.sdiff_subset)
  calc ∏ p ∈ T₁ ∪ T₂, p
      ≤ (∏ p ∈ T₁, p) * (∏ p ∈ T₂, p) := hsub
    _ ≤ D * D := Nat.mul_le_mul (cubicSieveLevelSet_prod_le T₁ h1) (cubicSieveLevelSet_prod_le T₂ h2)
    _ = D ^ 2 := (sq D).symm

/-- Number of pairs (T₁, T₂) in D_set × D_set with prod(T₁ ∪ T₂) = d is at most 4^(d.primeFactors.card). -/
lemma card_pairs_union_prod_eq_le (z D d : ℕ) :
    (((cubicSieveLevelSet z D) ×ˢ (cubicSieveLevelSet z D)).filter
        (fun P => ∏ p ∈ P.1 ∪ P.2, p = d)).card ≤ 4 ^ d.primeFactors.card := by
  have hsub : ((cubicSieveLevelSet z D) ×ˢ (cubicSieveLevelSet z D)).filter
        (fun P => ∏ p ∈ P.1 ∪ P.2, p = d) ⊆
      d.primeFactors.powerset ×ˢ d.primeFactors.powerset := by
    intro ⟨T₁, T₂⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hmem ⊢
    have hU_prime : ∀ p ∈ T₁ ∪ T₂, p.Prime := fun p hp => by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₁ hmem.1.1 hp1)).1
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₂ hmem.1.2 hp2)).1
    have hpf : d.primeFactors = T₁ ∪ T₂ := by
      rw [← hmem.2, primeFactors_prod_of_primes hU_prime]
    rw [hpf]
    exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  calc (((cubicSieveLevelSet z D) ×ˢ (cubicSieveLevelSet z D)).filter
          (fun P => ∏ p ∈ P.1 ∪ P.2, p = d)).card
      ≤ (d.primeFactors.powerset ×ˢ d.primeFactors.powerset).card := Finset.card_le_card hsub
    _ = 2 ^ d.primeFactors.card * 2 ^ d.primeFactors.card := by
        rw [Finset.card_product, Finset.card_powerset]
    _ = 4 ^ d.primeFactors.card := by
        rw [← mul_pow]; norm_num

/-- Grouping a double sum over cubicSieveLevelSet z D by d = prod(T₁ ∪ T₂). -/
lemma sum_pairs_union_le_sum_squarefree (z D : ℕ) (_hD : 1 ≤ D) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∑ T₁ ∈ cubicSieveLevelSet z D, ∑ T₂ ∈ cubicSieveLevelSet z D, f (∏ p ∈ T₁ ∪ T₂, p) ≤
      ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree, (4 : ℝ) ^ d.primeFactors.card * f d := by
  let S := (cubicSieveLevelSet z D) ×ˢ (cubicSieveLevelSet z D)
  let M := (Finset.Icc 1 (D ^ 2)).filter Squarefree
  have hmaps : ∀ P ∈ S, ∏ p ∈ P.1 ∪ P.2, p ∈ M := by
    intro ⟨T₁, T₂⟩ hP
    simp only [S, M, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hP ⊢
    have hU_prime : ∀ p ∈ T₁ ∪ T₂, p.Prime := fun p hp => by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₁ hP.1 hp1)).1
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₂ hP.2 hp2)).1
    exact ⟨⟨prod_primes_pos hU_prime, prod_union_le_sq hP.1 hP.2⟩,
      squarefree_prod_of_primes hU_prime⟩
  rw [← Finset.sum_product']
  have hfiber : ∑ P ∈ S, f (∏ p ∈ P.1 ∪ P.2, p) =
      ∑ d ∈ M, ∑ _P ∈ S.filter (fun P => ∏ p ∈ P.1 ∪ P.2, p = d), f d := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    refine Finset.sum_congr rfl (fun P hP => ?_)
    rw [(Finset.mem_filter.mp hP).2]
  rw [hfiber]
  refine Finset.sum_le_sum (fun d _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((S.filter (fun P => ∏ p ∈ P.1 ∪ P.2, p = d)).card : ℝ) ≤
      (4 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast card_pairs_union_prod_eq_le z D d
  exact mul_le_mul_of_nonneg_right hcard (hf d)

/-- **Concrete Selberg Upper Bound on coprimeBox N**:
    For any N >= 1, z, and D >= 1, the number of coprime pairs (a, b) in [1, N]^2 with
    a^3 + 2*b^3 having no prime factor <= z is bounded above by
      c_cop(1) * N^2 / cubicSelbergG z D
      + sum_{d <= D^2, sqf} 4^(omega(d)) * |#(coprimeCubicDivSet N d) - c_cop(1) * typeIDensity d * N^2|. -/
theorem selberg_upper_bound_cubic_box (N z D : ℕ) (hD : 1 ≤ D) :
    (((coprimeBox N).filter (fun ab =>
        ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) ≤
      coprimeLatticeDensity 1 * (N : ℝ) ^ 2 / cubicSelbergG z D +
      ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree,
        (4 : ℝ) ^ d.primeFactors.card *
          |((coprimeCubicDivSet N d).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| := by
  rw [coprimeBox_sift_eq_cubicSievePrimes N z]
  have hcard_eq : (((coprimeBox N).filter (fun ab =>
        ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) =
      ∑ _ab ∈ (coprimeBox N).filter (fun ab =>
        ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ) := by
    simp
  rw [hcard_eq]
  have hsel := selberg_upper_bound_sieve
    (I := coprimeBox N)
    (a := fun _ => (1 : ℝ))
    (ha := fun _ _ => zero_le_one)
    (P := cubicSievePrimes z)
    (divides := fun p ab => p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)
    (D := cubicSieveLevelSet z D)
    (hD_sub := cubicSieveLevelSet_sub)
    (hD_down := cubicSieveLevelSet_down)
    (hD_empty := empty_mem_cubicSieveLevelSet hD)
    (X := coprimeLatticeDensity 1 * (N : ℝ) ^ 2)
    (w := typeIDensity)
    (hw0 := fun p hp => (mem_cubicSievePrimes hp).2.2.2.1)
    (hw1 := fun p hp => (mem_cubicSievePrimes hp).2.2.2.2)
  dsimp only at hsel
  have hrem_eq : ∀ T₁ ∈ cubicSieveLevelSet z D, ∀ T₂ ∈ cubicSieveLevelSet z D,
      |(∑ _ab ∈ (coprimeBox N).filter (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) -
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * ∏ p ∈ T₁ ∪ T₂, typeIDensity p| =
      |((coprimeCubicDivSet N (∏ p ∈ T₁ ∪ T₂, p)).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity (∏ p ∈ T₁ ∪ T₂, p) * (N : ℝ) ^ 2| := by
    intro T₁ hT₁ T₂ hT₂
    have hU_prime : ∀ p ∈ T₁ ∪ T₂, p.Prime := fun p hp => by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₁ hT₁ hp1)).1
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₂ hT₂ hp2)).1
    have hfilt : (coprimeBox N).filter (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) =
        coprimeCubicDivSet N (∏ p ∈ T₁ ∪ T₂, p) := by
      ext ab
      simp only [coprimeCubicDivSet, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (prod_primes_dvd_iff hU_prime _).mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (prod_primes_dvd_iff hU_prime _).mp h2⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, ← typeIDensity_prod_of_primes hU_prime]
    congr 1; ring
  have hsum_rem : (∑ T₁ ∈ cubicSieveLevelSet z D, ∑ T₂ ∈ cubicSieveLevelSet z D,
      |(∑ _ab ∈ (coprimeBox N).filter (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) -
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * ∏ p ∈ T₁ ∪ T₂, typeIDensity p|) ≤
      ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree,
        (4 : ℝ) ^ d.primeFactors.card *
          |((coprimeCubicDivSet N d).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| := by
    have heq : (∑ T₁ ∈ cubicSieveLevelSet z D, ∑ T₂ ∈ cubicSieveLevelSet z D,
        |(∑ _ab ∈ (coprimeBox N).filter (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) -
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * ∏ p ∈ T₁ ∪ T₂, typeIDensity p|) =
        ∑ T₁ ∈ cubicSieveLevelSet z D, ∑ T₂ ∈ cubicSieveLevelSet z D,
          |((coprimeCubicDivSet N (∏ p ∈ T₁ ∪ T₂, p)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (∏ p ∈ T₁ ∪ T₂, p) * (N : ℝ) ^ 2| :=
      Finset.sum_congr rfl (fun T₁ hT₁ => Finset.sum_congr rfl (fun T₂ hT₂ => hrem_eq T₁ hT₁ T₂ hT₂))
    rw [heq]
    exact sum_pairs_union_le_sum_squarefree z D hD
      (fun d => |((coprimeCubicDivSet N d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|)
      (fun _ => abs_nonneg _)
  change (∑ _ab ∈ (coprimeBox N).filter (fun ab =>
        ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) ≤ _
  have hG_eq : (∑ U ∈ cubicSieveLevelSet z D, ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p))) =
      cubicSelbergG z D := rfl
  rw [hG_eq] at hsel
  linarith

/-- **Power-Saving Concrete Selberg Upper Bound on coprimeBox N**:
    For every 0 < delta < 1, there exist C > 0 and theta > 0 such that for all N >= 2,
    z : N, and D >= 1 with D^2 <= N^(2 - delta),
      #{(a, b) in coprimeBox N : all prime factors of a^3 + 2*b^3 exceed z}
        <= c_cop(1) * N^2 / cubicSelbergG z D + C * N^(2 - theta). -/
theorem selberg_upper_bound_cubic_box_power_saving {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N z D : ℕ), 2 ≤ N → 1 ≤ D →
      ((D ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (((coprimeBox N).filter (fun ab =>
          ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 / cubicSelbergG z D + C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C₁, θ₁, hC₁_pos, hθ₁_pos, htypeI⟩ :=
    sum_abs_coprimeCubicDivSet_sub_main_power_saving hδ0 hδ1
  let η : ℝ := θ₁ / 4
  have hη : 0 < η := by positivity
  obtain ⟨C₂, hC₂_pos, hfour⟩ := four_pow_primeFactors_card_le_rpow hη
  refine ⟨C₂ * C₁, θ₁ / 2, by positivity, by positivity, fun N z D hN hD hD2_le => ?_⟩
  have hsel := selberg_upper_bound_cubic_box N z D hD
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hD2_pos : 1 ≤ D ^ 2 := by nlinarith
  have hrem_bound :
      (∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree,
        (4 : ℝ) ^ d.primeFactors.card *
          |((coprimeCubicDivSet N d).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|) ≤
      C₂ * C₁ * (N : ℝ) ^ (2 - θ₁ / 2) := by
    calc (∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree,
            (4 : ℝ) ^ d.primeFactors.card *
              |((coprimeCubicDivSet N d).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|)
        ≤ ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree,
            (C₂ * (N : ℝ) ^ (2 * η)) *
              |((coprimeCubicDivSet N d).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          have hd_le_N2 : (d : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
            calc (d : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hd_mem.2
              _ ≤ (N : ℝ) ^ (2 - δ) := hD2_le
              _ ≤ (N : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          have h4_le : (4 : ℝ) ^ d.primeFactors.card ≤ C₂ * (N : ℝ) ^ (2 * η) := by
            calc (4 : ℝ) ^ d.primeFactors.card
                ≤ C₂ * (d : ℝ) ^ η := hfour d hd_mem.1
              _ ≤ C₂ * ((N : ℝ) ^ (2 : ℝ)) ^ η :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_N2 hη.le) hC₂_pos.le
              _ = C₂ * (N : ℝ) ^ (2 * η) := by
                  rw [← Real.rpow_mul hN_pos.le]
          exact mul_le_mul_of_nonneg_right h4_le (abs_nonneg _)
      _ = (C₂ * (N : ℝ) ^ (2 * η)) *
            ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter Squarefree,
              |((coprimeCubicDivSet N d).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| := (Finset.mul_sum _ _ _).symm
      _ ≤ (C₂ * (N : ℝ) ^ (2 * η)) * (C₁ * (N : ℝ) ^ (2 - θ₁)) :=
          mul_le_mul_of_nonneg_left (htypeI N (D ^ 2) hN hD2_pos hD2_le) (by positivity)
      _ = C₂ * C₁ * ((N : ℝ) ^ (2 * η) * (N : ℝ) ^ (2 - θ₁)) := by ring
      _ = C₂ * C₁ * (N : ℝ) ^ (2 - θ₁ / 2) := by
          rw [← Real.rpow_add hN_pos]
          congr 2; dsimp [η]; ring
  linarith

/-! ## Section 3: Explicit Lower Bounds on the Selberg Denominator cubicSelbergG -/

/-- Lower bound on cubicSelbergG z D by the sum of typeIDensity d over squarefree
    z-smooth integers d in [1, D]. -/
theorem cubicSelbergG_ge_sum_smooth (z D : ℕ) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ z),
        typeIDensity d ≤
      cubicSelbergG z D := by
  let M := (Finset.Icc 1 D).filter
    (fun d => Squarefree d ∧ (∀ p ∈ d.primeFactors, p ≤ z) ∧ 0 < typeIDensity d)
  have hM_eq : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ z),
        typeIDensity d = ∑ d ∈ M, typeIDensity d := by
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      simp only [M, Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
    · intro d hd
      simp only [M, Finset.mem_sdiff, Finset.mem_filter] at hd
      have hnot : ¬ 0 < typeIDensity d := fun hpos => hd.2 ⟨hd.1.1, hd.1.2.1, hd.1.2.2, hpos⟩
      exact le_antisymm (not_lt.mp hnot) (typeIDensity_nonneg d)
  rw [hM_eq]
  unfold cubicSelbergG
  -- Inject M into cubicSieveLevelSet z D via d |-> d.primeFactors.
  have hmaps : ∀ d ∈ M, d.primeFactors ∈ cubicSieveLevelSet z D := by
    intro d hd
    simp only [M, Finset.mem_filter, Finset.mem_Icc] at hd
    have hsub : d.primeFactors ⊆ cubicSievePrimes z := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le := hd.2.2.1 p hp
      have hp_pos : 0 < typeIDensity p := by
        by_contra hnot
        have hzero : typeIDensity p = 0 := le_antisymm (not_lt.mp hnot) (typeIDensity_nonneg p)
        have hprod_eq : d = ∏ q ∈ d.primeFactors, q :=
          (Nat.prod_primeFactors_of_squarefree hd.2.1).symm
        have hdens_eq : typeIDensity d = ∏ q ∈ d.primeFactors, typeIDensity q := by
          conv_lhs => rw [hprod_eq]
          exact typeIDensity_prod_of_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
        have hd_zero : typeIDensity d = 0 := by
          rw [hdens_eq]
          exact Finset.prod_eq_zero hp hzero
        linarith [hd.2.2.2]
      simp only [cubicSievePrimes, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp_prime.two_le, hp_le⟩, hp_prime⟩, hp_pos⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    rw [Nat.prod_primeFactors_of_squarefree hd.2.1]
    exact hd.1.2
  have hinj : Set.InjOn Nat.primeFactors (↑M) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hsq1 : Squarefree d₁ := (Finset.mem_filter.mp hd₁).2.1
    have hsq2 : Squarefree d₂ := (Finset.mem_filter.mp hd₂).2.1
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  calc ∑ d ∈ M, typeIDensity d
      ≤ ∑ d ∈ M, ∏ p ∈ d.primeFactors, (typeIDensity p / (1 - typeIDensity p)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
        have hprod_eq : d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsq).symm
        have hdens_eq : typeIDensity d = ∏ p ∈ d.primeFactors, typeIDensity p := by
          conv_lhs => rw [hprod_eq]
          exact typeIDensity_prod_of_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
        rw [hdens_eq]
        gcongr with p hp
        · intro q _
          exact typeIDensity_nonneg q
        · have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hlt1 : typeIDensity p < 1 := typeIDensity_prime_lt_one hp_prime
          have h1m_pos : 0 < 1 - typeIDensity p := sub_pos.mpr hlt1
          have h1m_le : 1 - typeIDensity p ≤ 1 := by linarith [typeIDensity_nonneg p]
          rw [le_div_iff₀ h1m_pos]
          nlinarith [typeIDensity_nonneg p]
    _ = ∑ U ∈ M.image Nat.primeFactors, ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p)) :=
        (Finset.sum_image (f := fun U => ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p))) hinj).symm
    _ ≤ ∑ U ∈ cubicSieveLevelSet z D, ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun U hU _ => ?_)
        · intro U hU
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hU
          exact hmaps d hd
        · refine Finset.prod_nonneg (fun p hp => ?_)
          have hmem := mem_cubicSievePrimes (cubicSieveLevelSet_sub U hU hp)
          exact div_nonneg hmem.2.2.2.1.le (sub_pos.mpr hmem.2.2.2.2).le

/-- When D <= z, cubicSelbergG z D >= sum_{d <= D, squarefree} typeIDensity d. -/
theorem cubicSelbergG_ge_sum_squarefree {z D : ℕ} (hDz : D ≤ z) :
    ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, typeIDensity d ≤ cubicSelbergG z D := by
  have heq : (Finset.Icc 1 D).filter Squarefree =
      (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ z) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsq⟩
      refine ⟨⟨h1, h2⟩, hsq, fun p hp => ?_⟩
      have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      exact le_trans (Nat.le_of_dvd (by omega) hdvd) (le_trans h2 hDz)
    · rintro ⟨h12, hsq, _⟩
      exact ⟨h12, hsq⟩
  rw [heq]
  exact cubicSelbergG_ge_sum_smooth z D

/-- Simple prime-sum lower bound: for z <= D and D >= 1,
    1 + sum_{p in [2, z], prime} typeIDensity p <= cubicSelbergG z D. -/
theorem cubicSelbergG_ge_one_add_sum_primes {z D : ℕ} (hD : 1 ≤ D) (hzD : z ≤ D) :
    1 + ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, typeIDensity p ≤ cubicSelbergG z D := by
  have hsub : insert 1 ((Finset.Icc 2 z).filter Nat.Prime) ⊆
      (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ z) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    rcases hd with rfl | ⟨⟨h2, hz⟩, hp⟩
    · exact ⟨⟨le_rfl, hD⟩, squarefree_one, by simp⟩
    · refine ⟨⟨by omega, le_trans hz hzD⟩, hp.squarefree, fun q hq => ?_⟩
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      subst hq; exact hz
  have h1_not_mem : (1 : ℕ) ∉ (Finset.Icc 2 z).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  calc 1 + ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, typeIDensity p
      = typeIDensity 1 + ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, typeIDensity p := by
        simp [typeIDensity, rhoCubic_one]
    _ = ∑ d ∈ insert 1 ((Finset.Icc 2 z).filter Nat.Prime), typeIDensity d :=
        (Finset.sum_insert h1_not_mem).symm
    _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ z),
          typeIDensity d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => typeIDensity_nonneg d)
    _ ≤ cubicSelbergG z D := cubicSelbergG_ge_sum_smooth z D

/-! ## Section 4: Fixed-Divisor Selberg Bound and Thin-Strip Prime-Factor Bound -/

/-- Sifting coprimeCubicDivSet N q by all primes p <= z coincides with sifting by
    cubicSievePrimes z. -/
lemma coprimeCubicDivSet_sift_eq_cubicSievePrimes (N q z : ℕ) :
    (coprimeCubicDivSet N q).filter (fun ab =>
      ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) =
    (coprimeCubicDivSet N q).filter (fun ab =>
      ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) := by
  ext ab
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hab, hall⟩
    exact ⟨hab, fun p hp => hall p (Finset.mem_filter.mp hp).1⟩
  · rintro ⟨hab, hall⟩
    refine ⟨hab, fun p hp => ?_⟩
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    by_cases hpos : 0 < typeIDensity p
    · exact hall p (Finset.mem_filter.mpr ⟨hp, hpos⟩)
    · have hzero : typeIDensity p = 0 :=
        le_antisymm (not_lt.mp hpos) (typeIDensity_nonneg p)
      have hab_cop : Nat.Coprime ab.1 ab.2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
      exact not_dvd_cubic_of_typeIDensity_eq_zero hp_prime hzero hab_cop

/-- **Fixed-Divisor Selberg Upper Bound on coprimeCubicDivSet N q**:
    For any squarefree q >= 1 coprime to all primes <= z (e.g. any prime q > z) and D >= 1,
      #{(a, b) in coprimeBox N : q | a^3 + 2*b^3 and all prime factors of a^3 + 2*b^3 exceed z}
        <= c_cop(1) * typeIDensity q * N^2 / cubicSelbergG z D
         + sum_{d <= D^2, sqf, gcd(d, q) = 1} 4^(omega(d))
             * |#(coprimeCubicDivSet N (q * d)) - c_cop(1) * typeIDensity (q * d) * N^2|. -/
theorem selberg_upper_bound_cubic_divSet (N q z D : ℕ) (hq_pos : 1 ≤ q)
    (hq_cop : ∀ p ∈ cubicSievePrimes z, ¬ p ∣ q) (hD : 1 ≤ D) :
    (((coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) ≤
      coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2 / cubicSelbergG z D +
      ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
        (4 : ℝ) ^ d.primeFactors.card *
          |((coprimeCubicDivSet N (q * d)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (q * d) * (N : ℝ) ^ 2| := by
  rw [coprimeCubicDivSet_sift_eq_cubicSievePrimes N q z]
  have hcard_eq : (((coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) =
      ∑ _ab ∈ (coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ) := by
    simp
  rw [hcard_eq]
  have hsel := selberg_upper_bound_sieve
    (I := coprimeCubicDivSet N q)
    (a := fun _ => (1 : ℝ))
    (ha := fun _ _ => zero_le_one)
    (P := cubicSievePrimes z)
    (divides := fun p ab => p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)
    (D := cubicSieveLevelSet z D)
    (hD_sub := cubicSieveLevelSet_sub)
    (hD_down := cubicSieveLevelSet_down)
    (hD_empty := empty_mem_cubicSieveLevelSet hD)
    (X := coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2)
    (w := typeIDensity)
    (hw0 := fun p hp => (mem_cubicSievePrimes hp).2.2.2.1)
    (hw1 := fun p hp => (mem_cubicSievePrimes hp).2.2.2.2)
  dsimp only at hsel
  have hU_cop : ∀ T₁ ∈ cubicSieveLevelSet z D, ∀ T₂ ∈ cubicSieveLevelSet z D,
      Nat.Coprime (∏ p ∈ T₁ ∪ T₂, p) q := by
    intro T₁ hT₁ T₂ hT₂
    refine Nat.Coprime.prod_left (fun p hp => ?_)
    have hp_mem : p ∈ cubicSievePrimes z := by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact cubicSieveLevelSet_sub T₁ hT₁ hp1
      · exact cubicSieveLevelSet_sub T₂ hT₂ hp2
    exact (mem_cubicSievePrimes hp_mem).1.coprime_iff_not_dvd.mpr (hq_cop p hp_mem)
  have hrem_eq : ∀ T₁ ∈ cubicSieveLevelSet z D, ∀ T₂ ∈ cubicSieveLevelSet z D,
      |(∑ _ab ∈ (coprimeCubicDivSet N q).filter
            (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) -
        coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2 * ∏ p ∈ T₁ ∪ T₂, typeIDensity p| =
      |((coprimeCubicDivSet N (q * ∏ p ∈ T₁ ∪ T₂, p)).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity (q * ∏ p ∈ T₁ ∪ T₂, p) * (N : ℝ) ^ 2| := by
    intro T₁ hT₁ T₂ hT₂
    have hU_prime : ∀ p ∈ T₁ ∪ T₂, p.Prime := fun p hp => by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₁ hT₁ hp1)).1
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₂ hT₂ hp2)).1
    have hcop := hU_cop T₁ hT₁ T₂ hT₂
    have hfilt : (coprimeCubicDivSet N q).filter
          (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) =
        coprimeCubicDivSet N (q * ∏ p ∈ T₁ ∪ T₂, p) := by
      ext ab
      simp only [coprimeCubicDivSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hab, hqd⟩, hall⟩
        refine ⟨hab, hcop.symm.mul_dvd_of_dvd_of_dvd hqd ((prod_primes_dvd_iff hU_prime _).mpr hall)⟩
      · rintro ⟨hab, hmul⟩
        exact ⟨⟨hab, dvd_of_mul_right_dvd hmul⟩,
          (prod_primes_dvd_iff hU_prime _).mp (dvd_of_mul_left_dvd hmul)⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      typeIDensity_mul_of_coprime (by omega) (prod_primes_pos hU_prime).ne' hcop.symm,
      typeIDensity_prod_of_primes hU_prime]
    congr 1; ring
  -- Group the double sum over d = prod(T₁ ∪ T₂) with Squarefree d ∧ Coprime d q.
  let S := (cubicSieveLevelSet z D) ×ˢ (cubicSieveLevelSet z D)
  let Mq := (Finset.Icc 1 (D ^ 2)).filter (fun d => Squarefree d ∧ Nat.Coprime d q)
  have hmaps : ∀ P ∈ S, ∏ p ∈ P.1 ∪ P.2, p ∈ Mq := by
    intro ⟨T₁, T₂⟩ hP
    simp only [S, Mq, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hP ⊢
    have hU_prime : ∀ p ∈ T₁ ∪ T₂, p.Prime := fun p hp => by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₁ hP.1 hp1)).1
      · exact (mem_cubicSievePrimes (cubicSieveLevelSet_sub T₂ hP.2 hp2)).1
    exact ⟨⟨prod_primes_pos hU_prime, prod_union_le_sq hP.1 hP.2⟩,
      squarefree_prod_of_primes hU_prime, hU_cop T₁ hP.1 T₂ hP.2⟩
  have hsum_rem : (∑ T₁ ∈ cubicSieveLevelSet z D, ∑ T₂ ∈ cubicSieveLevelSet z D,
      |(∑ _ab ∈ (coprimeCubicDivSet N q).filter
            (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) -
        coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2 * ∏ p ∈ T₁ ∪ T₂, typeIDensity p|) ≤
      ∑ d ∈ Mq, (4 : ℝ) ^ d.primeFactors.card *
        |((coprimeCubicDivSet N (q * d)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (q * d) * (N : ℝ) ^ 2| := by
    have heq : (∑ T₁ ∈ cubicSieveLevelSet z D, ∑ T₂ ∈ cubicSieveLevelSet z D,
        |(∑ _ab ∈ (coprimeCubicDivSet N q).filter
              (fun ab => ∀ p ∈ T₁ ∪ T₂, p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) -
          coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2 * ∏ p ∈ T₁ ∪ T₂, typeIDensity p|) =
        ∑ P ∈ S, |((coprimeCubicDivSet N (q * ∏ p ∈ P.1 ∪ P.2, p)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (q * ∏ p ∈ P.1 ∪ P.2, p) * (N : ℝ) ^ 2| := by
      dsimp only [S]
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl (fun T₁ hT₁ => Finset.sum_congr rfl (fun T₂ hT₂ => hrem_eq T₁ hT₁ T₂ hT₂))
    rw [heq]
    have hfiber : ∑ P ∈ S, |((coprimeCubicDivSet N (q * ∏ p ∈ P.1 ∪ P.2, p)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (q * ∏ p ∈ P.1 ∪ P.2, p) * (N : ℝ) ^ 2| =
        ∑ d ∈ Mq, ∑ _P ∈ S.filter (fun P => ∏ p ∈ P.1 ∪ P.2, p = d),
          |((coprimeCubicDivSet N (q * d)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (q * d) * (N : ℝ) ^ 2| := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun P hP => ?_))
      rw [(Finset.mem_filter.mp hP).2]
    rw [hfiber]
    refine Finset.sum_le_sum (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((S.filter (fun P => ∏ p ∈ P.1 ∪ P.2, p = d)).card : ℝ) ≤
        (4 : ℝ) ^ d.primeFactors.card := by
      exact_mod_cast card_pairs_union_prod_eq_le z D d
    exact mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
  change (∑ _ab ∈ (coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ cubicSievePrimes z, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3), (1 : ℝ)) ≤ _
  have hG_eq : (∑ U ∈ cubicSieveLevelSet z D, ∏ p ∈ U, (typeIDensity p / (1 - typeIDensity p))) =
      cubicSelbergG z D := rfl
  rw [hG_eq] at hsel
  linarith

/-- **Thin-Strip Prime-Factor Upper Bound (Harman-Buchstab Sieve Input)**:
    Counts coprime pairs (a, b) in [1, N]^2 whose cubic value a^3 + 2*b^3 has a prime factor
    q in [U₁, U₂] (with z < U₁) and no prime factor <= z.
    Bounded by the Selberg main term plus a single sum over squarefree m <= U₂ * D^2
    weighted by m.primeFactors.card * 4^(m.primeFactors.card). -/
theorem thin_strip_prime_factor_bound (N z U₁ U₂ D : ℕ) (hzU : z < U₁) (hD : 1 ≤ D) :
    (((coprimeBox N).filter (fun ab =>
        (∃ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, q ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) ∧
        (∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3))).card : ℝ) ≤
      (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 / cubicSelbergG z D) *
        (∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, typeIDensity q) +
      ∑ m ∈ (Finset.Icc 1 (U₂ * D ^ 2)).filter Squarefree,
        (m.primeFactors.card : ℝ) * (4 : ℝ) ^ m.primeFactors.card *
          |((coprimeCubicDivSet N m).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| := by
  let Qset := (Finset.Icc U₁ U₂).filter Nat.Prime
  -- Union bound over q in Qset.
  have hunion : (coprimeBox N).filter (fun ab =>
        (∃ q ∈ Qset, q ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) ∧
        (∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)) ⊆
      Qset.biUnion (fun q => (coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)) := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_biUnion, coprimeCubicDivSet] at hab ⊢
    obtain ⟨q, hq, hqd⟩ := hab.2.1
    exact ⟨q, hq, ⟨hab.1, hqd⟩, hab.2.2⟩
  have hcard_le : (((coprimeBox N).filter (fun ab =>
        (∃ q ∈ Qset, q ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3) ∧
        (∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3))).card : ℝ) ≤
      ∑ q ∈ Qset, (((coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hunion) (Finset.card_biUnion_le)
    exact_mod_cast hnat
  -- Apply selberg_upper_bound_cubic_divSet to each q in Qset.
  have hper_q : ∀ q ∈ Qset,
      (((coprimeCubicDivSet N q).filter (fun ab =>
        ∀ p ∈ (Finset.Icc 2 z).filter Nat.Prime, ¬ p ∣ ab.1 ^ 3 + 2 * ab.2 ^ 3)).card : ℝ) ≤
      coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2 / cubicSelbergG z D +
      ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
        (4 : ℝ) ^ d.primeFactors.card *
          |((coprimeCubicDivSet N (q * d)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (q * d) * (N : ℝ) ^ 2| := by
    intro q hq
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := hq_mem.2
    have hq_ge : U₁ ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
    refine selberg_upper_bound_cubic_divSet N q z D hq_prime.one_le ?_ hD
    intro p hp hdvd
    have hp_mem := mem_cubicSievePrimes hp
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_mem.1 hq_prime).mp hdvd
    omega
  have hsum_q := le_trans hcard_le (Finset.sum_le_sum hper_q)
  rw [Finset.sum_add_distrib] at hsum_q
  have hmain_eq : (∑ q ∈ Qset,
      coprimeLatticeDensity 1 * typeIDensity q * (N : ℝ) ^ 2 / cubicSelbergG z D) =
      (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 / cubicSelbergG z D) *
        ∑ q ∈ Qset, typeIDensity q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => by ring)
  rw [hmain_eq] at hsum_q
  -- Reindex the remainder double sum over m = q * d <= U₂ * D^2, squarefree.
  let Pset := (Qset ×ˢ (Finset.Icc 1 (D ^ 2)).filter Squarefree).filter (fun p => Nat.Coprime p.2 p.1)
  let Mset := (Finset.Icc 1 (U₂ * D ^ 2)).filter Squarefree
  have hrem_rew : (∑ q ∈ Qset,
        ∑ d ∈ (Finset.Icc 1 (D ^ 2)).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
          (4 : ℝ) ^ d.primeFactors.card *
            |((coprimeCubicDivSet N (q * d)).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity (q * d) * (N : ℝ) ^ 2|) =
      ∑ p ∈ Pset,
        (4 : ℝ) ^ p.2.primeFactors.card *
          |((coprimeCubicDivSet N (p.1 * p.2)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (p.1 * p.2) * (N : ℝ) ^ 2| := by
    symm
    dsimp only [Pset]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter]
    tauto
  have hmaps : ∀ p ∈ Pset, p.1 * p.2 ∈ Mset := by
    intro ⟨q, d⟩ hp
    simp only [Pset, Mset, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨Nat.mul_pos hp.1.1.2.pos hp.1.2.1.1, Nat.mul_le_mul hp.1.1.1.2 hp.1.2.1.2⟩, ?_⟩
    exact (Nat.squarefree_mul hp.2.symm).mpr ⟨hp.1.1.2.squarefree, hp.1.2.2⟩
  have hrem_bound :
      (∑ p ∈ Pset,
        (4 : ℝ) ^ p.2.primeFactors.card *
          |((coprimeCubicDivSet N (p.1 * p.2)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (p.1 * p.2) * (N : ℝ) ^ 2|) ≤
      ∑ m ∈ Mset,
        (m.primeFactors.card : ℝ) * (4 : ℝ) ^ m.primeFactors.card *
          |((coprimeCubicDivSet N m).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hterm_le : ∀ p ∈ Pset.filter (fun p => p.1 * p.2 = m),
        (4 : ℝ) ^ p.2.primeFactors.card *
          |((coprimeCubicDivSet N (p.1 * p.2)).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity (p.1 * p.2) * (N : ℝ) ^ 2| ≤
        (4 : ℝ) ^ m.primeFactors.card *
          |((coprimeCubicDivSet N m).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| := by
      intro ⟨q, d⟩ hp
      have hp_mem := Finset.mem_filter.mp hp
      have hmul : q * d = m := hp_mem.2
      rw [hmul]
      have hd_dvd : d ∣ m := hmul ▸ dvd_mul_left d q
      have hpf_sub : d.primeFactors ⊆ m.primeFactors :=
        Nat.primeFactors_mono hd_dvd (by omega)
      have hpow_le : (4 : ℝ) ^ d.primeFactors.card ≤ (4 : ℝ) ^ m.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hpf_sub)
      exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
    -- Fiber cardinality <= m.primeFactors.card via injection (q, d) |-> q in m.primeFactors.
    have hfiber_card : (Pset.filter (fun p => p.1 * p.2 = m)).card ≤ m.primeFactors.card := by
      have hinj : Set.InjOn Prod.fst ((Pset.filter (fun p => p.1 * p.2 = m) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨q₁, d₁⟩ h1 ⟨q₂, d₂⟩ h2 heq
        dsimp only at heq
        subst heq
        have h1m := Finset.mem_filter.mp h1
        have h2m := Finset.mem_filter.mp h2
        have hq_pos : 0 < q₁ := by
          have := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1m.1).1).1).2
          exact this.pos
        have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left hq_pos (h1m.2.trans h2m.2.symm)
        exact Prod.ext rfl hd_eq
      have himg_sub : (Pset.filter (fun p => p.1 * p.2 = m)).image Prod.fst ⊆ m.primeFactors := by
        intro q hq
        obtain ⟨⟨q', d⟩, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_mem := Finset.mem_filter.mp hp
        have hq_prime : q'.Prime :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp_mem.1).1).1).2
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hp_mem.2 ▸ dvd_mul_right q' d, by omega⟩
      calc (Pset.filter (fun p => p.1 * p.2 = m)).card
          = ((Pset.filter (fun p => p.1 * p.2 = m)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ m.primeFactors.card := Finset.card_le_card himg_sub
    calc ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = m),
          (4 : ℝ) ^ p.2.primeFactors.card *
            |((coprimeCubicDivSet N (p.1 * p.2)).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity (p.1 * p.2) * (N : ℝ) ^ 2|
        ≤ ∑ _p ∈ Pset.filter (fun p => p.1 * p.2 = m),
            (4 : ℝ) ^ m.primeFactors.card *
              |((coprimeCubicDivSet N m).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| :=
          Finset.sum_le_sum hterm_le
      _ = ((Pset.filter (fun p => p.1 * p.2 = m)).card : ℝ) *
            ((4 : ℝ) ^ m.primeFactors.card *
              |((coprimeCubicDivSet N m).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m.primeFactors.card : ℝ) *
            ((4 : ℝ) ^ m.primeFactors.card *
              |((coprimeCubicDivSet N m).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2|) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card) (by positivity)
      _ = (m.primeFactors.card : ℝ) * (4 : ℝ) ^ m.primeFactors.card *
            |((coprimeCubicDivSet N m).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| := by ring
  linarith [hrem_rew]

end

end HeathBrown2001
