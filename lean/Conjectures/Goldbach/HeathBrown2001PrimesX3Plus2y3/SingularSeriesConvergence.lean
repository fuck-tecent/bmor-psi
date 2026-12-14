import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.ComparisonSequence
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HeathBrownIdentity
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.PrimePairReduction

/-!
# Module 7B: Singular Series Euler Product Convergence & Heath-Brown Weighted Decomposition

Connects the comparison sequence (Module 7A), the singular series constant sigma0 (Module 3B),
the Heath-Brown identity (Module 5B), and the von Mangoldt reduction (Module 6).

Sections:
1. Local L-function inverse Euler factor Lchi3InvEulerFactor(p, sigma) and exact prime-by-prime
   factorization localFactor(p) = Lchi3InvEulerFactor(p, 1) * eulerCorrection(p).
2. Convergence of the finite Euler product prod_{p <= Y} eulerCorrection(p) -> exp(sum' log E_corr(p))
   and prod_{p <= Y} (1 - 1/p^2) -> coprimeLatticeDensity 1 (= 1 / zeta(2)).
3. Weighted arithmetic sums, cubicRepCount N, exact reindexing of vonMangoldtCubicSum N and
   coprimeCubicDivSet N d, and the Heath-Brown identity decomposition for any weight difference.
-/

namespace HeathBrown2001

open Finset ArithmeticFunction Filter Topology

/-! ## Section 1: Local Euler Factor Bridge to L(s, chi_3) and eulerCorrection -/

/-- Set of all primes p <= Y. -/
def primeSet (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter Nat.Prime

/-- Local inverse Euler factor of L(sigma, chi_3) at prime p >= 5 (and 1 otherwise). -/
noncomputable def Lchi3InvEulerFactor (p : ℕ) (σ : ℝ) : ℝ :=
  if p.Prime ∧ 5 ≤ p then
    if p % 3 = 2 then
      1 - 1 / (p : ℝ) ^ (2 * σ)
    else
      1 - aReal p / (p : ℝ) ^ σ + 1 / (p : ℝ) ^ (2 * σ)
  else
    1

/-- Exact prime-by-prime factorization at sigma = 1:
      localFactor p = Lchi3InvEulerFactor p 1 * eulerCorrection p
    for every prime p. -/
theorem localFactor_eq_Lchi3InvEulerFactor_mul_eulerCorrection {p : ℕ} (hp : p.Prime) :
    localFactor p = Lchi3InvEulerFactor p 1 * eulerCorrection p := by
  by_cases hp5 : 5 ≤ p
  · unfold Lchi3InvEulerFactor eulerCorrection
    simp only [hp, hp5, and_self, ↓reduceIte]
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpow2 : (p : ℝ) ^ (2 * (1 : ℝ)) = (p : ℝ) ^ 2 := by
      norm_num
    have hpow1 : (p : ℝ) ^ (1 : ℝ) = (p : ℝ) := Real.rpow_one _
    rw [hpow2, hpow1]
    by_cases hmod2 : p % 3 = 2
    · simp only [hmod2, ↓reduceIte]
      have hroot : cubicRootCount p = 1 := cubicRootCount_eq_one_of_mod_three_eq_two hp hmod2
      have hloc : localFactor p = 1 := by unfold localFactor; rw [hroot]; norm_num
      have hne : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
        have : 1 / (p : ℝ) ^ 2 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      rw [hloc, mul_inv_cancel₀ hne]
    · simp only [hmod2, ↓reduceIte]
      have hroot_eq : (cubicRootCount p : ℝ) = 1 + aReal p := by
        have h := cubicRootCount_eq_one_add_chi3NormCoeff hp hp5
        have hre := congrArg Complex.re h
        simp only [Complex.natCast_re, Complex.add_re, Complex.one_re] at hre
        exact hre
      have hloc_eq : localFactor p = 1 - aReal p / (p : ℝ) := by
        unfold localFactor
        rw [hroot_eq]
        ring
      have hle3 : (cubicRootCount p : ℝ) ≤ 3 := by exact_mod_cast cubicRootCount_le_three hp hp5
      have hloc_pos : (3 : ℝ) / 5 ≤ localFactor p := by
        unfold localFactor
        have : ((cubicRootCount p : ℝ) - 1) / (p : ℝ) ≤ 2 / 5 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
        linarith
      have hden_ne : localFactor p + 1 / (p : ℝ) ^ 2 ≠ 0 := by positivity
      have hfac_eq : 1 - aReal p / (p : ℝ) + 1 / (p : ℝ) ^ 2 = localFactor p + 1 / (p : ℝ) ^ 2 := by
        rw [hloc_eq]
      rw [hfac_eq, mul_div_cancel₀ _ hden_ne]
  · have hp_cases : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    have hnot : ¬ (p.Prime ∧ 5 ≤ p) := fun h => hp5 h.2
    unfold Lchi3InvEulerFactor eulerCorrection
    simp only [hnot, ↓reduceIte, mul_one]
    rcases hp_cases with rfl | rfl
    · exact localFactor_two
    · exact localFactor_three

/-- Finite Euler product bridge over primeSet Y:
      (prod_{p <= Y} (1 - 1/p^2)) * (prod_{p <= Y} compEulerFactor p)^(-1)
        = (prod_{p <= Y} Lchi3InvEulerFactor p 1) * (prod_{p <= Y} eulerCorrection p). -/
theorem prod_comparison_eq_Lchi3_mul_eulerCorrection (Y : ℕ) :
    (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) * (∏ p ∈ primeSet Y, compEulerFactor p)⁻¹ =
      (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) * (∏ p ∈ primeSet Y, eulerCorrection p) := by
  rw [prod_localFactor_eq_coprime_mul_inv_compEulerFactor (primeSet Y)
    (fun p hp => (Finset.mem_filter.mp hp).2), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  exact localFactor_eq_Lchi3InvEulerFactor_mul_eulerCorrection (Finset.mem_filter.mp hp).2

/-! ## Section 2: Convergence of Finite Euler Products -/

/-- The finite product prod_{p <= Y} eulerCorrection(p) converges to
    exp(sum'_p log(eulerCorrection p)) as Y -> infinity. -/
theorem tendsto_prod_eulerCorrection :
    Tendsto (fun Y : ℕ => ∏ p ∈ primeSet Y, eulerCorrection p)
      atTop (nhds (Real.exp (∑' p : ℕ, Real.log (eulerCorrection p)))) := by
  have hprod_eq : ∀ Y : ℕ,
      (∏ p ∈ primeSet Y, eulerCorrection p) =
        Real.exp (∑ p ∈ Finset.range (Y + 1), Real.log (eulerCorrection p)) := by
    intro Y
    rw [Real.exp_sum]
    have h1 : ∏ p ∈ Finset.range (Y + 1), Real.exp (Real.log (eulerCorrection p)) =
        ∏ p ∈ Finset.range (Y + 1), eulerCorrection p :=
      Finset.prod_congr rfl (fun p _ => Real.exp_log (eulerCorrection_pos p))
    rw [h1]
    have hsub : primeSet Y ⊆ Finset.range (Y + 1) := by
      intro p hp
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_range.mpr (by omega)
    exact Finset.prod_subset hsub (fun p hp hnot => by
      have hnp : ¬ (p.Prime ∧ 5 ≤ p) := by
        intro h
        apply hnot
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h.1.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)⟩, h.1⟩
      unfold eulerCorrection
      simp [hnp])
  simp_rw [hprod_eq]
  have hsum_tendsto : Tendsto (fun Y : ℕ => ∑ p ∈ Finset.range (Y + 1), Real.log (eulerCorrection p))
      atTop (nhds (∑' p : ℕ, Real.log (eulerCorrection p))) :=
    summable_log_eulerCorrection.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact (Real.continuous_exp.tendsto _).comp hsum_tendsto

/-- Exact divisor-sum expansion of prod_{p in P} (1 - 1/p^2) for any finite set P of primes:
      prod_{p in P} (1 - 1/p^2) = sum_{d | prod_{p in P} p} moebius(d) / d^2. -/
lemma prod_one_sub_inv_sq_eq_sum_divisors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)) =
      ∑ d ∈ (∏ p ∈ P, p).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set M := ∏ q ∈ s, q
    have hM_pos : 0 < M := Finset.prod_pos (fun q hq => (hs q hq).pos)
    have hM0 : M ≠ 0 := hM_pos.ne'
    have hpndvdM : ¬ p ∣ M := by
      intro hd
      have hmem : ∀ (u : Finset ℕ), p ∣ ∏ q ∈ u, q → ∃ q ∈ u, p ∣ q := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro h1
          simp only [Finset.prod_empty] at h1
          exact absurd (Nat.eq_one_of_dvd_one h1) hp.ne_one
        | insert a t hat iht =>
          intro h1
          rw [Finset.prod_insert hat] at h1
          rcases hp.dvd_mul.mp h1 with hpa | hpt
          · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
          · obtain ⟨q, hqt, hpq⟩ := iht hpt
            exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩
      obtain ⟨q, hqs, hpq⟩ := hmem s hd
      have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hqs)).mp hpq
      exact hps (hEq ▸ hqs)
    have hdiv_split : (p * M).divisors = M.divisors ∪ M.divisors.image (fun t => p * t) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hr, _⟩
        by_cases hpr : p ∣ r
        · rcases hpr with ⟨t, rfl⟩
          right
          exact ⟨t, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hr, hM0⟩, rfl⟩
        · left
          exact ⟨(hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left hr, hM0⟩
      · rintro (⟨hr, _⟩ | ⟨t, ⟨ht, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hr p, mul_ne_zero hp.ne_zero hM0⟩
        · exact ⟨mul_dvd_mul_left p ht, mul_ne_zero hp.ne_zero hM0⟩
    have hdiv_disj : Disjoint M.divisors (M.divisors.image (fun t => p * t)) := by
      rw [Finset.disjoint_left]
      intro r hrM hrImg
      rcases Finset.mem_image.mp hrImg with ⟨t, _, rfl⟩
      exact hpndvdM (dvd_trans (dvd_mul_right p t) (Nat.mem_divisors.mp hrM).1)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, ih hs]
    change (1 - 1 / (p : ℝ) ^ 2) *
        ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ (p * M).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2
    rw [hdiv_split, Finset.sum_union hdiv_disj,
      Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h)]
    have hsum2 : ∑ t ∈ M.divisors,
        ((ArithmeticFunction.moebius (p * t) : ℤ) : ℝ) / ((p * t : ℕ) : ℝ) ^ 2 =
        (-1 / (p : ℝ) ^ 2) *
          ∑ t ∈ M.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) / (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hcop_pt : Nat.Coprime p t :=
        hp.coprime_iff_not_dvd.mpr (fun h => hpndvdM (dvd_trans h (Nat.mem_divisors.mp ht).1))
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pt,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    rw [hsum2]
    ring

/-- The finite Euler product prod_{p <= Y} (1 - 1/p^2) converges to coprimeLatticeDensity 1 (= 1/zeta(2)). -/
theorem tendsto_prod_one_sub_inv_sq :
    Tendsto (fun Y : ℕ => ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2))
      atTop (nhds (coprimeLatticeDensity 1)) := by
  let f : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2
  have hcop_eq : coprimeLatticeDensity 1 = ∑' k : ℕ, f k := by
    unfold coprimeLatticeDensity
    refine tsum_congr (fun k => ?_)
    dsimp [f]
    split_ifs <;> simp
  have hf_sum : Summable f := by
    have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    refine Summable.of_norm_bounded hbase (fun k => ?_)
    rw [Real.norm_eq_abs]
    dsimp [f]
    split_ifs with hk
    · simp
    · rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hmob : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
        have h1 : |ArithmeticFunction.moebius k| ≤ 1 := by
          by_cases hsq : Squarefree k
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
        exact_mod_cast h1
      exact div_le_div_of_nonneg_right hmob (sq_nonneg _)
  -- Bound |prod_{p <= Y} (1 - 1/p^2) - coprimeLatticeDensity 1| <= 2 * sum_{k > Y} 1 / k^2.
  have htail_tendsto : Tendsto (fun Y : ℕ => (2 : ℝ) * ∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds 0) := by
    have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have heq : ∀ Y : ℕ, (∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2) =
        (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) - ∑ k ∈ Finset.range (Y + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro Y
      have hsplit := hbase.sum_add_tsum_nat_add (Y + 1)
      have hshift : (∑' k : ℕ, (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ 2) =
          ∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2 :=
        tsum_congr (fun k => by simp [Nat.add_assoc])
      linarith
    simp_rw [heq]
    have hsub : Tendsto (fun Y : ℕ => (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) -
        ∑ k ∈ Finset.range (Y + 1), (1 : ℝ) / (k : ℝ) ^ 2) atTop (nhds 0) := by
      have hlim := hbase.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hsub' := (tendsto_const_nhds (x := ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2)).sub hlim
      simpa using hsub'
    simpa using hsub.const_mul 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp htail_tendsto) ε hε
  refine ⟨Y₀, fun Y hY => ?_⟩
  rw [Real.dist_eq, hcop_eq]
  set Q := ∏ p ∈ primeSet Y, p
  have hQ_eq : (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) = ∑ d ∈ Q.divisors, f d := by
    rw [prod_one_sub_inv_sq_eq_sum_divisors (primeSet Y) (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : d ≠ 0 := by
      intro h; subst h; simp at hd
    simp [f, hd0]
  rw [hQ_eq]
  -- Split Q.divisors into d <= Y and d > Y.
  let D_lo := Q.divisors.filter (fun d => d ≤ Y)
  let D_hi := Q.divisors.filter (fun d => ¬ d ≤ Y)
  have hQ_split : ∑ d ∈ Q.divisors, f d = (∑ d ∈ D_lo, f d) + ∑ d ∈ D_hi, f d :=
    (Finset.sum_filter_add_sum_filter_not Q.divisors (fun d => d ≤ Y) f).symm
  -- Every squarefree d in [1, Y] is in D_lo, so sum_{d in D_lo} f d = sum_{d in range (Y+1)} f d!
  have hlo_eq : ∑ d ∈ D_lo, f d = ∑ d ∈ Finset.range (Y + 1), f d := by
    have hsub : D_lo ⊆ Finset.range (Y + 1) := by
      intro d hd
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hd).2; omega)
    refine Finset.sum_subset hsub (fun d hd hnot => ?_)
    by_cases hd0 : d = 0
    · simp [f, hd0]
    · by_cases hsq : Squarefree d
      · exfalso
        apply hnot
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)⟩
        · -- Every squarefree d <= Y divides Q = prod_{p <= Y} p.
          have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
          rw [← hprod_d]
          have hpf_sub : d.primeFactors ⊆ primeSet Y := by
            intro p hp
            have hpm := Nat.mem_primeFactors.mp hp
            have hple : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpm.2.1
            have hdle : d ≤ Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm.1.pos, le_trans hple hdle⟩, hpm.1⟩
          exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hpf_sub
        · exact (Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)).ne'
      · simp [f, hd0, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  -- Now difference is (sum_{d in D_hi} f d) - (sum'_{k} f (k + Y + 1)).
  have htsum_split : ∑' k : ℕ, f k = (∑ k ∈ Finset.range (Y + 1), f k) + ∑' k : ℕ, f (k + (Y + 1)) :=
    (hf_sum.sum_add_tsum_nat_add (Y + 1)).symm
  have hdiff : (∑ d ∈ Q.divisors, f d) - ∑' k : ℕ, f k =
      (∑ d ∈ D_hi, f d) - ∑' k : ℕ, f (k + (Y + 1)) := by
    rw [hQ_split, hlo_eq, htsum_split]; ring
  rw [hdiff]
  have hbase_shift : Summable (fun k : ℕ => (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2) := by
    have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    simpa [Nat.add_assoc] using (summable_nat_add_iff (Y + 1)).mpr hbase
  have hf_le : ∀ k : ℕ, |f k| ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by
    intro k
    dsimp [f]
    split_ifs with hk
    · simp
    · rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hmob : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
        have h1 : |ArithmeticFunction.moebius k| ≤ 1 := by
          by_cases hsq : Squarefree k
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
        exact_mod_cast h1
      exact div_le_div_of_nonneg_right hmob (sq_nonneg _)
  have hhi_bound : |∑ d ∈ D_hi, f d| ≤ ∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2 := by
    calc |∑ d ∈ D_hi, f d|
        ≤ ∑ d ∈ D_hi, |f d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D_hi, (1 : ℝ) / (d : ℝ) ^ 2 := Finset.sum_le_sum (fun d _ => hf_le d)
      _ = ∑ k ∈ D_hi.image (fun d => d - (Y + 1)), (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2 := by
          have hinj : Set.InjOn (fun d : ℕ => d - (Y + 1)) (D_hi : Set ℕ) := by
            intro a ha b hb hab
            have ha' : Y + 1 ≤ a := by
              have hnot : ¬ a ≤ Y := (Finset.mem_filter.mp ha).2
              omega
            have hb' : Y + 1 ≤ b := by
              have hnot : ¬ b ≤ Y := (Finset.mem_filter.mp hb).2
              omega
            dsimp only at hab
            omega
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl (fun d hd => ?_)
          have hd' : Y + 1 ≤ d := by
            have hnot : ¬ d ≤ Y := (Finset.mem_filter.mp hd).2
            omega
          have heq : d - (Y + 1) + Y + 1 = d := by omega
          rw [heq]
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2 :=
          hbase_shift.sum_le_tsum _ (fun _ _ => by positivity)
  have htail_bound : |∑' k : ℕ, f (k + (Y + 1))| ≤ ∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2 := by
    have hf_shift : Summable (fun k : ℕ => f (k + (Y + 1))) :=
      (summable_nat_add_iff (Y + 1)).mpr hf_sum
    calc |∑' k : ℕ, f (k + (Y + 1))|
        ≤ ∑' k : ℕ, |f (k + (Y + 1))| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_shift.norm
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + Y + 1 : ℕ) : ℝ) ^ 2 := by
          refine Summable.tsum_le_tsum (fun k => ?_) hf_shift.abs hbase_shift
          have h := hf_le (k + (Y + 1))
          simpa [Nat.add_assoc] using h
  have hY_lt := hY₀ Y hY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity)))] at hY_lt
  have htri : |(∑ d ∈ D_hi, f d) - ∑' k : ℕ, f (k + (Y + 1))| ≤
      |∑ d ∈ D_hi, f d| + |∑' k : ℕ, f (k + (Y + 1))| := abs_sub _ _
  linarith

/-! ## Section 3: Weighted Arithmetic Sums & Heath-Brown Identity Decomposition -/

/-- General weighted arithmetic sum over [1, X]. -/
def weightedSum (X : ℕ) (w f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, w n * f n

/-- Cubic representation count r_{cop}(N; n) = #{(a, b) in coprimeBox N : a^3 + 2*b^3 = n}. -/
noncomputable def cubicRepCount (N n : ℕ) : ℝ :=
  (((coprimeBox N).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℝ)

/-- Every pair (a, b) in coprimeBox N has 1 <= a^3 + 2*b^3 <= 3 * N^3. -/
lemma cubic_mem_Icc_of_mem_coprimeBox {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ coprimeBox N) :
    p.1 ^ 3 + 2 * p.2 ^ 3 ∈ Finset.Icc 1 (3 * N ^ 3) := by
  have hbox := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have ha := Finset.mem_Icc.mp hbox.1
  have hb := Finset.mem_Icc.mp hbox.2
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have := Nat.one_le_pow 3 p.1 ha.1; omega
  · have h1 : p.1 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left ha.2 3
    have h2 : p.2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hb.2 3
    omega

/-- Exact reindexing identity: for any function f : ℕ → ℝ,
      sum_{p in coprimeBox N} f (p.1^3 + 2*p.2^3) = weightedSum (3 * N^3) (cubicRepCount N) f. -/
theorem sum_coprimeBox_eq_weightedSum (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ coprimeBox N, f (p.1 ^ 3 + 2 * p.2 ^ 3)) =
      weightedSum (3 * N ^ 3) (cubicRepCount N) f := by
  unfold weightedSum cubicRepCount
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => cubic_mem_Icc_of_mem_coprimeBox hp)
    (fun p => f (p.1 ^ 3 + 2 * p.2 ^ 3))]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hcongr : ∑ p ∈ (coprimeBox N).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n),
      f (p.1 ^ 3 + 2 * p.2 ^ 3) =
      ∑ _p ∈ (coprimeBox N).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n), f n :=
    Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Exact reindexing of vonMangoldtCubicSum N as a weighted sum. -/
theorem vonMangoldtCubicSum_eq_weightedSum (N : ℕ) :
    vonMangoldtCubicSum N =
      weightedSum (3 * N ^ 3) (cubicRepCount N) (fun n => ArithmeticFunction.vonMangoldt n) :=
  sum_coprimeBox_eq_weightedSum N (fun n => ArithmeticFunction.vonMangoldt n)

/-- Exact reindexing of coprimeCubicDivSet N d as a Type I weighted sum. -/
theorem coprimeCubicDivSet_card_eq_weightedDivSum (N d : ℕ) :
    ((coprimeCubicDivSet N d).card : ℝ) =
      ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), cubicRepCount N n := by
  have h1 : ((coprimeCubicDivSet N d).card : ℝ) =
      ∑ p ∈ coprimeBox N, if d ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0 := by
    unfold coprimeCubicDivSet
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, sum_coprimeBox_eq_weightedSum N (fun n => if d ∣ n then (1 : ℝ) else 0)]
  unfold weightedSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hdn : d ∣ n <;> simp [hdn]

/-- Heath-Brown identity decomposition for any weighted von Mangoldt sum on [1, X] with X <= z^K. -/
theorem weightedSum_vonMangoldt_eq_heathBrown {K z X : ℕ} (hK : 1 ≤ K) (hX : X ≤ z ^ K)
    (w : ℕ → ℝ) :
    weightedSum X w (fun n => ArithmeticFunction.vonMangoldt n) =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          weightedSum X w (fun n => (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n) := by
  unfold weightedSum
  have hpt : ∀ n ∈ Finset.Icc 1 X,
      w n * ArithmeticFunction.vonMangoldt n =
        ∑ j ∈ Finset.Icc 1 K,
          ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
            (w n * (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n) := by
    intro n hn
    have hn_le : n ≤ z ^ K := le_trans (Finset.mem_Icc.mp hn).2 hX
    rw [heathBrown_identity hK hn_le, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]

/-- Difference-of-weights Heath-Brown decomposition:
    for any two weights w₁, w₂ on [1, X] with X <= z^K, their von Mangoldt difference
    decomposes linearly into the K Heath-Brown Dirichlet convolution terms. -/
theorem weightedSum_vonMangoldt_sub_eq_heathBrown {K z X : ℕ} (hK : 1 ≤ K) (hX : X ≤ z ^ K)
    (w₁ w₂ : ℕ → ℝ) :
    weightedSum X w₁ (fun n => ArithmeticFunction.vonMangoldt n) -
        weightedSum X w₂ (fun n => ArithmeticFunction.vonMangoldt n) =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          weightedSum X (fun n => w₁ n - w₂ n)
            (fun n => (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n) := by
  have hlin : weightedSum X w₁ (fun n => ArithmeticFunction.vonMangoldt n) -
      weightedSum X w₂ (fun n => ArithmeticFunction.vonMangoldt n) =
      weightedSum X (fun n => w₁ n - w₂ n) (fun n => ArithmeticFunction.vonMangoldt n) := by
    unfold weightedSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hlin]
  exact weightedSum_vonMangoldt_eq_heathBrown hK hX (fun n => w₁ n - w₂ n)

/-- Exact Type I swap for the j = 1 Heath-Brown term (logArith * truncMoebius z):
      weightedSum X w (logArith * truncMoebius z)
        = sum_{d=1}^z moebius(d) * sum_{n in [1, X], d | n} w(n) * log(n / d). -/
theorem weightedSum_logArith_mul_truncMoebius (X z : ℕ) (w : ℕ → ℝ) :
    weightedSum X w (fun n => (logArith * truncMoebius z) n) =
      ∑ d ∈ Finset.Icc 1 z,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
            w n * Real.log ((n / d : ℕ) : ℝ) := by
  unfold weightedSum
  have hpt : ∀ n ∈ Finset.Icc 1 X,
      w n * (logArith * truncMoebius z) n =
        ∑ d ∈ Finset.Icc 1 z,
          if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (w n * Real.log ((n / d : ℕ) : ℝ))
          else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [logArith_mul_truncMoebius_apply hn0, Finset.mul_sum]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 z).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ≤ z) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hdz⟩, hdn⟩
        exact ⟨⟨hdn, hn0⟩, hdz⟩
      · rintro ⟨⟨hdn, _⟩, hdz⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
        exact ⟨⟨hd1, hdz⟩, hdn⟩
    rw [hfilt]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_filter, ← Finset.mul_sum]

end HeathBrown2001
