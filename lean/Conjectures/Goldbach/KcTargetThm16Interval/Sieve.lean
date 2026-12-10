import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.KcTargetThm16Interval.Defs

/-!
Sieve bounds for Conjectures.Goldbach.KcTargetThm16Interval:
1. 1D rough upper sieve on dyadic intervals (Section 10.5).
2. Prime mean-square sparsity varsigma(c) under RH (Section 10.2).
3. 2D Goldbach-multiplier interval upper sieve (Proposition 8.5 / Section 10.4).
-/

namespace KcThm16.Sieve

open Finset Filter Topology
open scoped BigOperators ArithmeticFunction.Moebius

section RoughSieve

private noncomputable def invDensity : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (d : ℝ)⁻¹
  map_zero' := by simp

private lemma invDensity_isMultiplicative : invDensity.IsMultiplicative := by
  constructor
  · simp [invDensity]
  · intro a b _
    rcases eq_or_ne a 0 with rfl | ha
    · simp [invDensity]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [invDensity]
    simp only [invDensity, ArithmeticFunction.coe_mk, ite_eq_right (mul_ne_zero ha hb),
      ite_eq_right ha, ite_eq_right hb, Nat.cast_mul, mul_inv_rev]
    ring

private lemma invDensity_prime_pos {p : ℕ} (hp : p.Prime) : 0 < invDensity p := by
  simp only [invDensity, ArithmeticFunction.coe_mk, ite_eq_right hp.ne_zero]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  positivity

private lemma invDensity_prime_lt_one {p : ℕ} (hp : p.Prime) : invDensity p < 1 := by
  simp only [invDensity, ArithmeticFunction.coe_mk, ite_eq_right hp.ne_zero]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

private lemma smooth_inv_sum_le_euler (y d : ℕ)
    (hd : d ∈ (Finset.Icc 1 y).filter Squarefree) :
    (∑ k ∈ (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ d.primeFactors), (k : ℝ)⁻¹) ≤
      ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have hdI : d ∈ Finset.Icc 1 y := (Finset.mem_filter.mp hd).1
  have hdy : d ≤ y := (Finset.mem_Icc.mp hdI).2
  let f : ℕ → ℝ := fun n =>
    if n ≠ 0 ∧ n.primeFactors ⊆ d.primeFactors then (n : ℝ)⁻¹ else 0
  have hf : ∀ n, 0 ≤ f n := by
    intro n
    dsimp only [f]
    split_ifs <;> positivity
  have hf1 : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n _
    rcases eq_or_ne m 0 with rfl | hm
    · simp [f]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    by_cases h1 : m.primeFactors ⊆ d.primeFactors <;>
      by_cases h2 : n.primeFactors ⊆ d.primeFactors
    · simp only [f, Nat.primeFactors_mul hm hn, Finset.union_subset_iff,
        ite_eq_left (And.intro (mul_ne_zero hm hn) (And.intro h1 h2)),
        ite_eq_left (And.intro hm h1), ite_eq_left (And.intro hn h2),
        Nat.cast_mul, mul_inv_rev]
      ring
    · simp [f, hm, hn, mul_ne_zero hm hn, Nat.primeFactors_mul hm hn, h1, h2]
    · simp [f, hm, hn, mul_ne_zero hm hn, Nat.primeFactors_mul hm hn, h1, h2]
    · simp [f, hm, hn, mul_ne_zero hm hn, Nat.primeFactors_mul hm hn, h1, h2]
  have hf_pow_mem : ∀ {p : ℕ}, p.Prime → p ∈ d.primeFactors →
      ∀ j : ℕ, f (p ^ j) = ((p : ℝ)⁻¹) ^ j := by
    intro p hp hpm j
    have hpj : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
    have hsub : (p ^ j).primeFactors ⊆ d.primeFactors := by
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [Nat.primeFactors_pow p hj, hp.primeFactors]
        exact Finset.singleton_subset_iff.mpr hpm
    simp only [f, ite_eq_left (And.intro hpj hsub), Nat.cast_pow, inv_pow]
  have hf_pow_not_mem : ∀ {p : ℕ}, p.Prime → p ∉ d.primeFactors →
      ∀ j : ℕ, j ≠ 0 → f (p ^ j) = 0 := by
    intro p hp hpm j hj
    have hnot : ¬ (p ^ j).primeFactors ⊆ d.primeFactors := by
      rw [Nat.primeFactors_pow p hj, hp.primeFactors, Finset.singleton_subset_iff]
      exact hpm
    simp [f, hnot]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖) := by
    intro p hp
    by_cases hpm : p ∈ d.primeFactors
    · have heq : (fun j : ℕ => ‖f (p ^ j)‖) = fun j : ℕ => ((p : ℝ)⁻¹) ^ j := by
        funext j
        rw [hf_pow_mem hp hpm j, Real.norm_of_nonneg (by positivity)]
      rw [heq]
      exact summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    · refine summable_of_ne_finset_zero (s := {0}) ?_
      intro j hj
      have hj0 : j ≠ 0 := by simpa using hj
      rw [hf_pow_not_mem hp hpm j hj0, norm_zero]
  let S := (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ d.primeFactors)
  have hsm : ∀ k ∈ S, k ∈ (y + 1).smoothNumbers := by
    intro k hk
    have hkI := (Finset.mem_filter.mp hk).1
    exact Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp hkI).1
      (by have := (Finset.mem_Icc.mp hkI).2; omega)
  have hE := OAI.Problem337.smooth_sum_le_euler_product f hf hf1 hmul hsum (y + 1) S hsm
  have hLHS : (∑ k ∈ S, (k : ℝ)⁻¹) = ∑ k ∈ S, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkI, hsub⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hkI).1; omega
    simp [f, hk0, hsub]
  have hsub_primes : d.primeFactors ⊆ (y + 1).primesBelow := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hdpos : 0 < d := (Finset.mem_Icc.mp hdI).1
    have hple : p ≤ y := (Nat.le_of_dvd hdpos hpd).trans hdy
    exact Nat.mem_primesBelow.mpr ⟨by omega, hpP⟩
  have hRHS : (∏ p ∈ (y + 1).primesBelow, ∑' j : ℕ, f (p ^ j)) =
      ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hpt : ∀ p ∈ (y + 1).primesBelow,
        (∑' j : ℕ, f (p ^ j)) = if p ∈ d.primeFactors then (1 - (p : ℝ)⁻¹)⁻¹ else 1 := by
      intro p hp
      have hpP := Nat.prime_of_mem_primesBelow hp
      by_cases hpm : p ∈ d.primeFactors
      · rw [ite_eq_left hpm]
        have heq : (fun j : ℕ => f (p ^ j)) = fun j : ℕ => ((p : ℝ)⁻¹) ^ j :=
          funext (hf_pow_mem hpP hpm)
        rw [heq]
        exact tsum_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hpP.one_lt))
      · rw [ite_eq_right hpm, tsum_eq_single 0]
        · simpa using hf1
        · intro j hj
          exact hf_pow_not_mem hpP hpm j hj
    rw [Finset.prod_congr rfl hpt, ← Finset.prod_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub_primes h, h⟩⟩
  rw [hLHS, ← hRHS]
  exact hE

private noncomputable def roughSieve (M y : ℕ) : BoundingSieve :=
  OAI.Problem337.PrimePairSieve.imageSieve (Finset.Ioc M (2 * M)) id
    (primorial y) (squarefree_primorial y) invDensity invDensity_isMultiplicative
    (fun _ hp _ => invDensity_prime_pos hp)
    (fun _ hp _ => invDensity_prime_lt_one hp)

private lemma normalizer_roughSieve_ge_log (M y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y := by
  classical
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hmaps : ∀ n ∈ Finset.Icc 1 y, rad n ∈ (Finset.Icc 1 y).filter Squarefree := by
    intro n hn
    obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
    have hrad_pos : 0 < rad n :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_le : rad n ≤ y := (Nat.le_of_dvd (by omega) hrad_dvd).trans hny
    have hpf_sub : n.primeFactors ⊆ y.primesLE := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) hpd).trans hny, hpP⟩
    have hrad_dvd_P : rad n ∣ primorial y :=
      Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩,
        (squarefree_primorial y).squarefree_of_dvd hrad_dvd_P⟩
  have hfiber : ∀ d ∈ (Finset.Icc 1 y).filter Squarefree,
      (∑ n ∈ (Finset.Icc 1 y).filter (fun n => rad n = d), (n : ℝ)⁻¹) ≤
        (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro d hd
    have hdI := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hdpos : 0 < d := by omega
    let F := (Finset.Icc 1 y).filter (fun n => rad n = d)
    let S := (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ d.primeFactors)
    have hF_eq : (∑ n ∈ F, (n : ℝ)⁻¹) =
        (d : ℝ)⁻¹ * ∑ n ∈ F, ((n / d : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hrad_eq : rad n = d := (Finset.mem_filter.mp hn).2
      have hdvd : d ∣ n := hrad_eq ▸ Nat.prod_primeFactors_dvd n
      have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      conv_lhs => rw [← hmul_eq]
      rw [Nat.cast_mul, mul_inv]
    have hdiv_maps : ∀ n ∈ F, n / d ∈ S := by
      intro n hn
      obtain ⟨hnI, hrad_eq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hnI
      have hn0 : n ≠ 0 := by omega
      have hdvd : d ∣ n := hrad_eq ▸ Nat.prod_primeFactors_dvd n
      have hk1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      have hky : n / d ≤ y := (Nat.div_le_self n d).trans hny
      have hpf : (n / d).primeFactors ⊆ d.primeFactors := by
        have h1 : (n / d).primeFactors ⊆ n.primeFactors :=
          Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hn0
        have h2 : d.primeFactors = n.primeFactors := by
          rw [← hrad_eq]
          exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
        rwa [h2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hky⟩, hpf⟩
    have hdiv_inj : Set.InjOn (fun n => n / d) (F : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have h1 : d ∣ n₁ := (Finset.mem_filter.mp hn₁).2 ▸ Nat.prod_primeFactors_dvd n₁
      have h2 : d ∣ n₂ := (Finset.mem_filter.mp hn₂).2 ▸ Nat.prod_primeFactors_dvd n₂
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have hsum_le : (∑ n ∈ F, ((n / d : ℕ) : ℝ)⁻¹) ≤ ∑ k ∈ S, (k : ℝ)⁻¹ := by
      have h1 : (∑ n ∈ F, ((n / d : ℕ) : ℝ)⁻¹) = ∑ k ∈ F.image (fun n => n / d), (k : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hdiv_inj).symm
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        exact hdiv_maps n hn
      · intro k _ _
        positivity
    calc
      (∑ n ∈ F, (n : ℝ)⁻¹) = (d : ℝ)⁻¹ * ∑ n ∈ F, ((n / d : ℕ) : ℝ)⁻¹ := hF_eq
      _ ≤ (d : ℝ)⁻¹ * ∑ k ∈ S, (k : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left (smooth_inv_sum_le_euler y d hd) (by positivity)
  have hnorm_eq : OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y =
      ∑ d ∈ (Finset.Icc 1 y).filter Squarefree,
        (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    unfold OAI.Problem337.SelbergOptimal.normalizer
    rw [← Finset.sum_filter]
    have hsets : (primorial y).divisors.filter (fun d => d ≤ y) =
        (Finset.Icc 1 y).filter Squarefree := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, hdy⟩
        exact ⟨⟨Nat.pos_of_mem_divisors hd, hdy⟩,
          (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)⟩
      · rintro ⟨⟨hdpos, hdy⟩, hsq⟩
        exact ⟨Nat.mem_divisors.mpr
          ⟨hsq.dvd_primorial.trans (primorial_dvd_primorial hdy),
            primorial_ne_zero y⟩, hdy⟩
    change (∑ d ∈ (primorial y).divisors.filter (fun d => d ≤ y),
      (roughSieve M y).selbergTerms d) = _
    rw [hsets]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
    rw [BoundingSieve.selbergTerms_apply]
    change invDensity d * (∏ p ∈ d.primeFactors, (1 - invDensity p)⁻¹) = _
    simp only [invDensity, ArithmeticFunction.coe_mk, ite_eq_right hd0]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp [hp0]
  calc
    Real.log ((y : ℝ) + 1) ≤ (harmonic y : ℝ) := by simpa using log_add_one_le_harmonic y
    _ = ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ = ∑ d ∈ (Finset.Icc 1 y).filter Squarefree,
          ∑ n ∈ (Finset.Icc 1 y).filter (fun n => rad n = d), (n : ℝ)⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun n => (n : ℝ)⁻¹)).symm
    _ ≤ ∑ d ∈ (Finset.Icc 1 y).filter Squarefree,
          (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
      Finset.sum_le_sum hfiber
    _ = OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y := hnorm_eq.symm

private lemma abs_optimalWeight_le_one (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z) :
    |OAI.Problem337.SelbergOptimal.optimalWeight s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes
  · rw [OAI.Problem337.SelbergOptimal.optimalWeight_formula s z d hd]
    convert OAI.Problem337.SelbergOptimal.abs_normalized_complement_le_one s hz hd using 1
    unfold OAI.Problem337.SelbergOptimal.complementNormalizer
    congr 1
    ring
  · simp [OAI.Problem337.SelbergOptimal.optimalWeight, hd]

private lemma errSum_roughSieve_le (M y : ℕ) (hy : 1 ≤ y) :
    (roughSieve M y).errSum
      (BoundingSieve.lambdaSquared
        (OAI.Problem337.SelbergOptimal.optimalWeight (roughSieve M y) y)) ≤ (y : ℝ) ^ 2 := by
  classical
  have hrem1 : ∀ d ∈ (primorial y).divisors, |(roughSieve M y).rem d| ≤ 1 := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    let : NeZero d := ⟨hd0⟩
    unfold roughSieve
    rw [OAI.Problem337.PrimePairSieve.imageSieve_rem]
    have hI : Finset.Ioc M (2 * M) = Finset.Ico (M + 1) ((M + 1) + M) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    have hcard : (Finset.Ioc M (2 * M)).card = M := by
      rw [Nat.card_Ioc]
      omega
    have hfilt : (Finset.Ioc M (2 * M)).filter (fun n => d ∣ id n) =
        (Finset.Ico (M + 1) ((M + 1) + M)).filter (fun n : ℕ => (n : ZMod d) = 0) := by
      rw [hI]
      apply Finset.filter_congr
      intro n _
      exact (ZMod.natCast_eq_zero_iff n d).symm
    have hzero : (Finset.univ.filter (fun x : ZMod d => x = 0)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod d => x = 0) = ({0} : Finset (ZMod d)) := by
        ext x
        simp
      rw [this, Finset.card_singleton]
    have hdisc := OAI.Problem337.zmod_predicate_Ico_discrepancy d
      (fun x : ZMod d => x = 0) (M + 1) M
    rw [hzero, Nat.cast_one, mul_one] at hdisc
    rw [hfilt, hcard]
    have hnu : invDensity d * (M : ℝ) = (M : ℝ) / (d : ℝ) := by
      simp [invDensity, hd0, div_eq_inv_mul]
    rw [hnu]
    exact hdisc
  have hrem_lcm : ∀ a ∈ (roughSieve M y).prodPrimes.divisors,
      ∀ b ∈ (roughSieve M y).prodPrimes.divisors,
        |(roughSieve M y).rem (Nat.lcm a b)| ≤ (1 : ℝ) * 1 := by
    intro a ha b hb
    rw [mul_one]
    exact hrem1 (Nat.lcm a b) (Nat.mem_divisors.mpr
      ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
        primorial_ne_zero y⟩)
  have herr := OAI.Problem337.SelbergError.errSum_lambdaSquared_le_sq (roughSieve M y)
    (OAI.Problem337.SelbergOptimal.optimalWeight (roughSieve M y) y) (fun _ => (1 : ℝ)) hrem_lcm
  have hsum : (∑ d ∈ (roughSieve M y).prodPrimes.divisors,
      |OAI.Problem337.SelbergOptimal.optimalWeight (roughSieve M y) y d| * 1) ≤ (y : ℝ) := by
    calc
      (∑ d ∈ (roughSieve M y).prodPrimes.divisors,
          |OAI.Problem337.SelbergOptimal.optimalWeight (roughSieve M y) y d| * 1)
          ≤ ∑ d ∈ (roughSieve M y).prodPrimes.divisors, if d ≤ y then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro d _
        rw [mul_one]
        by_cases hdy : d ≤ y
        · rw [ite_eq_left hdy]
          exact abs_optimalWeight_le_one (roughSieve M y) hy
        · rw [ite_eq_right hdy,
            OAI.Problem337.SelbergOptimal.optimalWeight_eq_zero_of_lt _ (lt_of_not_ge hdy),
            abs_zero]
      _ = (((roughSieve M y).prodPrimes.divisors.filter (fun d => d ≤ y)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Icc 1 y).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun d hd => by
          obtain ⟨hdP, hdy⟩ := Finset.mem_filter.mp hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdy⟩)
      _ = (y : ℝ) := by simp
  calc
    (roughSieve M y).errSum _
        ≤ (∑ d ∈ (roughSieve M y).prodPrimes.divisors,
            |OAI.Problem337.SelbergOptimal.optimalWeight (roughSieve M y) y d| * 1) ^ 2 := herr
    _ ≤ (y : ℝ) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum 2

theorem rough_interval_card_le :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ (M : ℕ) (z : ℝ), 2 ≤ z → z ^ 2 ≤ (M : ℝ) →
      (((Finset.Ioc M (2 * M)).filter (fun m : ℕ => m = 1 ∨ z < (m.minFac : ℝ))).card : ℝ) ≤
        C_r * (M : ℝ) / Real.log z := by
  refine ⟨3, by norm_num, ?_⟩
  intro M z hz hzM
  have hz0 : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by nlinarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  let y : ℕ := ⌊Real.sqrt z⌋₊
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt z := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy1 : 1 ≤ y := Nat.le_floor hsqrt1
  have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt z := Nat.floor_le (Real.sqrt_nonneg z)
  have hsqrt_le_z : Real.sqrt z ≤ z := by
    rw [Real.sqrt_le_left hz0.le]
    nlinarith
  have hy_le_z : (y : ℝ) ≤ z := hy_le_sqrt.trans hsqrt_le_z
  have hsubset : (Finset.Ioc M (2 * M)).filter (fun m : ℕ => m = 1 ∨ z < (m.minFac : ℝ)) ⊆
      (Finset.Ioc M (2 * M)).filter (fun m : ℕ => (primorial y).Coprime m) := by
    intro m hm
    obtain ⟨hmI, hrough⟩ := Finset.mem_filter.mp hm
    obtain ⟨hMm, _⟩ := Finset.mem_Ioc.mp hmI
    have hm_ne1 : m ≠ 1 := by omega
    have hmin : z < (m.minFac : ℝ) := hrough.resolve_left hm_ne1
    refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd (primorial y) m).minFac
    have hpP : p.Prime := Nat.minFac_prime hne
    have hpdvd_gcd : p ∣ Nat.gcd (primorial y) m := Nat.minFac_dvd _
    have hpdvd_P : p ∣ primorial y := hpdvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hpdvd_m : p ∣ m := hpdvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hpy : p ≤ y := by
      have hmem : p ∈ (primorial y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, hpdvd_P, primorial_ne_zero y⟩
      rw [primeFactors_primorial] at hmem
      exact (Nat.mem_primesLE.mp hmem).1
    have hmin_le : m.minFac ≤ p := Nat.minFac_le_of_dvd hpP.two_le hpdvd_m
    have hmin_le_r : (m.minFac : ℝ) ≤ (y : ℝ) := by exact_mod_cast hmin_le.trans hpy
    linarith
  have hs := OAI.Problem337.SelbergOptimal.siftedSum_le (roughSieve M y) hy1
  have hsifted : (roughSieve M y).siftedSum =
      (((Finset.Ioc M (2 * M)).filter (fun m : ℕ => (primorial y).Coprime m)).card : ℝ) :=
    OAI.Problem337.PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : (roughSieve M y).totalMass = (M : ℝ) := by
    change ((Finset.Ioc M (2 * M)).card : ℝ) = (M : ℝ)
    rw [Nat.card_Ioc]
    have : 2 * M - M = M := by omega
    rw [this]
  have hnorm_lb : Real.log z / 2 ≤
      OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y := by
    have hsqrt_lt : Real.sqrt z < (y : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt z)
    have hlog_sqrt : Real.log (Real.sqrt z) = Real.log z / 2 := Real.log_sqrt hz0.le
    calc
      Real.log z / 2 = Real.log (Real.sqrt z) := hlog_sqrt.symm
      _ ≤ Real.log ((y : ℝ) + 1) :=
        Real.log_le_log (Real.sqrt_pos.mpr hz0) hsqrt_lt.le
      _ ≤ OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y :=
        normalizer_roughSieve_ge_log M y
  have hmain_le : (M : ℝ) / OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y ≤
      2 * (M : ℝ) / Real.log z := by
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg M)
      (by positivity : 0 < Real.log z / 2) hnorm_lb
    calc
      (M : ℝ) / OAI.Problem337.SelbergOptimal.normalizer (roughSieve M y) y
          ≤ (M : ℝ) / (Real.log z / 2) := hdiv
      _ = 2 * (M : ℝ) / Real.log z := by ring
  have herr_le : (y : ℝ) ^ 2 ≤ (M : ℝ) / Real.log z := by
    have hy2_le_z : (y : ℝ) ^ 2 ≤ z := by
      calc
        (y : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le_sqrt 2
        _ = z := Real.sq_sqrt hz0.le
    have hlogz_le_z : Real.log z ≤ z := by
      linarith [Real.log_le_sub_one_of_pos hz0]
    rw [le_div_iff₀ hlogz_pos]
    calc
      (y : ℝ) ^ 2 * Real.log z ≤ z * z :=
        mul_le_mul hy2_le_z hlogz_le_z hlogz_pos.le hz0.le
      _ = z ^ 2 := (sq z).symm
      _ ≤ (M : ℝ) := hzM
  have hcard_le :
      (((Finset.Ioc M (2 * M)).filter (fun m : ℕ => m = 1 ∨ z < (m.minFac : ℝ))).card : ℝ) ≤
        (((Finset.Ioc M (2 * M)).filter (fun m : ℕ => (primorial y).Coprime m)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have herr2 := errSum_roughSieve_le M y hy1
  rw [hsifted, hmass] at hs
  have h3 : 2 * (M : ℝ) / Real.log z + (M : ℝ) / Real.log z = 3 * (M : ℝ) / Real.log z := by ring
  linarith

end RoughSieve

section PrimeSparsity

theorem varsigma_primes_le (hRH : KcThm16.RHHyp) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) → (∀ q, ¬ q.Prime → c q = 0) →
        KcThm16.varsigma N c ≤ 2 * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 10)
  have h2 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h1' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  have h2' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2
  have hcomb : ∀ᶠ Q : ℕ in atTop,
      74 ≤ Q ∧
      (Real.log (Q : ℝ)) ^ 2 ≤ (1 / 10 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) ∧
      Real.log (Q : ℝ) ≤ (1 / 4 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [eventually_ge_atTop 74, h1', h2'] with Q hQ74 hQ1 hQ2
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hQge1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQge1
    refine ⟨hQ74, ?_, ?_⟩
    · simpa only [Real.norm_eq_abs, Real.rpow_ofNat,
        abs_of_nonneg (sq_nonneg (Real.log (Q : ℝ))),
        abs_of_nonneg (Real.rpow_nonneg hQpos.le _)] using hQ1
    · simpa only [Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg hlogQ_nn,
        abs_of_nonneg (Real.rpow_nonneg hQpos.le _)] using hQ2
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hcomb
  refine ⟨max 16 (Q₀ ^ 2), le_max_left _ _, ?_⟩
  intro N hN c hc1 hc0
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNQ0 : Q₀ ^ 2 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  unfold KcThm16.varsigma
  have hne : {x : ℝ | ∃ Q : ℕ, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q : ℝ) ∧ Q ≤ N ∧
      x = Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2)}.Nonempty := by
    refine ⟨Real.sqrt ((1 / (N : ℝ)) * ∑ q ∈ Finset.Icc 1 N, ‖c q‖ ^ 2), N, ?_, le_rfl, rfl⟩
    calc
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  apply csSup_le hne
  rintro x ⟨Q, hQlb, _, rfl⟩
  have hQ0_le : Q₀ ≤ Q := by
    have h1 : (Q₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : ((Q₀ : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hNQ0
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (Nat.cast_nonneg Q₀) hNpos.le).mpr hsq
    exact_mod_cast h1.trans hQlb
  obtain ⟨hQ74, hQlog2, hQlog1⟩ := hQ₀ Q hQ0_le
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQge1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogN_le_2logQ : Real.log (N : ℝ) ≤ 2 * Real.log (Q : ℝ) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hQlb
    rw [Real.log_rpow hNpos] at hlog
    linarith
  have htheta_le :
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, Real.log (p : ℝ)) ≤ (11 / 10 : ℝ) * (Q : ℝ) := by
    have h73 : (73.2 : ℝ) ≤ (Q : ℝ) := by
      have : (74 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ74
      linarith
    have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi hRH (Q : ℝ) h73
    have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta (Q : ℝ) (by linarith)).1
    dsimp only at hdiff
    rw [Nat.floor_natCast] at hpsi hdiff
    have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt_err : Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ)) ^ 2 / (8 * Real.pi) ≤
        (1 / 10 : ℝ) * (Q : ℝ) := by
      have hdiv_le : Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ)) ^ 2 / (8 * Real.pi) ≤
          Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ)) ^ 2 :=
        div_le_self (by positivity) hpi
      have hmul_le : Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ)) ^ 2 ≤
          Real.sqrt (Q : ℝ) * ((1 / 10 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hQlog2 (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) = (Q : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hQpos.le]
      linarith [hdiv_le, hmul_le, show Real.sqrt (Q : ℝ) * ((1 / 10 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2)) =
        (1 / 10 : ℝ) * (Q : ℝ) by linarith [hsq, show Real.sqrt (Q : ℝ) * ((1 / 10 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2)) =
        (1 / 10 : ℝ) * (Real.sqrt (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2)) by ring]]
    have hpsi_le : (∑ n ∈ Finset.Icc 1 Q, ArithmeticFunction.vonMangoldt n) ≤
        (Q : ℝ) + Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ)) ^ 2 / (8 * Real.pi) := by
      linarith [(abs_le.mp hpsi).2]
    linarith
  let T : ℕ := ⌊(Q : ℝ) ^ ((3 : ℝ) / 4)⌋₊
  let Pset := (Finset.Icc 1 Q).filter Nat.Prime
  let Plow := Pset.filter (fun p => p ≤ T)
  let Phigh := Pset.filter (fun p => ¬ p ≤ T)
  have hcard_split : Pset.card = Plow.card + Phigh.card := by
    have hunion : Plow ∪ Phigh = Pset := by
      ext p
      simp only [Plow, Phigh, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint Plow Phigh := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlow_card : (Plow.card : ℝ) ≤ (1 / 2 : ℝ) * (Q : ℝ) / Real.log (N : ℝ) := by
    have hsub : Plow ⊆ Finset.Icc 1 T := by
      intro p hp
      obtain ⟨hpP, hpT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1, hpT⟩
    have hc1 : (Plow.card : ℝ) ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) := by
      calc
        (Plow.card : ℝ) ≤ ((Finset.Icc 1 T).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (T : ℝ) := by simp
        _ ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) := Nat.floor_le (Real.rpow_nonneg hQpos.le _)
    rw [le_div_iff₀ hlogN_pos]
    have hmul : (Q : ℝ) ^ ((3 : ℝ) / 4) * (Q : ℝ) ^ ((1 : ℝ) / 4) = (Q : ℝ) := by
      rw [← Real.rpow_add hQpos]
      norm_num
    calc
      (Plow.card : ℝ) * Real.log (N : ℝ)
          ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) * (2 * Real.log (Q : ℝ)) :=
        mul_le_mul hc1 hlogN_le_2logQ hlogN_pos.le (Real.rpow_nonneg hQpos.le _)
      _ ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) * (2 * ((1 / 4 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hQpos.le _)
      _ = (1 / 2 : ℝ) * ((Q : ℝ) ^ ((3 : ℝ) / 4) * (Q : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = (1 / 2 : ℝ) * (Q : ℝ) := by rw [hmul]
  have hhigh_card : (Phigh.card : ℝ) ≤ (88 / 30 : ℝ) * (Q : ℝ) / Real.log (N : ℝ) := by
    have hlb : ∀ p ∈ Phigh, (3 / 8 : ℝ) * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
      intro p hp
      have hgt : T < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hpgt : (Q : ℝ) ^ ((3 : ℝ) / 4) < (p : ℝ) := by
        have := Nat.lt_floor_add_one ((Q : ℝ) ^ ((3 : ℝ) / 4))
        have hle : ((T + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : T + 1 ≤ p)
        push_cast at hle
        linarith
      have hlogp : (3 / 4 : ℝ) * Real.log (Q : ℝ) ≤ Real.log (p : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hQpos _) hpgt.le
        rwa [Real.log_rpow hQpos] at this
      linarith
    have hsum_ge : (Phigh.card : ℝ) * ((3 / 8 : ℝ) * Real.log (N : ℝ)) ≤
        ∑ p ∈ Phigh, Real.log (p : ℝ) := by
      calc
        (Phigh.card : ℝ) * ((3 / 8 : ℝ) * Real.log (N : ℝ))
            = ∑ _p ∈ Phigh, (3 / 8 : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ Phigh, Real.log (p : ℝ) := Finset.sum_le_sum hlb
    have hsum_le : (∑ p ∈ Phigh, Real.log (p : ℝ)) ≤ (11 / 10 : ℝ) * (Q : ℝ) := by
      calc
        (∑ p ∈ Phigh, Real.log (p : ℝ)) ≤ ∑ p ∈ Pset, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
        _ ≤ (11 / 10 : ℝ) * (Q : ℝ) := htheta_le
    rw [le_div_iff₀ hlogN_pos]
    linarith
  have hPset_card : (Pset.card : ℝ) ≤ 4 * (Q : ℝ) / Real.log (N : ℝ) := by
    have hcast : (Pset.card : ℝ) = (Plow.card : ℝ) + (Phigh.card : ℝ) := by exact_mod_cast hcard_split
    have hfrac : (1 / 2 : ℝ) * (Q : ℝ) / Real.log (N : ℝ) +
        (88 / 30 : ℝ) * (Q : ℝ) / Real.log (N : ℝ) ≤ 4 * (Q : ℝ) / Real.log (N : ℝ) := by
      have hQdiv : 0 ≤ (Q : ℝ) / Real.log (N : ℝ) := by positivity
      calc
        (1 / 2 : ℝ) * (Q : ℝ) / Real.log (N : ℝ) + (88 / 30 : ℝ) * (Q : ℝ) / Real.log (N : ℝ)
            = (1 / 2 + 88 / 30 : ℝ) * ((Q : ℝ) / Real.log (N : ℝ)) := by ring
        _ ≤ 4 * ((Q : ℝ) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hQdiv
        _ = 4 * (Q : ℝ) / Real.log (N : ℝ) := by ring
    linarith
  have hcsum : (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) ≤ (Pset.card : ℝ) := by
    calc
      (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2)
          ≤ ∑ q ∈ Finset.Icc 1 Q, if q.Prime then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro q _
        by_cases hq : q.Prime
        · rw [ite_eq_left hq]
          have := hc1 q
          nlinarith [norm_nonneg (c q)]
        · rw [ite_eq_right hq, hc0 q hq, norm_zero]
          norm_num
      _ = (Pset.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs_nn : 0 ≤ 2 * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hrhs_sq : (2 * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ 2 = 4 / Real.log (N : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hlogN_pos.le]
    norm_num
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrhs_sq]
  have hQne : (Q : ℝ) ≠ 0 := hQpos.ne'
  calc
    (1 / (Q : ℝ)) * (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2)
        ≤ (1 / (Q : ℝ)) * (4 * (Q : ℝ) / Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hcsum.trans hPset_card) (by positivity)
    _ = 4 / Real.log (N : ℝ) := by field_simp

end PrimeSparsity

section MultiplierGoldbachSieve

private noncomputable def twinPrimeConst : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private lemma twinPrimeConst_pos : 0 < twinPrimeConst := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_pos : ∀ p : ℕ, 0 < f p := by
    intro p
    dsimp only [f]
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · norm_num
  have hlog_bound : ∀ p : ℕ, ‖Real.log (f p)‖ ≤ if 3 ≤ p then 8 / (p : ℝ) ^ 2 else 0 := by
    intro p
    dsimp only [f]
    split_ifs with h1 h2
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h2
      let x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 < x := by
        dsimp only [x]
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      have hx4 : x ≤ 1 / 4 := by
        dsimp only [x]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h1mx : 0 < 1 - x := by linarith
      have hlog_le0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1mx.le (by linarith)
      have hexp_le : Real.exp (-(2 * x)) ≤ 1 - x := by
        have h12 : 1 + 2 * x ≤ Real.exp (2 * x) := by
          linarith [Real.add_one_le_exp (2 * x)]
        have hprod : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x) := by nlinarith
        have hmul : (1 : ℝ) ≤ (1 - x) * Real.exp (2 * x) :=
          hprod.trans (mul_le_mul_of_nonneg_left h12 h1mx.le)
        rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos (2 * x))]
        exact hmul
      have hlog_ge : -(2 * x) ≤ Real.log (1 - x) := by
        have := Real.log_le_log (Real.exp_pos _) hexp_le
        rwa [Real.log_exp] at this
      have habs : |Real.log (1 - x)| ≤ 2 * x := by
        rw [abs_of_nonpos hlog_le0]
        linarith
      have h2x_le : 2 * x ≤ 8 / (p : ℝ) ^ 2 := by
        dsimp only [x]
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hp2 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hsq : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hp2 2
        have hsq' : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by linarith
        have hinv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hp1) (sq_pos_of_pos hp0)]
          linarith
        calc
          2 * (1 / ((p : ℝ) - 1) ^ 2) ≤ 2 * (4 / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 8 / (p : ℝ) ^ 2 := by ring
      rw [Real.norm_eq_abs]
      exact habs.trans h2x_le
    · exfalso
      exact h2 (by omega)
    · rw [Real.log_one, norm_zero]
      positivity
    · rw [Real.log_one, norm_zero]
  have hdom_sum : Summable (fun p : ℕ => if 3 ≤ p then 8 / (p : ℝ) ^ 2 else 0) := by
    have hbase : Summable (fun p : ℕ => 8 * (1 / (p : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 8
    refine hbase.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
    split_ifs
    · ring_nf; rfl
    · positivity
  have hlog_sum : Summable (fun p : ℕ => Real.log (f p)) :=
    Summable.of_norm_bounded hdom_sum hlog_bound
  have hprod : HasProd f (Real.exp (∑' p : ℕ, Real.log (f p))) := by
    rw [HasProd]
    have ht := (Real.continuous_exp.tendsto _).comp hlog_sum.hasSum
    refine ht.congr fun s => ?_
    simp only [Function.comp_apply, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    exact Real.exp_log (hf_pos p)
  change 0 < ∏' p : ℕ, f p
  rw [hprod.tprod_eq]
  exact Real.exp_pos _

private lemma Sa_eq_const_mul_singular (N a : ℕ) (hN : 0 < N) (ha : 1 ≤ a)
    (hodd : Odd a) (hcop : Nat.Coprime a N) :
    KcThm16.Sa N a = 2 * twinPrimeConst * CentralSelberg.singular (a * N) := by
  unfold KcThm16.Sa KcThm16.Sval twinPrimeConst CentralSelberg.singular
  have ha0 : a ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hdisj : Disjoint a.primeFactors N.primeFactors := hcop.disjoint_primeFactors
  have hnot2 : ¬ (2 ∣ a) := by
    intro h2
    obtain ⟨k, hk⟩ := hodd
    omega
  have ha_gt2 : ∀ p ∈ a.primeFactors, 2 < p := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun heq => hnot2 (heq ▸ hpa)
    have := hpP.two_le
    omega
  have ha_filt : a.primeFactors.filter (fun p => 2 < p) = a.primeFactors :=
    Finset.filter_true_of_mem ha_gt2
  have hpf_mul : (a * N).primeFactors.filter (fun p => 2 < p) =
      a.primeFactors ∪ N.primeFactors.filter (fun p => 2 < p) := by
    rw [Nat.primeFactors_mul ha0 hN0, Finset.filter_union, ha_filt]
  have hdisj_filt : Disjoint a.primeFactors (N.primeFactors.filter (fun p => 2 < p)) :=
    hdisj.mono_right (Finset.filter_subset _ _)
  have hterm : ∀ p : ℕ, 2 < p → (1 + 1 / ((p : ℝ) - 2)) = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : (p : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < p := by exact_mod_cast hp
      linarith
    field_simp
    ring
  have hsing :
      (∏ p ∈ (a * N).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) =
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
          (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [hpf_mul, Finset.prod_union hdisj_filt, mul_comm, ← Finset.prod_filter]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      exact hterm p (Finset.mem_filter.mp hp).2
    · apply Finset.prod_congr rfl
      intro p hp
      exact hterm p (ha_gt2 p hp)
  rw [hsing]
  ring

private def multGoldbachRoot (a N d : ℕ) :=
  {x : ZMod d // x * ((N : ZMod d) - (a : ZMod d) * x) = 0}

private noncomputable def multGoldbachRootCount (a N d : ℕ) : ℕ :=
  Nat.card (multGoldbachRoot a N d)

private def multGoldbachRootEquiv (a N b c : ℕ) (hbc : b.Coprime c) :
    multGoldbachRoot a N (b * c) ≃ multGoldbachRoot a N b × multGoldbachRoot a N c := by
  let e := ZMod.chineseRemainder hbc
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((N : ZMod (b * c)) - (a : ZMod (b * c)) * x) = 0 ↔
    (e x).1 * ((N : ZMod b) - (a : ZMod b) * (e x).1) = 0 ∧
      (e x).2 * ((N : ZMod c) - (a : ZMod c) * (e x).2) = 0
  have h := e.injective.eq_iff (a := x * ((N : ZMod (b * c)) - (a : ZMod (b * c)) * x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm

private lemma multGoldbachRootCount_mul (a N b c : ℕ) (hbc : b.Coprime c) :
    multGoldbachRootCount a N (b * c) =
      multGoldbachRootCount a N b * multGoldbachRootCount a N c := by
  unfold multGoldbachRootCount
  rw [Nat.card_congr (multGoldbachRootEquiv a N b c hbc), Nat.card_prod]

private lemma multGoldbachRootCount_one (a N : ℕ) :
    multGoldbachRootCount a N 1 = 1 := by
  unfold multGoldbachRootCount multGoldbachRoot
  have e : {x : ZMod 1 // x * ((N : ZMod 1) - (a : ZMod 1) * x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma multGoldbachRootCount_prime (a N p : ℕ) (hcop : a.Coprime N) (hp : p.Prime) :
    multGoldbachRootCount a N p = if p ∣ a * N then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  unfold multGoldbachRootCount multGoldbachRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : p ∣ a * N
  · rw [ite_eq_left h]
    have hroots : Finset.univ.filter
        (fun x : ZMod p => x * ((N : ZMod p) - (a : ZMod p) * x) = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hp.dvd_mul.mp h with ha | hN
      · have hnotN : ¬ p ∣ N := fun hN => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ha hN)
        have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr ha
        have hN0 : (N : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff N p).not.mpr hnotN
        simp [ha0, hN0]
      · have hnota : ¬ p ∣ a := fun ha => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ha hN)
        have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hN
        have ha0 : (a : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff a p).not.mpr hnota
        simp [hN0, ha0]
    rw [hroots, Finset.card_singleton]
  · rw [ite_eq_right h]
    have hnota : ¬ p ∣ a := fun ha => h (dvd_mul_of_dvd_left ha N)
    have hnotN : ¬ p ∣ N := fun hN => h (dvd_mul_of_dvd_right hN a)
    have ha0 : (a : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff a p).not.mpr hnota
    have hN0 : (N : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff N p).not.mpr hnotN
    let r : ZMod p := (a : ZMod p)⁻¹ * (N : ZMod p)
    have hr0 : r ≠ 0 := mul_ne_zero (inv_ne_zero ha0) hN0
    have hroots : Finset.univ.filter
        (fun x : ZMod p => x * ((N : ZMod p) - (a : ZMod p) * x) = 0) = {0, r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, mul_eq_zero, sub_eq_zero]
      constructor
      · rintro (rfl | hax)
        · exact Or.inl rfl
        · right
          dsimp only [r]
          rw [hax, inv_mul_cancel_left₀ ha0]
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          dsimp only [r]
          rw [mul_inv_cancel_left₀ ha0]
    rw [hroots, Finset.card_pair hr0.symm]

private lemma multGoldbachRootCount_prod_primes (a N : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    multGoldbachRootCount a N (∏ p ∈ s, p) =
      ∏ p ∈ s, multGoldbachRootCount a N p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multGoldbachRootCount_one]
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hsp q hq)).mpr fun heq => hp (heq ▸ hq)
      rw [Finset.prod_insert hp, multGoldbachRootCount_mul a N p _ hcop,
        ih hsp, Finset.prod_insert hp]

private lemma multGoldbachRootCount_eq_goldbachSieveRootCount
    (a N d : ℕ) (hcop : a.Coprime N) (hd : Squarefree d) :
    multGoldbachRootCount a N d = OAI.Problem337.goldbachSieveRootCount (a * N) d := by
  rw [OAI.Problem337.goldbachSieveRootCount_squarefree (a * N) d hd]
  calc
    multGoldbachRootCount a N d
        = multGoldbachRootCount a N (∏ p ∈ d.primeFactors, p) := by
      rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, multGoldbachRootCount a N p :=
      multGoldbachRootCount_prod_primes a N d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ = ∏ p ∈ d.primeFactors, if p ∣ a * N then 1 else 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      exact multGoldbachRootCount_prime a N p hcop (Nat.mem_primeFactors.mp hp).1

private lemma multGoldbachRootCount_eq_filter_card (a N d : ℕ) [NeZero d] :
    multGoldbachRootCount a N d =
      (Finset.univ.filter (fun x : ZMod d => x * ((N : ZMod d) - (a : ZMod d) * x) = 0)).card := by
  classical
  unfold multGoldbachRootCount multGoldbachRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma multGoldbach_dvd_iff_zmod (a N d q : ℕ) (hq : a * q ≤ N) :
    d ∣ q * (N - a * q) ↔
      (q : ZMod d) * ((N : ZMod d) - (a : ZMod d) * (q : ZMod d)) = 0 := by
  rw [← Nat.cast_mul, ← Nat.cast_sub hq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]

private lemma multGoldbach_Ico_discrepancy (a N u v d : ℕ)
    (hcop : a.Coprime N) (huv : u ≤ v) (hv : v ≤ N / a) (hd : Squarefree d) :
    |(((Finset.Ico u v).filter (fun q => d ∣ q * (N - a * q))).card : ℝ) -
      OAI.Problem337.goldbachSieveDensity (a * N) d * ((v - u : ℕ) : ℝ)| ≤
        OAI.Problem337.goldbachSieveRootCount (a * N) d := by
  classical
  let : NeZero d := ⟨hd.ne_zero⟩
  have hI : Finset.Ico u v = Finset.Ico u (u + (v - u)) := by
    congr 1
    omega
  have hfilt : (Finset.Ico u v).filter (fun q => d ∣ q * (N - a * q)) =
      (Finset.Ico u (u + (v - u))).filter
        (fun q : ℕ => (q : ZMod d) * ((N : ZMod d) - (a : ZMod d) * (q : ZMod d)) = 0) := by
    rw [← hI]
    apply Finset.filter_congr
    intro q hq
    have hqv : q < v := (Finset.mem_Ico.mp hq).2
    have haq : a * q ≤ N := by
      calc
        a * q ≤ a * v := Nat.mul_le_mul_left a hqv.le
        _ ≤ a * (N / a) := Nat.mul_le_mul_left a hv
        _ ≤ N := Nat.mul_div_le N a
    exact multGoldbach_dvd_iff_zmod a N d q haq
  have hdisc := OAI.Problem337.zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((N : ZMod d) - (a : ZMod d) * x) = 0) u (v - u)
  rw [← multGoldbachRootCount_eq_filter_card a N d,
    multGoldbachRootCount_eq_goldbachSieveRootCount a N d hcop hd] at hdisc
  rw [hfilt]
  simpa only [OAI.Problem337.goldbachSieveDensity_apply, div_mul_eq_mul_div,
    mul_div_assoc, mul_comm] using hdisc

private lemma card_multPrimePairs_Ico_le_sifted (a N u v P : ℕ) (ha : 1 ≤ a) (hP : P ≠ 0) :
    ((Finset.Ico u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card ≤
      ((Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q)))).card +
        2 * P.primeFactors.card := by
  classical
  have hsub :
      (Finset.Ico u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime) ⊆
        (Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q))) ∪
          (P.primeFactors ∪ P.primeFactors.image (fun p => (N - p) / a)) := by
    intro q hq
    obtain ⟨hqI, hqp, haq, hother⟩ := Finset.mem_filter.mp hq
    by_cases hqdvd : q ∣ P
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hP⟩))
    by_cases hydvd : N - a * q ∣ P
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨N - a * q, Nat.mem_primeFactors.mpr ⟨hother, hydvd, hP⟩, ?_⟩
      rw [Nat.sub_sub_self haq.le, Nat.mul_div_right q (by omega)]
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr
      ⟨hqI, ((hqp.coprime_iff_not_dvd.mpr hqdvd).symm).mul_right
        ((hother.coprime_iff_not_dvd.mpr hydvd).symm)⟩
  calc
    ((Finset.Ico u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card
        ≤ ((Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q))) ∪
            (P.primeFactors ∪ P.primeFactors.image (fun p => (N - p) / a))).card :=
      Finset.card_le_card hsub
    _ ≤ ((Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q)))).card +
          (P.primeFactors ∪ P.primeFactors.image (fun p => (N - p) / a)).card :=
      Finset.card_union_le _ _
    _ ≤ ((Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q)))).card +
          (P.primeFactors.card + (P.primeFactors.image (fun p => (N - p) / a)).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ ((Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q)))).card +
          2 * P.primeFactors.card := by
      have := Finset.card_image_le (s := P.primeFactors) (f := fun p => (N - p) / a)
      omega

theorem prime_pair_interval_sieve :
    ∃ C_s : ℝ, 0 < C_s ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ a : ℕ, 1 ≤ a → Odd a → Squarefree a → Nat.Coprime a N → (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ u v : ℕ, u ≤ v → v ≤ N / a → (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((v - u : ℕ) : ℝ) →
        (((Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
          C_s * KcThm16.Sa N a * ((v - u : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  let X' : ℕ := max X 2
  have hC2 : 0 < twinPrimeConst := twinPrimeConst_pos
  refine ⟨8264 / twinPrimeConst, by positivity, max 16 (X' ^ 2), le_max_left _ _, ?_⟩
  intro N hN hNeven a ha hodd _ hcop _ u v huv hv hlen
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNX : X' ^ 2 ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlen_ge_X' : X' ≤ v - u := by
    have h1 : (X' : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : ((X' : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hNX
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (Nat.cast_nonneg X') hNposR.le).mpr hsq
    exact_mod_cast h1.trans hlen
  have hlen_ge_X : X ≤ v - u := (le_max_left _ _).trans hlen_ge_X'
  have hlen_ge_2 : 2 ≤ v - u := (le_max_right _ _).trans hlen_ge_X'
  obtain ⟨y, hy2, hlog_len, herr_scales⟩ := hX (v - u) hlen_ge_X
  have h2m : 2 ∣ a * N := dvd_mul_of_dvd_right (even_iff_two_dvd.mp hNeven) a
  have hm0 : 0 < a * N := Nat.mul_pos (by omega) hNpos
  let P : ℕ := primorial y
  have hPsq : Squarefree P := squarefree_primorial y
  let s : BoundingSieve :=
    OAI.Problem337.PrimePairSieve.imageSieve (Finset.Ico u v) (fun q => q * (N - a * q))
      P hPsq (OAI.Problem337.goldbachSieveDensity (a * N))
      (OAI.Problem337.goldbachSieveDensity_isMultiplicative (a * N))
      (fun p hp _ => OAI.Problem337.goldbachSieveDensity_prime_pos (a * N) p hp)
      (fun p hp _ => OAI.Problem337.goldbachSieveDensity_prime_lt_one (a * N) p hp (fun _ => h2m))
  have hzpos : 1 ≤ y ^ 8 := Nat.one_le_pow 8 y (by omega)
  have hrem_lcm : ∀ d₁ ∈ s.prodPrimes.divisors, ∀ d₂ ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm d₁ d₂)| ≤ (2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ d₂.primeFactors.card := by
    intro d₁ hd₁ d₂ hd₂
    let : NeZero d₁ := ⟨(Nat.pos_of_mem_divisors hd₁).ne'⟩
    let : NeZero d₂ := ⟨(Nat.pos_of_mem_divisors hd₂).ne'⟩
    have hlcm_dvd : Nat.lcm d₁ d₂ ∣ P :=
      Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂)
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := hPsq.squarefree_of_dvd hlcm_dvd
    have hrem_d : |s.rem (Nat.lcm d₁ d₂)| ≤
        (OAI.Problem337.goldbachSieveRootCount (a * N) (Nat.lcm d₁ d₂) : ℝ) := by
      dsimp only [s]
      rw [OAI.Problem337.PrimePairSieve.imageSieve_rem, Nat.card_Ico]
      exact multGoldbach_Ico_discrepancy a N u v (Nat.lcm d₁ d₂) hcop huv hv hlcm_sq
    have h1 := OAI.Problem337.goldbachSieveRootCount_le_two_pow (a * N) d₁
      (hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁))
    have h2 := OAI.Problem337.goldbachSieveRootCount_le_two_pow (a * N) d₂
      (hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂))
    calc
      |s.rem (Nat.lcm d₁ d₂)|
          ≤ (OAI.Problem337.goldbachSieveRootCount (a * N) (Nat.lcm d₁ d₂) : ℝ) := hrem_d
      _ ≤ (OAI.Problem337.goldbachSieveRootCount (a * N) d₁ : ℝ) *
            (OAI.Problem337.goldbachSieveRootCount (a * N) d₂ : ℝ) := by
        exact_mod_cast OAI.Problem337.goldbachSieveRootCount_lcm_le (a * N) d₁ d₂
      _ ≤ (2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ d₂.primeFactors.card := by
        exact_mod_cast Nat.mul_le_mul h1 h2
  have hsieve := OAI.Problem337.SelbergOptimal.siftedSum_le_log_error s hzpos hrem_lcm
  have hsifted : s.siftedSum =
      (((Finset.Ico u v).filter (fun q => P.Coprime (q * (N - a * q)))).card : ℝ) :=
    OAI.Problem337.PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : s.totalMass = ((v - u : ℕ) : ℝ) := by
    change ((Finset.Ico u v).card : ℝ) = ((v - u : ℕ) : ℝ)
    rw [Nat.card_Ico]
  let D : ℝ := OAI.Problem337.GoldbachSelberg.denominator (a * N) P (y ^ 8)
  have hnorm_eq : OAI.Problem337.SelbergOptimal.normalizer s (y ^ 8) = D := by
    unfold OAI.Problem337.SelbergOptimal.normalizer D OAI.Problem337.GoldbachSelberg.denominator
    apply Finset.sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hDpos : 0 < D :=
    OAI.Problem337.GoldbachSelberg.denominator_pos (a * N) P h2m hPsq hzpos
  rw [hsifted, hmass, hnorm_eq] at hsieve
  have hIcc_le :
      ((Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card ≤
        ((Finset.Ico u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card + 1 := by
    have hsub : (Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime) ⊆
        insert v ((Finset.Ico u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)) := by
      intro q hq
      obtain ⟨hqI, hpred⟩ := Finset.mem_filter.mp hq
      obtain ⟨huq, hqv⟩ := Finset.mem_Icc.mp hqI
      rcases eq_or_lt_of_le hqv with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨huq, hlt⟩, hpred⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hpf_card : (P.primeFactors.card : ℝ) ≤ (y : ℝ) := by
    rw [primeFactors_primorial]
    exact_mod_cast (Finset.card_le_card (s := y.primesLE) (t := Finset.Icc 1 y)
      (fun p hp => Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩)).trans_eq (by simp)
  have hcard_total :
      (((Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
        ((v - u : ℕ) : ℝ) / D +
          (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) + 1) := by
    have h1 : (((Finset.Icc u v).filter
        (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
        (((Finset.Ico u v).filter
          (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) + 1 := by
      exact_mod_cast hIcc_le
    have h2 : (((Finset.Ico u v).filter
        (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
        (((Finset.Ico u v).filter (fun q : ℕ => P.Coprime (q * (N - a * q)))).card : ℝ) +
          2 * (P.primeFactors.card : ℝ) := by
      exact_mod_cast card_multPrimePairs_Ico_le_sifted a N u v P ha hPsq.ne_zero
    linarith
  have hlogN_le_2loglen : Real.log (N : ℝ) ≤ 2 * Real.log ((v - u : ℕ) : ℝ) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNposR _) hlen
    rw [Real.log_rpow hNposR] at hlog
    linarith
  have hlogN_le_64 : Real.log (N : ℝ) ≤ 64 * Real.log ((y : ℝ) + 1) := by linarith
  have hDen : (Real.log (N : ℝ)) ^ 2 ≤ 16384 * CentralSelberg.singular (a * N) * D := by
    have hsq := pow_le_pow_left₀ hlogN_pos.le hlogN_le_64 2
    have hEu := CentralSelberg.euler_mass (a * N) y h2m hm0
    have hcut := CentralSelberg.retained (a * N) y h2m hy2
    change (Real.log ((y : ℝ) + 1)) ^ 2 ≤ 2 * CentralSelberg.singular (a * N) *
      CentralSelberg.mass (a * N) y at hEu
    change CentralSelberg.mass (a * N) y ≤ 2 * D at hcut
    have hsing_nn : 0 ≤ CentralSelberg.singular (a * N) := by
      linarith [CentralSelberg.singular_one_le (a * N)]
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut hsing_nn]
  have hfirst : (((v - u : ℕ) : ℝ) / D) * (Real.log (N : ℝ)) ^ 2 ≤
      16384 * CentralSelberg.singular (a * N) * ((v - u : ℕ) : ℝ) := by
    calc
      (((v - u : ℕ) : ℝ) / D) * (Real.log (N : ℝ)) ^ 2
          ≤ (((v - u : ℕ) : ℝ) / D) * (16384 * CentralSelberg.singular (a * N) * D) :=
        mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = 16384 * CentralSelberg.singular (a * N) * ((v - u : ℕ) : ℝ) := by
        field_simp [hDpos.ne']
  have hsecond :
      ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) + 1)) *
        (Real.log (N : ℝ)) ^ 2 ≤ 144 * ((v - u : ℕ) : ℝ) := by
    have hlog_y8_nn : 0 ≤ Real.log ((y ^ 8 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hzpos)
    have hterm1_nn : 0 ≤ ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 := by
      positivity
    have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
    have hadd1 :
        ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) + 1 ≤
          2 * (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) := by
      linarith
    have hlogsq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log ((v - u : ℕ) : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hlogN_pos.le hlogN_le_2loglen 2
      linarith
    have hE_nn : 0 ≤ ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) := by
      linarith
    calc
      (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) + 1) *
          (Real.log (N : ℝ)) ^ 2
          ≤ (2 * (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ))) *
              (4 * (Real.log ((v - u : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul hadd1 hlogsq (sq_nonneg _) (by positivity)
      _ = 8 * ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) *
            (Real.log ((v - u : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ 8 * (18 * ((v - u : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left herr_scales (by norm_num)
      _ = 144 * ((v - u : ℕ) : ℝ) := by ring
  have hsing_ge1 : (1 : ℝ) ≤ CentralSelberg.singular (a * N) :=
    CentralSelberg.singular_one_le (a * N)
  have hcombined :
      (((Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) *
        (Real.log (N : ℝ)) ^ 2 ≤
        16528 * CentralSelberg.singular (a * N) * ((v - u : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcard_total (sq_nonneg (Real.log (N : ℝ)))
    have hlen_sing : ((v - u : ℕ) : ℝ) ≤ CentralSelberg.singular (a * N) * ((v - u : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hsing_ge1 (Nat.cast_nonneg (α := ℝ) (v - u))
    linarith
  have hSa := Sa_eq_const_mul_singular N a hNpos ha hodd hcop
  rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
  calc
    (((Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) *
        (Real.log (N : ℝ)) ^ 2
        ≤ 16528 * CentralSelberg.singular (a * N) * ((v - u : ℕ) : ℝ) := hcombined
    _ = 8264 / twinPrimeConst * KcThm16.Sa N a * ((v - u : ℕ) : ℝ) := by
      rw [hSa]
      field_simp [hC2.ne']
      ring

end MultiplierGoldbachSieve

end KcThm16.Sieve
