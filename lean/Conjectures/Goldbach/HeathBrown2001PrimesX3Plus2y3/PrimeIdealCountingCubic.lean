import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.MitsuiPrimeIdealTheorem

/-!
# Module 8J: Prime Ideal Theorem for Q(2^(1/3))

This module proves the Prime Ideal Theorem for `K = Q(2^(1/3))` from `MitsuiPrimeIdealTheorem`
(Module 8I) and `NewmanTauberian` (Module 7K):
1. Prime ideal counting functions `primeIdealNormFinset`, `primeIdealNormCount`,
   `cubicTheta`, and `cubicPi`, together with Chebyshev's elementary upper bound
   `cubicTheta X ≤ (3 * Real.log 4) * X`.
2. Termwise differentiation of the Euler product logarithm on `{Re(s) > 1}`:
   `-deriv dedekindZetaCubic s / dedekindZetaCubic s = cubicPrimeDirichlet s + cubicLogDerivDiff s`.
3. Holomorphic continuation of the Newman Dirichlet series for `c(n) = cubicTheta n / n - 1`
   across `{Re(z) = 0}` using `dedekindZetaCubicExt_ne_zero_on_one_line`.
4. Application of `newman_tauberian_dirichlet` to deduce
   `cubicTheta X / X → 1` and `cubicPi X / (X / Real.log X) → 1` as `X → ∞`
   (Heath-Brown 2001, equation (2.3)).
-/

namespace HeathBrown2001

open Filter Topology Complex

noncomputable section

/-! ### 1. Prime Ideal Counting Functions and Chebyshev Upper Bound -/

/-- Canonical prime ideals of `Z[2^(1/3)]` with exact norm `n`. -/
def primeIdealNormFinset (n : ℕ) : Finset CubicInt :=
  letI := Classical.decPred (fun z : CubicInt => Prime z)
  (idealNormFinset n).filter Prime

/-- Number of prime ideals of `Z[2^(1/3)]` with exact norm `n`. -/
def primeIdealNormCount (n : ℕ) : ℕ :=
  (primeIdealNormFinset n).card

/-- Chebyshev theta function for `K = Q(2^(1/3))`:
    `ϑ_K(X) = ∑_{N(π) ≤ X} log N(π)`. -/
def cubicTheta (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ)

/-- Prime ideal counting function for `K = Q(2^(1/3))`:
    `π_K(X) = #{π canonical prime : N(π) ≤ X}`. -/
def cubicPi (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (primeIdealNormCount n : ℝ)

lemma mem_primeIdealNormFinset_iff {n : ℕ} {π : CubicInt} :
    π ∈ primeIdealNormFinset n ↔ isCanonPrime π ∧ π.norm.natAbs = n := by
  classical
  unfold primeIdealNormFinset isCanonPrime idealNormFinset
  rw [Finset.mem_filter, Finset.mem_filter, mem_fundDomainFinset]
  constructor
  · rintro ⟨⟨⟨hfd, _⟩, hnorm⟩, hpr⟩
    exact ⟨⟨hfd, hpr⟩, hnorm⟩
  · rintro ⟨⟨hfd, hpr⟩, hnorm⟩
    have hpos := norm_pos_of_inFundDomain hfd
    have hle : (π.norm : ℝ) ≤ (n : ℝ) := by
      have hnat : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg hpos.le
      rw [← hnat, hnorm]; norm_cast
    exact ⟨⟨⟨hfd, hle⟩, hnorm⟩, hpr⟩

lemma primeIdealNormFinset_zero : primeIdealNormFinset 0 = ∅ := by
  ext π
  simp only [mem_primeIdealNormFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hπ h0
  have hgt1 := norm_natAbs_gt_one_of_isCanonPrime hπ
  omega

lemma primeIdealNormFinset_one : primeIdealNormFinset 1 = ∅ := by
  ext π
  simp only [mem_primeIdealNormFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hπ h1
  have hgt1 := norm_natAbs_gt_one_of_isCanonPrime hπ
  omega

lemma primeIdealNormCount_zero : primeIdealNormCount 0 = 0 := by
  simp [primeIdealNormCount, primeIdealNormFinset_zero]

lemma primeIdealNormCount_one : primeIdealNormCount 1 = 0 := by
  simp [primeIdealNormCount, primeIdealNormFinset_one]

lemma primeIdealNormCount_le_idealNormCount (n : ℕ) :
    primeIdealNormCount n ≤ idealNormCount n := by
  classical
  unfold primeIdealNormCount primeIdealNormFinset idealNormCount
  exact Finset.card_filter_le _ _

lemma canonPrimesLe_eq_biUnion (N : ℕ) :
    canonPrimesLe N = (Finset.Icc 1 N).biUnion primeIdealNormFinset := by
  classical
  ext π
  simp only [mem_canonPrimesLe, Finset.mem_biUnion, Finset.mem_Icc,
    mem_primeIdealNormFinset_iff]
  constructor
  · rintro ⟨hπ, hle⟩
    have hgt1 := norm_natAbs_gt_one_of_isCanonPrime hπ
    exact ⟨π.norm.natAbs, ⟨by omega, hle⟩, hπ, rfl⟩
  · rintro ⟨n, ⟨_, hle⟩, hπ, rfl⟩
    exact ⟨hπ, hle⟩

lemma cubicTheta_nonneg (X : ℝ) : 0 ≤ cubicTheta X := by
  unfold cubicTheta
  refine Finset.sum_nonneg fun n hn => ?_
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)

lemma cubicTheta_mono {X Y : ℝ} (hXY : X ≤ Y) : cubicTheta X ≤ cubicTheta Y := by
  unfold cubicTheta
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono hXY)⟩
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)

lemma cubicTheta_nat_succ_sub (n : ℕ) :
    cubicTheta ((n + 1 : ℕ) : ℝ) - cubicTheta (n : ℝ) =
      (primeIdealNormCount (n + 1) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  unfold cubicTheta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp)]
  ring

/-- Norm divisibility in `CubicInt`: every element `z` divides its integer norm `z.norm`. -/
lemma dvd_norm_cubicInt (z : CubicInt) : z ∣ (z.norm : CubicInt) := by
  refine ⟨⟨z.a ^ 2 - 2 * z.b * z.c, 2 * z.c ^ 2 - z.a * z.b, z.b ^ 2 - z.a * z.c⟩, ?_⟩
  rw [CubicInt.intCast_eq]
  apply CubicInt.ext <;> simp [CubicInt.norm] <;> ring

/-- Every `z : CubicInt` divides `(z.norm.natAbs : CubicInt)`. -/
lemma dvd_norm_natAbs_cubicInt (z : CubicInt) : z ∣ (z.norm.natAbs : CubicInt) := by
  obtain ⟨q, hq⟩ := dvd_norm_cubicInt z
  rcases Int.natAbs_eq z.norm with hpos | hneg
  · refine ⟨q, ?_⟩
    have hcast : ((z.norm.natAbs : ℕ) : CubicInt) = (z.norm : CubicInt) := by
      rw [← Int.cast_natCast, ← hpos]
    rw [hcast, hq]
  · refine ⟨-q, ?_⟩
    have hcast : ((z.norm.natAbs : ℕ) : CubicInt) = -(z.norm : CubicInt) := by
      rw [← Int.cast_natCast, show (z.norm.natAbs : ℤ) = -z.norm by linarith, Int.cast_neg]
    rw [hcast, hq, mul_neg]

/-- Norm of a natural number cast into `CubicInt` is `n^3`. -/
lemma norm_natCast_cubicInt (n : ℕ) : ((n : CubicInt).norm).natAbs = n ^ 3 := by
  have hnorm : (n : CubicInt).norm = (n : ℤ) ^ 3 := by
    simp [CubicInt.norm]
  rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast]

/-- If a prime `π : CubicInt` divides `(m : CubicInt)` for `m ≥ 1`, then `π` divides
    `(p : CubicInt)` for some rational prime `p ∣ m`. -/
lemma exists_natPrime_dvd_of_prime_dvd_natCast {π : CubicInt} (hπ : Prime π) :
    ∀ m : ℕ, 1 ≤ m → π ∣ (m : CubicInt) → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ π ∣ (p : CubicInt) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hdvd
    by_cases hm1 : m = 1
    · subst hm1
      exfalso
      exact hπ.not_isUnit (isUnit_of_dvd_one (by simpa using hdvd))
    · have hm_gt1 : 1 < m := by omega
      set p := m.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := hp_dvd
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk', mul_zero] at hk
        omega
      have hdvd_mul : π ∣ (p : CubicInt) * (k : CubicInt) := by
        simpa [hk, Nat.cast_mul] using hdvd
      rcases hπ.dvd_or_dvd hdvd_mul with hp | hk_dvd
      · exact ⟨p, hp_pr, ⟨k, hk⟩, hp⟩
      · have hk_lt : k < m := by
          have hp2 : 2 ≤ p := hp_pr.two_le
          nlinarith
        obtain ⟨q, hq_pr, hq_dvd, hπq⟩ := ih k hk_lt hk_pos hk_dvd
        exact ⟨q, hq_pr, dvd_trans hq_dvd ⟨p, by linarith⟩, hπq⟩

/-- Every canonical prime `π` divides `(p : CubicInt)` for some rational prime `p ∣ N(π)`. -/
lemma exists_natPrime_dvd_of_isCanonPrime {π : CubicInt} (hπ : isCanonPrime π) :
    ∃ p : ℕ, p.Prime ∧ p ∣ π.norm.natAbs ∧ π ∣ (p : CubicInt) := by
  have hgt1 := norm_natAbs_gt_one_of_isCanonPrime hπ
  exact exists_natPrime_dvd_of_prime_dvd_natCast hπ.2 π.norm.natAbs (by omega)
    (dvd_norm_natAbs_cubicInt π)

/-- Distinct canonical primes are pairwise non-associated. -/
lemma not_associated_of_isCanonPrime_ne {π₁ π₂ : CubicInt}
    (h₁ : isCanonPrime π₁) (h₂ : isCanonPrime π₂) (hne : π₁ ≠ π₂) :
    ¬ Associated π₁ π₂ := by
  intro hass
  have h1 := canonRep_eq_self_of_inFundDomain h₁.1
  have h2 := canonRep_eq_self_of_inFundDomain h₂.1
  have heq := canonRep_eq_of_associated hass
  rw [h1, h2] at heq
  exact hne heq

/-- The product of a finite set of distinct canonical primes all dividing `x` still divides `x`. -/
lemma finset_prod_dvd_of_isCanonPrime {S : Finset CubicInt} {x : CubicInt}
    (hS : ∀ π ∈ S, isCanonPrime π) (hdvd : ∀ π ∈ S, π ∣ x) :
    (∏ π ∈ S, π) ∣ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : isCanonPrime a := hS a (Finset.mem_insert_self a s)
    have hs_pr : ∀ π ∈ s, isCanonPrime π := fun π hπ => hS π (Finset.mem_insert_of_mem hπ)
    have hprod_dvd : (∏ π ∈ s, π) ∣ x := ih hs_pr (fun π hπ => hdvd π (Finset.mem_insert_of_mem hπ))
    have ha_dvd : a ∣ x := hdvd a (Finset.mem_insert_self a s)
    -- `a` is coprime to `∏ π ∈ s, π` because `a` is prime and does not divide any `π ∈ s`.
    have ha_not_dvd : ¬ a ∣ (∏ π ∈ s, π) := by
      have hgen : ∀ s' : Finset CubicInt, a ∉ s' → (∀ π ∈ s', isCanonPrime π) → ¬ a ∣ (∏ π ∈ s', π) := by
        intro s'
        induction s' using Finset.induction_on with
        | empty =>
          intro _ _ h1
          simp only [Finset.prod_empty] at h1
          exact ha_pr.2.not_isUnit (isUnit_of_dvd_one h1)
        | insert b t hb ih_t =>
          intro ha' hs' hdiv
          rw [Finset.prod_insert hb] at hdiv
          rcases ha_pr.2.dvd_or_dvd hdiv with hab | hat
          · have hb_pr := hs' b (Finset.mem_insert_self b t)
            have hass : Associated a b := ha_pr.2.associated_of_dvd hb_pr.2 hab
            exact not_associated_of_isCanonPrime_ne ha_pr hb_pr
              (fun heq => ha' (heq ▸ Finset.mem_insert_self b t)) hass
          · exact ih_t (fun hmem => ha' (Finset.mem_insert_of_mem hmem))
              (fun π hπ => hs' π (Finset.mem_insert_of_mem hπ)) hat
      exact hgen s ha hs_pr
    obtain ⟨q, hq⟩ := hprod_dvd
    have ha_q : a ∣ q := by
      rw [hq] at ha_dvd
      rcases ha_pr.2.dvd_or_dvd ha_dvd with h1 | h2
      · exact absurd h1 ha_not_dvd
      · exact h2
    obtain ⟨r, hr⟩ := ha_q
    refine ⟨r, ?_⟩
    rw [hq, hr]; ring

/-- For any rational prime `p`, the sum of `log N(π)` over canonical primes `π ∣ p` is at most
    `3 * log p`. -/
lemma sum_log_norm_primes_dvd_natPrime_le (p : ℕ) (hp : p.Prime)
    (S : Finset CubicInt) (hS : ∀ π ∈ S, isCanonPrime π ∧ π ∣ (p : CubicInt)) :
    ∑ π ∈ S, Real.log (π.norm.natAbs : ℝ) ≤ 3 * Real.log (p : ℝ) := by
  have hprod_dvd : (∏ π ∈ S, π) ∣ (p : CubicInt) :=
    finset_prod_dvd_of_isCanonPrime (fun π hπ => (hS π hπ).1) (fun π hπ => (hS π hπ).2)
  obtain ⟨q, hq⟩ := hprod_dvd
  have hnorm_eq : (∏ π ∈ S, π.norm.natAbs) * q.norm.natAbs = p ^ 3 := by
    have h1 : ((∏ π ∈ S, π) * q).norm.natAbs = ((p : CubicInt).norm).natAbs := by
      rw [← hq]
    rw [CubicInt.norm_mul, Int.natAbs_mul, norm_natCast_cubicInt] at h1
    have hprod_norm : (∏ π ∈ S, π).norm.natAbs = ∏ π ∈ S, π.norm.natAbs := by
      classical
      clear hS hq h1
      induction S using Finset.induction_on with
      | empty => simp [CubicInt.norm]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, CubicInt.norm_mul, Int.natAbs_mul, ih]
    rw [hprod_norm] at h1
    exact h1
  have hq_pos : 1 ≤ q.norm.natAbs := by
    by_contra h0
    have hq0 : q.norm.natAbs = 0 := by omega
    rw [hq0, mul_zero] at hnorm_eq
    have hp_pos : 0 < p ^ 3 := pow_pos hp.pos 3
    omega
  have hprod_le : (∏ π ∈ S, π.norm.natAbs) ≤ p ^ 3 := by
    calc ∏ π ∈ S, π.norm.natAbs
        ≤ (∏ π ∈ S, π.norm.natAbs) * q.norm.natAbs := Nat.le_mul_of_pos_right _ (by omega)
      _ = p ^ 3 := hnorm_eq
  have hprod_pos : (0 : ℝ) < ∏ π ∈ S, (π.norm.natAbs : ℝ) := by
    refine Finset.prod_pos fun π hπ => ?_
    have hgt1 := norm_natAbs_gt_one_of_isCanonPrime (hS π hπ).1
    positivity
  have hlog_prod : ∑ π ∈ S, Real.log (π.norm.natAbs : ℝ) =
      Real.log (∏ π ∈ S, (π.norm.natAbs : ℝ)) := by
    symm
    refine Real.log_prod fun π hπ => ?_
    have hgt1 := norm_natAbs_gt_one_of_isCanonPrime (hS π hπ).1
    exact_mod_cast (show π.norm.natAbs ≠ 0 by omega)
  rw [hlog_prod]
  have hcast_le : (∏ π ∈ S, (π.norm.natAbs : ℝ)) ≤ (p : ℝ) ^ (3 : ℕ) := by
    have : ((∏ π ∈ S, π.norm.natAbs : ℕ) : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) := by exact_mod_cast hprod_le
    simpa [Nat.cast_prod, Nat.cast_pow] using this
  calc Real.log (∏ π ∈ S, (π.norm.natAbs : ℝ))
      ≤ Real.log ((p : ℝ) ^ (3 : ℕ)) := Real.log_le_log hprod_pos hcast_le
    _ = 3 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num

/-- **Chebyshev's Upper Bound for `K = Q(2^(1/3))`**:
    `ϑ_K(X) ≤ (3 * log 4) * X` for all `X ≥ 0`. -/
theorem cubicTheta_le_three_log4_mul (X : ℝ) (hX : 0 ≤ X) :
    cubicTheta X ≤ (3 * Real.log 4) * X := by
  classical
  set N := ⌊X⌋₊
  -- Rewrite `cubicTheta X` as a sum over `canonPrimesLe N`.
  have hsum_eq : cubicTheta X = ∑ π ∈ canonPrimesLe N, Real.log (π.norm.natAbs : ℝ) := by
    unfold cubicTheta
    rw [canonPrimesLe_eq_biUnion, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have hconst : ∑ π ∈ primeIdealNormFinset n, Real.log (π.norm.natAbs : ℝ) =
          ∑ _π ∈ primeIdealNormFinset n, Real.log (n : ℝ) :=
        Finset.sum_congr rfl fun π hπ => by rw [(mem_primeIdealNormFinset_iff.mp hπ).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, primeIdealNormCount]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hij ((mem_primeIdealNormFinset_iff.mp h1).2.symm.trans
        (mem_primeIdealNormFinset_iff.mp h2).2)
  rw [hsum_eq]
  -- Map each `π ∈ canonPrimesLe N` to a rational prime `p(π) ≤ N` with `π ∣ p(π)`.
  let f : CubicInt → ℕ := fun π =>
    if h : isCanonPrime π then (exists_natPrime_dvd_of_isCanonPrime h).choose else 0
  have hf_spec : ∀ π ∈ canonPrimesLe N,
      (f π).Prime ∧ f π ∣ π.norm.natAbs ∧ π ∣ (f π : CubicInt) ∧ f π ≤ N := by
    intro π hπ
    have hcp : isCanonPrime π := (mem_canonPrimesLe.mp hπ).1
    have hle : π.norm.natAbs ≤ N := (mem_canonPrimesLe.mp hπ).2
    have hspec := (exists_natPrime_dvd_of_isCanonPrime hcp).choose_spec
    have hf_eq : f π = (exists_natPrime_dvd_of_isCanonPrime hcp).choose := by
      dsimp only [f]; simp [hcp]
    rw [hf_eq]
    have hgt1 := norm_natAbs_gt_one_of_isCanonPrime hcp
    have hdle : (exists_natPrime_dvd_of_isCanonPrime hcp).choose ≤ π.norm.natAbs :=
      Nat.le_of_dvd (by omega) hspec.2.1
    exact ⟨hspec.1, hspec.2.1, hspec.2.2, le_trans hdle hle⟩
  set P : Finset ℕ := (Finset.Icc 0 N).filter Nat.Prime
  have hmaps : ∀ π ∈ canonPrimesLe N, f π ∈ P := by
    intro π hπ
    have hs := hf_spec π hπ
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hs.2.2.2⟩, hs.1⟩
  have hfiber : ∑ π ∈ canonPrimesLe N, Real.log (π.norm.natAbs : ℝ) =
      ∑ p ∈ P, ∑ π ∈ (canonPrimesLe N).filter (fun π => f π = p), Real.log (π.norm.natAbs : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hfiber]
  have hle_sum :
      ∑ p ∈ P, ∑ π ∈ (canonPrimesLe N).filter (fun π => f π = p), Real.log (π.norm.natAbs : ℝ) ≤
      ∑ p ∈ P, 3 * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    refine sum_log_norm_primes_dvd_natPrime_le p hp_pr _ fun π hπ => ?_
    rw [Finset.mem_filter] at hπ
    have hcp : isCanonPrime π := (mem_canonPrimesLe.mp hπ.1).1
    have hdvd := (hf_spec π hπ.1).2.2.1
    rw [hπ.2] at hdvd
    exact ⟨hcp, hdvd⟩
  calc ∑ p ∈ P, ∑ π ∈ (canonPrimesLe N).filter (fun π => f π = p), Real.log (π.norm.natAbs : ℝ)
      ≤ ∑ p ∈ P, 3 * Real.log (p : ℝ) := hle_sum
    _ = 3 * ∑ p ∈ P, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
    _ = 3 * Chebyshev.theta X := by rw [Chebyshev.theta_eq_sum_Icc]
    _ ≤ 3 * (Real.log 4 * X) := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hX) (by norm_num)
    _ = (3 * Real.log 4) * X := by ring

/-! ### 2. Logarithmic Derivative of `ζ_K(s)` and Prime Dirichlet Series -/

/-- Prime ideal Dirichlet series `Φ_K(s) = ∑_π log N(π) / N(π)^s`. -/
def cubicPrimeDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s

/-- Higher prime-power remainder `D_K(s) = ∑_π log N(π) / (N(π)^s * (N(π)^s - 1))`. -/
def cubicLogDerivDiff (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
    ((n : ℂ) ^ s * ((n : ℂ) ^ s - 1))

/-- Elementary bound `log n ≤ n^ε / ε` for `n ≥ 1`, `ε > 0`. -/
lemma log_nat_le_rpow_div {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : ε * Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
    have hlog := Real.add_one_le_exp (ε * Real.log (n : ℝ))
    have hexp : Real.exp (ε * Real.log (n : ℝ)) = (n : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hexp] at hlog
    linarith
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- Summability of `primeIdealNormCount n * log n * n^(-σ)` for any `σ > 1`. -/
lemma summable_primeIdealNormCount_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hσ' : 1 < σ - ε := by dsimp only [ε]; linarith
  have hdom : Summable (fun n : ℕ => (1 / ε) * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-(σ - ε)))) :=
    (summable_idealNormCount_rpow hσ').mul_left (1 / ε)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · by_cases hn : n = 0
    · subst hn; simp [primeIdealNormCount_zero]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1))
        (Real.rpow_nonneg (by linarith) _)
  · by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [primeIdealNormCount_zero]
      · simp [primeIdealNormCount_one]; positivity
    · have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hcnt : (primeIdealNormCount n : ℝ) ≤ (idealNormCount n : ℝ) := by
        exact_mod_cast primeIdealNormCount_le_idealNormCount n
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := log_nat_le_rpow_div hn1 hε
      have hrpow : (n : ℝ) ^ ε * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-(σ - ε)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ)
          ≤ (idealNormCount n : ℝ) * ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ) := by
            gcongr
        _ = (1 / ε) * ((idealNormCount n : ℝ) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-σ))) := by ring
        _ = (1 / ε) * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-(σ - ε))) := by rw [hrpow]

set_option maxHeartbeats 400000 in
/-- Holomorphicity of `cubicLogDerivDiff` on `{Re(s) > 1/2}`. -/
theorem differentiableOn_cubicLogDerivDiff :
    DifferentiableOn ℂ cubicLogDerivDiff {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  intro s₀ hs₀
  set σ₀ : ℝ := (s₀.re + 1 / 2) / 2
  have hσ₀_gt : (1 : ℝ) / 2 < σ₀ := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hs₀]
  have hσ₀_lt : σ₀ < s₀.re := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hs₀]
  have h2σ₀ : 1 < 2 * σ₀ := by linarith
  set U : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_U : s₀ ∈ U := hσ₀_lt
  set c0 : ℝ := 1 - (2 : ℝ) ^ (-σ₀)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    have hlt : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hdom : Summable (fun n : ℕ =>
      (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀)))) :=
    (summable_primeIdealNormCount_log_rpow h2σ₀).mul_left (1 / c0)
  have hdiffU : DifferentiableOn ℂ cubicLogDerivDiff U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hdom (fun n => ?_) hU_open (fun n w hw => ?_)
    · by_cases hn : n ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
        · simp [primeIdealNormCount_zero]
        · simp [primeIdealNormCount_one]
      · have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hpow : DifferentiableOn ℂ (fun w : ℂ => (n : ℂ) ^ w) U := fun w _ =>
          (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hn_ne)).differentiableWithinAt
        have hconst : DifferentiableOn ℂ (fun _ : ℂ => ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ)) U :=
          differentiableOn_const _
        refine hconst.div (hpow.mul (hpow.sub (differentiableOn_const 1))) ?_
        intro w hw
        have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have hnorm_gt1 : 1 < ‖(n : ℂ) ^ w‖ := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
          have hw' : σ₀ < w.re := hw
          have hw_pos : 0 < w.re := by linarith
          exact Real.one_lt_rpow (by linarith) hw_pos
        apply mul_ne_zero
        · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
        · intro hsub
          have h1 : (n : ℂ) ^ w = 1 := sub_eq_zero.mp hsub
          rw [h1, norm_one] at hnorm_gt1
          linarith
    · by_cases hn : n ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
        · simp [primeIdealNormCount_zero]
        · simp [primeIdealNormCount_one]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        have hnorm_pow : ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hpow_ge : (n : ℝ) ^ σ₀ ≤ (n : ℝ) ^ w.re :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hw)
        have hsub_ge : c0 * (n : ℝ) ^ σ₀ ≤ ‖(n : ℂ) ^ w - 1‖ := by
          have htri : ‖(n : ℂ) ^ w‖ - 1 ≤ ‖(n : ℂ) ^ w - 1‖ := by
            have := norm_sub_norm_le ((n : ℂ) ^ w) (1 : ℂ)
            simpa using this
          have h1 : (n : ℝ) ^ (-σ₀) ≤ (2 : ℝ) ^ (-σ₀) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
          have hmul : (n : ℝ) ^ (-σ₀) * (n : ℝ) ^ σ₀ = 1 := by
            rw [← Real.rpow_add hn_pos]; simp
          have hc0_le : c0 * (n : ℝ) ^ σ₀ ≤ (n : ℝ) ^ σ₀ - 1 := by
            dsimp only [c0]
            have : (1 - (2 : ℝ) ^ (-σ₀)) * (n : ℝ) ^ σ₀ ≤ (1 - (n : ℝ) ^ (-σ₀)) * (n : ℝ) ^ σ₀ :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)
            linarith [show (1 - (n : ℝ) ^ (-σ₀)) * (n : ℝ) ^ σ₀ = (n : ℝ) ^ σ₀ - 1 by
              rw [sub_mul, one_mul, hmul]]
          linarith [hnorm_pow, hpow_ge, htri, hc0_le]
        have hden_ge : c0 * (n : ℝ) ^ (2 * σ₀) ≤ ‖(n : ℂ) ^ w * ((n : ℂ) ^ w - 1)‖ := by
          rw [norm_mul, hnorm_pow]
          have hpow2 : (n : ℝ) ^ σ₀ * (n : ℝ) ^ σ₀ = (n : ℝ) ^ (2 * σ₀) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          calc c0 * (n : ℝ) ^ (2 * σ₀)
              = (n : ℝ) ^ σ₀ * (c0 * (n : ℝ) ^ σ₀) := by rw [← hpow2]; ring
            _ ≤ (n : ℝ) ^ w.re * ‖(n : ℂ) ^ w - 1‖ :=
                mul_le_mul hpow_ge hsub_ge (by positivity) (Real.rpow_nonneg hn_pos.le _)
        have hnum : ‖((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ)‖ =
            (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) := by
          rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
        rw [norm_div, hnum]
        have hrpow_neg : ((n : ℝ) ^ (2 * σ₀))⁻¹ = (n : ℝ) ^ (-(2 * σ₀)) :=
          (Real.rpow_neg hn_pos.le _).symm
        calc (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) / ‖(n : ℂ) ^ w * ((n : ℂ) ^ w - 1)‖
            ≤ (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) / (c0 * (n : ℝ) ^ (2 * σ₀)) :=
              div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlog_nn) (by positivity) hden_ge
          _ = (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (2 * σ₀))⁻¹) := by
              ring
          _ = (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by
              rw [hrpow_neg]
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt

/-- Logarithm of the Euler product grouped by norm:
    `G_K(s) = ∑'_{n ≥ 2} primeIdealNormCount(n) * (-log(1 - n^(-s)))`. -/
def cubicLogZeta (s : ℂ) : ℂ :=
  ∑' n : ℕ, if 2 ≤ n then (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-s))) else 0

/-- For `1 < s.re`, `exp (cubicLogZeta s) = dedekindZetaCubic s`. -/
lemma exp_cubicLogZeta_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (cubicLogZeta s) = dedekindZetaCubic s := by
  classical
  -- First show `cubicLogZeta s` is the limit of `∑ π ∈ canonPrimesLe N, heckeLogTerm 0 0 s π`.
  have hterm_eq : ∀ n : ℕ, 2 ≤ n →
      (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-s))) =
      ∑ π ∈ primeIdealNormFinset n, heckeLogTerm 0 0 s π := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnorm_lt1 : ‖(n : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      calc (n : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    have htsum : (∑' m : ℕ, ((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) =
        -Complex.log (1 - (n : ℂ) ^ (-s)) := by
      have hlog := Complex.hasSum_taylorSeries_neg_log' hnorm_lt1
      simpa [Nat.cast_add, Nat.cast_one] using hlog.tsum_eq
    have hconst : ∑ π ∈ primeIdealNormFinset n, heckeLogTerm 0 0 s π =
        ∑ _π ∈ primeIdealNormFinset n, (-Complex.log (1 - (n : ℂ) ^ (-s))) := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hspec := mem_primeIdealNormFinset_iff.mp hπ
      unfold heckeLogTerm
      rw [grossenchar_trivial π, ite_eq_right hspec.1.2.ne_zero, one_mul, hspec.2, htsum]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, primeIdealNormCount]
  -- Summability of `cubicLogZeta s` terms on `{1 < s.re}`.
  have hsumm : Summable (fun n : ℕ =>
      if 2 ≤ n then (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-s))) else 0) := by
    have hdom : Summable (fun n : ℕ => 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))) :=
      (summable_idealNormCount_rpow hs).mul_left 2
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hw : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hw_le : ‖(n : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [hw]
        calc (n : ℝ) ^ (-s.re)
            ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have hlog_le : ‖-Complex.log (1 - (n : ℂ) ^ (-s))‖ ≤ 2 * (n : ℝ) ^ (-s.re) := by
        have hlt1 : ‖(n : ℂ) ^ (-s)‖ < 1 := by linarith
        have htsum : -Complex.log (1 - (n : ℂ) ^ (-s)) =
            ∑' m : ℕ, ((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
          simpa [Nat.cast_add, Nat.cast_one] using (Complex.hasSum_taylorSeries_neg_log' hlt1).tsum_eq.symm
        rw [htsum]
        have hgeom : Summable (fun m : ℕ => ‖(n : ℂ) ^ (-s)‖ * ‖(n : ℂ) ^ (-s)‖ ^ m) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hlt1).mul_left _
        have hsn : Summable (fun m : ℕ => ‖((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
          rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
        have h1 : ‖∑' m : ℕ, ((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤
            ∑' m : ℕ, ‖(n : ℂ) ^ (-s)‖ * ‖(n : ℂ) ^ (-s)‖ ^ m :=
          (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m => by
            rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
            exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)) hgeom)
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hlt1] at h1
        have hinv : (1 - ‖(n : ℂ) ^ (-s)‖)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc _ ≤ ‖(n : ℂ) ^ (-s)‖ * (1 - ‖(n : ℂ) ^ (-s)‖)⁻¹ := h1
          _ ≤ ‖(n : ℂ) ^ (-s)‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
          _ = 2 * (n : ℝ) ^ (-s.re) := by rw [hw]; ring
      rw [norm_mul, Complex.norm_natCast]
      have hcnt : (primeIdealNormCount n : ℝ) ≤ (idealNormCount n : ℝ) := by
        exact_mod_cast primeIdealNormCount_le_idealNormCount n
      calc (primeIdealNormCount n : ℝ) * ‖-Complex.log (1 - (n : ℂ) ^ (-s))‖
          ≤ (idealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) :=
            mul_le_mul hcnt hlog_le (norm_nonneg _) (Nat.cast_nonneg _)
        _ = 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
    · rw [ite_eq_right hn, norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  -- Match finite sums over `range (N + 1)` with `∑ π ∈ canonPrimesLe N, heckeLogTerm 0 0 s π`.
  have hsum_range : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1),
        if 2 ≤ n then (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-s))) else 0) =
      ∑ π ∈ canonPrimesLe N, heckeLogTerm 0 0 s π := by
    intro N
    rw [canonPrimesLe_eq_biUnion, Finset.sum_biUnion]
    · have hIcc : ∑ n ∈ Finset.range (N + 1),
          (if 2 ≤ n then (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-s))) else 0) =
          ∑ n ∈ Finset.Icc 1 N,
            (if 2 ≤ n then (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-s))) else 0) := by
        have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        simp
      rw [hIcc]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h2 : 2 ≤ n
      · rw [ite_eq_left h2, hterm_eq n h2]
      · have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
        subst hn1
        simp [primeIdealNormFinset_one]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hij ((mem_primeIdealNormFinset_iff.mp h1).2.symm.trans
        (mem_primeIdealNormFinset_iff.mp h2).2)
  have htend_log : Tendsto (fun N : ℕ => ∑ π ∈ canonPrimesLe N, heckeLogTerm 0 0 s π)
      atTop (nhds (cubicLogZeta s)) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun N => hsum_range N
  have htend_exp : Tendsto (fun N : ℕ => heckeFiniteEulerProd 0 0 s (canonPrimesLe N))
      atTop (nhds (Complex.exp (cubicLogZeta s))) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp htend_log
    refine h1.congr fun N => ?_
    exact (heckeFiniteEulerProd_eq_exp_sum 0 0 hs (canonPrimesLe N)
      (fun π hπ => (mem_canonPrimesLe.mp hπ).1)).symm
  have htend_zeta : Tendsto (fun N : ℕ => heckeFiniteEulerProd 0 0 s (canonPrimesLe N))
      atTop (nhds (dedekindZetaCubic s)) := by
    simpa [dedekindZetaCubic] using tendsto_heckeFiniteEulerProd 0 0 (s := s) hs
  exact tendsto_nhds_unique htend_exp htend_zeta

/-- **Logarithmic Derivative Identity for `ζ_K(s)` on `{Re(s) > 1}`**:
    `-deriv dedekindZetaCubic s / dedekindZetaCubic s = cubicPrimeDirichlet s + cubicLogDerivDiff s`. -/
theorem neg_log_deriv_dedekindZetaCubic {s : ℂ} (hs : 1 < s.re) :
    -deriv dedekindZetaCubic s / dedekindZetaCubic s =
      cubicPrimeDirichlet s + cubicLogDerivDiff s := by
  set σ₀ : ℝ := (s.re + 1) / 2
  have hσ₀_gt1 : 1 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lts : σ₀ < s.re := by dsimp only [σ₀]; linarith
  set t : Set ℂ := {w : ℂ | σ₀ < w.re}
  have ht_open : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have ht_conv : Convex ℝ t := by
    intro x hx y hy a b ha hb hab
    have hx' : σ₀ < x.re := hx
    have hy' : σ₀ < y.re := hy
    change σ₀ < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsum_sig : a * σ₀ + b * σ₀ = σ₀ := by linear_combination σ₀ * hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have ht_preconn : IsPreconnected t := ht_conv.isPreconnected
  -- Termwise derivative of `g_n(w) = if 2 ≤ n then c_n * (-log(1 - n^(-w))) else 0`.
  let g : ℕ → ℂ → ℂ := fun n w =>
    if 2 ≤ n then (primeIdealNormCount n : ℂ) * (-Complex.log (1 - (n : ℂ) ^ (-w))) else 0
  let g' : ℕ → ℂ → ℂ := fun n w =>
    if 2 ≤ n then -(((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) / ((n : ℂ) ^ w - 1)) else 0
  have hg_deriv : ∀ n : ℕ, ∀ w ∈ t, HasDerivAt (g n) (g' n w) w := by
    intro n w hw
    dsimp only [g, g']
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hw_gt1 : 1 < w.re := lt_trans hσ₀_gt1 hw
      -- Derivative of `w ↦ (n : ℂ) ^ (-w)` is `-(n : ℂ) ^ (-w) * Complex.log (n : ℂ)`.
      have hpow : HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z))
          ((n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1)) w := by
        have h1 : HasDerivAt (fun z : ℂ => -z) (-1) w := hasDerivAt_neg w
        have h2 : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ (-w) * Complex.log (n : ℂ) * 1) (-w) :=
          HasDerivAt.const_cpow (hasDerivAt_id (-w)) (Or.inl hn_ne)
        simpa [Function.comp_def, mul_one] using h2.comp w h1
      have hsub : HasDerivAt (fun z : ℂ => 1 - (n : ℂ) ^ (-z))
          (0 - (n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1)) w :=
        (hasDerivAt_const w (1 : ℂ)).sub hpow
      have hslit : 1 - (n : ℂ) ^ (-w) ∈ Complex.slitPlane := by
        left
        have hnorm : ‖(n : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          calc (n : ℝ) ^ (-w.re)
              ≤ (2 : ℝ) ^ (-w.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by norm_num
        have hre : ((n : ℂ) ^ (-w)).re ≤ 1 / 2 := le_trans (Complex.re_le_norm _) hnorm
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hlog : HasDerivAt (fun z : ℂ => Complex.log (1 - (n : ℂ) ^ (-z)))
          ((1 - (n : ℂ) ^ (-w))⁻¹ * (0 - (n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1))) w := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp w hsub
      have hneg : HasDerivAt (fun z : ℂ => -Complex.log (1 - (n : ℂ) ^ (-z)))
          (-((1 - (n : ℂ) ^ (-w))⁻¹ * (0 - (n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1)))) w :=
        hlog.neg
      have hmul := hneg.const_mul (primeIdealNormCount n : ℂ)
      convert hmul using 1
      have hlog_eq : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      have hpow_ne : (n : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
      have hpow_neg : (n : ℂ) ^ (-w) = ((n : ℂ) ^ w)⁻¹ := Complex.cpow_neg (n : ℂ) w
      have hsub_ne : (n : ℂ) ^ w - 1 ≠ 0 := by
        intro h0
        have h1 : (n : ℂ) ^ w = 1 := sub_eq_zero.mp h0
        have hn1 : ‖(n : ℂ) ^ w‖ = 1 := by rw [h1, norm_one]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos] at hn1
        have hgt1 : 1 < (n : ℝ) ^ w.re := Real.one_lt_rpow (by linarith) (by linarith)
        linarith
      have h1sub_ne : 1 - ((n : ℂ) ^ w)⁻¹ ≠ 0 := by
        intro h0
        have h1 : ((n : ℂ) ^ w)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        have h2 : (n : ℂ) ^ w = 1 := inv_eq_one.mp h1
        exact hsub_ne (sub_eq_zero.mpr h2)
      rw [hlog_eq, hpow_neg]
      field_simp [hpow_ne, hsub_ne, h1sub_ne]
      push_cast
      ring
    · simp only [hn, ↓reduceIte]
      exact hasDerivAt_const w 0
  -- Uniform bound `‖g' n w‖ ≤ 2 * primeIdealNormCount n * log n * n^(-σ₀)` on `t`.
  have hu_summ : Summable (fun n : ℕ =>
      2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀))) :=
    (summable_primeIdealNormCount_log_rpow hσ₀_gt1).mul_left 2
  have hg'_bound : ∀ n : ℕ, ∀ w ∈ t,
      ‖g' n w‖ ≤ 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀)) := by
    intro n w hw
    dsimp only [g']
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn, norm_neg, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hnorm_pow : ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hpow_ge : (n : ℝ) ^ σ₀ ≤ (n : ℝ) ^ w.re :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hw)
      have hpow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ σ₀ := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ σ₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hσ₀_gt1)
          _ ≤ (n : ℝ) ^ σ₀ := Real.rpow_le_rpow (by norm_num) hge2 (by linarith)
      have hsub_ge : (1 / 2) * (n : ℝ) ^ σ₀ ≤ ‖(n : ℂ) ^ w - 1‖ := by
        have htri : ‖(n : ℂ) ^ w‖ - 1 ≤ ‖(n : ℂ) ^ w - 1‖ := by
          have := norm_sub_norm_le ((n : ℂ) ^ w) (1 : ℂ)
          simpa using this
        linarith [hnorm_pow, hpow_ge, hpow_ge2]
      have hnum : ‖((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ)‖ =
          (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) := by
        rw [← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
      rw [hnum]
      have hrpow_neg : ((n : ℝ) ^ σ₀)⁻¹ = (n : ℝ) ^ (-σ₀) := (Real.rpow_neg hn_pos.le _).symm
      calc (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) / ‖(n : ℂ) ^ w - 1‖
          ≤ (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) / ((1 / 2) * (n : ℝ) ^ σ₀) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlog_nn) (by positivity) hsub_ge
        _ = 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ σ₀)⁻¹) := by ring
        _ = 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀)) := by rw [hrpow_neg]
    · rw [ite_eq_right hn, norm_zero]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simp [primeIdealNormCount_zero]
      · simp [primeIdealNormCount_one]
  -- Summability of `g n s` at `y₀ = s ∈ t`.
  have hg0 : Summable (fun n => g n s) := by
    have hdom : Summable (fun n : ℕ => 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))) :=
      (summable_idealNormCount_rpow hs).mul_left 2
    refine Summable.of_norm_bounded hdom fun n => ?_
    dsimp only [g]
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hw : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hw_le : ‖(n : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [hw]
        calc (n : ℝ) ^ (-s.re)
            ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have hlt1 : ‖(n : ℂ) ^ (-s)‖ < 1 := by linarith
      have htsum : -Complex.log (1 - (n : ℂ) ^ (-s)) =
          ∑' m : ℕ, ((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
        simpa [Nat.cast_add, Nat.cast_one] using (Complex.hasSum_taylorSeries_neg_log' hlt1).tsum_eq.symm
      have hlog_le : ‖-Complex.log (1 - (n : ℂ) ^ (-s))‖ ≤ 2 * (n : ℝ) ^ (-s.re) := by
        rw [htsum]
        have hgeom : Summable (fun m : ℕ => ‖(n : ℂ) ^ (-s)‖ * ‖(n : ℂ) ^ (-s)‖ ^ m) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hlt1).mul_left _
        have hsn : Summable (fun m : ℕ => ‖((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
          rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
        have h1 : ‖∑' m : ℕ, ((n : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤
            ∑' m : ℕ, ‖(n : ℂ) ^ (-s)‖ * ‖(n : ℂ) ^ (-s)‖ ^ m :=
          (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m => by
            rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
            exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)) hgeom)
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hlt1] at h1
        have hinv : (1 - ‖(n : ℂ) ^ (-s)‖)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc _ ≤ ‖(n : ℂ) ^ (-s)‖ * (1 - ‖(n : ℂ) ^ (-s)‖)⁻¹ := h1
          _ ≤ ‖(n : ℂ) ^ (-s)‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
          _ = 2 * (n : ℝ) ^ (-s.re) := by rw [hw]; ring
      rw [norm_mul, Complex.norm_natCast]
      have hcnt : (primeIdealNormCount n : ℝ) ≤ (idealNormCount n : ℝ) := by
        exact_mod_cast primeIdealNormCount_le_idealNormCount n
      calc (primeIdealNormCount n : ℝ) * ‖-Complex.log (1 - (n : ℂ) ^ (-s))‖
          ≤ (idealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) :=
            mul_le_mul hcnt hlog_le (norm_nonneg _) (Nat.cast_nonneg _)
        _ = 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
    · rw [ite_eq_right hn, norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hderiv_G : HasDerivAt cubicLogZeta (∑' n : ℕ, g' n s) s :=
    hasDerivAt_tsum_of_isPreconnected hu_summ ht_open ht_preconn hg_deriv hg'_bound hσ₀_lts hg0 hσ₀_lts
  have hderiv_exp : HasDerivAt (fun w : ℂ => Complex.exp (cubicLogZeta w))
      (Complex.exp (cubicLogZeta s) * (∑' n : ℕ, g' n s)) s :=
    hderiv_G.cexp
  have heq_nhds : (fun w : ℂ => Complex.exp (cubicLogZeta w)) =ᶠ[nhds s] dedekindZetaCubic := by
    filter_upwards [ht_open.mem_nhds hσ₀_lts] with w hw
    exact exp_cubicLogZeta_eq (lt_trans hσ₀_gt1 hw)
  have hderiv_zeta : HasDerivAt dedekindZetaCubic
      (dedekindZetaCubic s * (∑' n : ℕ, g' n s)) s := by
    rw [← exp_cubicLogZeta_eq hs]
    exact hderiv_exp.congr_of_eventuallyEq heq_nhds.symm
  have hzeta_ne : dedekindZetaCubic s ≠ 0 := by
    simpa [dedekindZetaCubic] using heckeL_ne_zero_of_re_gt_one 0 0 hs
  have hdiv : -deriv dedekindZetaCubic s / dedekindZetaCubic s = -(∑' n : ℕ, g' n s) := by
    rw [hderiv_zeta.deriv]
    field_simp [hzeta_ne]
  rw [hdiv]
  -- Split `-(∑' n, g' n s)` into `cubicPrimeDirichlet s + cubicLogDerivDiff s`.
  have hsumm_Phi : Summable (fun n : ℕ =>
      ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s) := by
    refine Summable.of_norm_bounded (summable_primeIdealNormCount_log_rpow hs) fun n => ?_
    by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [primeIdealNormCount_zero]
      · simp [primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      rw [norm_div, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn),
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          div_eq_mul_inv, Real.rpow_neg hn_pos.le]
  have hsumm_D : Summable (fun n : ℕ =>
      ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
        ((n : ℂ) ^ s * ((n : ℂ) ^ s - 1))) := by
    have hdom : Summable (fun n : ℕ =>
        2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-s.re))) :=
      (summable_primeIdealNormCount_log_rpow hs).mul_left 2
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [primeIdealNormCount_zero]
      · simp [primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hnorm_pow : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hpow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ s.re := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hs)
          _ ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow (by norm_num) hge2 (by linarith)
      have hsub_ge1 : (1 : ℝ) ≤ ‖(n : ℂ) ^ s - 1‖ := by
        have htri : ‖(n : ℂ) ^ s‖ - 1 ≤ ‖(n : ℂ) ^ s - 1‖ := by
          have := norm_sub_norm_le ((n : ℂ) ^ s) (1 : ℂ)
          simpa using this
        linarith [hnorm_pow, hpow_ge2]
      have hden_ge : (n : ℝ) ^ s.re ≤ ‖(n : ℂ) ^ s * ((n : ℂ) ^ s - 1)‖ := by
        rw [norm_mul, hnorm_pow]
        exact le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le _) hsub_ge1
      rw [norm_div, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
      calc (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) / ‖(n : ℂ) ^ s * ((n : ℂ) ^ s - 1)‖
          ≤ (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlog_nn) (by positivity) hden_ge
        _ = (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-s.re) := by
            rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le]
        _ ≤ 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-s.re)) := by
            nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (primeIdealNormCount n)) hlog_nn)
              (Real.rpow_nonneg hn_pos.le (-s.re))]
  rw [← tsum_neg]
  unfold cubicPrimeDirichlet cubicLogDerivDiff
  rw [← hsumm_Phi.tsum_add hsumm_D]
  congr 1; ext n
  dsimp only [g']
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn, neg_neg]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpow_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
    have hsub_ne : (n : ℂ) ^ s - 1 ≠ 0 := by
      intro h0
      have h1 : (n : ℂ) ^ s = 1 := sub_eq_zero.mp h0
      have hn1 : ‖(n : ℂ) ^ s‖ = 1 := by rw [h1, norm_one]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos] at hn1
      have hgt1 : 1 < (n : ℝ) ^ s.re := Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by linarith)
      linarith
    field_simp [hpow_ne, hsub_ne]
    ring
  · rw [ite_eq_right hn, neg_zero]
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp [primeIdealNormCount_zero]
    · simp [primeIdealNormCount_one]

/-! ### 3. Holomorphic Continuation and Newman Tauberian Application -/

/-- Entire/holomorphic pole-cleared Dedekind zeta `(s - 1) * ζ_K(s)` on `{Re(s) > 2/3}`. -/
def clearedDedekindZeta (s : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * dedekindZetaCubicExt w) 1 (gamma0 : ℂ) s

lemma clearedDedekindZeta_one : clearedDedekindZeta 1 = (gamma0 : ℂ) := by
  simp [clearedDedekindZeta]

lemma clearedDedekindZeta_of_ne {s : ℂ} (hs : s ≠ 1) :
    clearedDedekindZeta s = (s - 1) * dedekindZetaCubicExt s := by
  simp [clearedDedekindZeta, hs]

lemma tendsto_sub_one_mul_dedekindZetaCubicExt :
    Tendsto (fun w : ℂ => (w - 1) * dedekindZetaCubicExt w) (nhdsWithin 1 {1}ᶜ) (nhds (gamma0 : ℂ)) := by
  have h1 : Tendsto (fun w : ℂ => (gamma0 : ℂ) * ((w - 1) * riemannZeta w))
      (nhdsWithin 1 {1}ᶜ) (nhds ((gamma0 : ℂ) * 1)) :=
    riemannZeta_residue_one.const_mul (gamma0 : ℂ)
  have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hsub_cont : ContinuousAt dedekindZetaSubZeta 1 :=
    (differentiableOn_dedekindZetaSubZeta.differentiableAt
      (hU_open.mem_nhds (by simp; norm_num))).continuousAt
  have h2 : Tendsto (fun w : ℂ => (w - 1) * dedekindZetaSubZeta w)
      (nhdsWithin 1 {1}ᶜ) (nhds (0 * dedekindZetaSubZeta 1)) := by
    have hsub0 : Tendsto (fun w : ℂ => w - 1) (nhdsWithin 1 {1}ᶜ) (nhds (1 - 1)) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_self] at hsub0
    exact hsub0.mul (hsub_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hcomb := h1.add h2
  simp only [mul_one, zero_mul, add_zero] at hcomb
  refine hcomb.congr fun w => ?_
  unfold dedekindZetaCubicExt; ring

lemma differentiableOn_clearedDedekindZeta :
    DifferentiableOn ℂ clearedDedekindZeta {s : ℂ | (2 : ℝ) / 3 < s.re} := by
  set U : Set ℂ := {s : ℂ | (2 : ℝ) / 3 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1_nhds : U ∈ nhds (1 : ℂ) := hU_open.mem_nhds (by change (2 : ℝ) / 3 < (1 : ℂ).re; simp; norm_num)
  let f : ℂ → ℂ := fun w => (w - 1) * dedekindZetaCubicExt w
  have hf_diff : DifferentiableOn ℂ f (U \ {1}) := by
    intro w hw
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_dedekindZetaCubicExt hw.1 hw.2)).differentiableWithinAt
  have hlim : (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ).limUnder f = (gamma0 : ℂ) :=
    tendsto_sub_one_mul_dedekindZetaCubicExt.limUnder_eq
  have ho : (fun z : ℂ => f z - f 1) =o[nhdsWithin 1 {1}ᶜ] fun z : ℂ => (z - 1)⁻¹ := by
    have hbounded : (fun z : ℂ => f z - f 1) =O[nhdsWithin 1 {1}ᶜ] (fun _ : ℂ => (1 : ℂ)) :=
      (tendsto_sub_one_mul_dedekindZetaCubicExt.sub tendsto_const_nhds).isBigO_one ℂ
    have h1o : (fun _ : ℂ => (1 : ℂ)) =o[nhdsWithin 1 {1}ᶜ] (fun z : ℂ => (z - 1)⁻¹) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hsub0 : Tendsto (fun z : ℂ => z - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
          have hc : ContinuousAt (fun z : ℂ => z - 1) 1 := continuousAt_id.sub continuousAt_const
          have ht : Tendsto (fun z : ℂ => z - 1) (nhdsWithin 1 {1}ᶜ) (nhds ((1 : ℂ) - 1)) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        refine hsub0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp
      · filter_upwards [self_mem_nhdsWithin] with z hz hinv
        have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
        exact absurd (inv_eq_zero.mp hinv) hne
    exact hbounded.trans_isLittleO h1o
  have hd := Complex.differentiableOn_update_limUnder_of_isLittleO h1_nhds hf_diff ho
  rw [hlim] at hd
  exact hd

lemma clearedDedekindZeta_ne_zero_of_re_ge_one {s : ℂ} (hs : 1 ≤ s.re) :
    clearedDedekindZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [clearedDedekindZeta_one]
    exact Complex.ofReal_ne_zero.mpr gamma0_pos.ne'
  · rw [clearedDedekindZeta_of_ne hs1]
    apply mul_ne_zero (sub_ne_zero.mpr hs1)
    by_cases hgt : 1 < s.re
    · rw [dedekindZetaCubicExt_eq_of_re_gt_one hgt]
      simpa [dedekindZetaCubic] using heckeL_ne_zero_of_re_gt_one 0 0 hgt
    · have hre1 : s.re = 1 := le_antisymm (not_lt.mp hgt) hs
      have him_ne : s.im ≠ 0 := by
        intro h0
        apply hs1
        apply Complex.ext
        · simp [hre1]
        · simp [h0]
      have hseq : s = 1 + (s.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre1]
      rw [hseq]
      exact dedekindZetaCubicExt_ne_zero_on_one_line him_ne

/-- On `{Re(s) > 1}`, `-deriv clearedDedekindZeta s / clearedDedekindZeta s =
    -deriv dedekindZetaCubic s / dedekindZetaCubic s - 1 / (s - 1)`. -/
lemma neg_log_deriv_clearedDedekindZeta {s : ℂ} (hs : 1 < s.re) :
    -deriv clearedDedekindZeta s / clearedDedekindZeta s =
      cubicPrimeDirichlet s + cubicLogDerivDiff s - 1 / (s - 1) := by
  have hs_ne1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_re] at hs; linarith
  have hU_open : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : clearedDedekindZeta =ᶠ[nhds s] fun w => (w - 1) * dedekindZetaCubic w := by
    filter_upwards [hU_open.mem_nhds hs] with w hw
    have hw_ne1 : w ≠ 1 := by intro h; rw [h, Complex.one_re] at hw; linarith
    rw [clearedDedekindZeta_of_ne hw_ne1, dedekindZetaCubicExt_eq_of_re_gt_one hw]
  have hdiff_zeta : DifferentiableAt ℂ dedekindZetaCubic s :=
    (differentiableOn_heckeL 0 0).differentiableAt (hU_open.mem_nhds hs)
  have hderiv : HasDerivAt clearedDedekindZeta
      (1 * dedekindZetaCubic s + (s - 1) * deriv dedekindZetaCubic s) s := by
    have hmul := ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℂ))).mul hdiff_zeta.hasDerivAt
    simpa using hmul.congr_of_eventuallyEq heq
  have hval : clearedDedekindZeta s = (s - 1) * dedekindZetaCubic s := by
    rw [clearedDedekindZeta_of_ne hs_ne1, dedekindZetaCubicExt_eq_of_re_gt_one hs]
  have hzeta_ne : dedekindZetaCubic s ≠ 0 := by
    simpa [dedekindZetaCubic] using heckeL_ne_zero_of_re_gt_one 0 0 hs
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  rw [hderiv.deriv, hval, ← neg_log_deriv_dedekindZetaCubic hs]
  field_simp [hs1_ne, hzeta_ne]
  ring

/-- Entire pole-cleared Riemann zeta `(s - 1) * ζ(s)`. -/
def clearedRiemannZeta (s : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 s

/-- Regularized Riemann zeta `ζ(s) - 1/(s - 1)`, entire on `ℂ`. -/
def regularRiemannZeta (s : ℂ) : ℂ :=
  dslope clearedRiemannZeta 1 s

lemma differentiable_clearedRiemannZeta : Differentiable ℂ clearedRiemannZeta := by
  rw [← differentiableOn_univ]
  let f : ℂ → ℂ := fun w => (w - 1) * riemannZeta w
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ {1}) := fun w hw =>
    ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hw.2)).differentiableWithinAt
  have hlim : (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ).limUnder f = 1 :=
    riemannZeta_residue_one.limUnder_eq
  have ho : (fun z : ℂ => f z - f 1) =o[nhdsWithin 1 {1}ᶜ] fun z : ℂ => (z - 1)⁻¹ := by
    have hbounded : (fun z : ℂ => f z - f 1) =O[nhdsWithin 1 {1}ᶜ] (fun _ : ℂ => (1 : ℂ)) :=
      (riemannZeta_residue_one.sub tendsto_const_nhds).isBigO_one ℂ
    have h1o : (fun _ : ℂ => (1 : ℂ)) =o[nhdsWithin 1 {1}ᶜ] (fun z : ℂ => (z - 1)⁻¹) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hsub0 : Tendsto (fun z : ℂ => z - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
          have hc : ContinuousAt (fun z : ℂ => z - 1) 1 := continuousAt_id.sub continuousAt_const
          have ht : Tendsto (fun z : ℂ => z - 1) (nhdsWithin 1 {1}ᶜ) (nhds ((1 : ℂ) - 1)) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        refine hsub0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp
      · filter_upwards [self_mem_nhdsWithin] with z hz hinv
        exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hz)
    exact hbounded.trans_isLittleO h1o
  have hd := Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hf_diff ho
  rw [hlim] at hd
  exact hd

lemma differentiable_regularRiemannZeta : Differentiable ℂ regularRiemannZeta := by
  rw [← differentiableOn_univ]
  unfold regularRiemannZeta
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (differentiableOn_univ.mpr differentiable_clearedRiemannZeta)

lemma regularRiemannZeta_of_ne {s : ℂ} (hs : s ≠ 1) :
    regularRiemannZeta s = riemannZeta s - 1 / (s - 1) := by
  unfold regularRiemannZeta
  rw [dslope_of_ne _ hs, slope_def_field]
  simp only [clearedRiemannZeta, Function.update_of_ne hs, Function.update_self]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1]

/-- Summation-by-parts remainder `E(z)` comparing `∑ ϑ_K(n) / n^(2+z)` with `Φ_K(1+z) / (1+z)`. -/
def thetaSbpErrorTerm (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then 0
  else (cubicTheta (n : ℝ) : ℂ) *
    (1 / (n : ℂ) ^ ((2 : ℂ) + z) -
      ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z))

def thetaSbpError (z : ℂ) : ℂ :=
  ∑' n : ℕ, thetaSbpErrorTerm n z

/-- Integral bound on the discrete vs continuous difference for `n ≥ 1` and `z.re > -1`:
    `‖n^(-(2+z)) - (n^(-(1+z)) - (n+1)^(-(1+z))) / (1+z)‖ ≤ ‖2 + z‖ * n^(-(3 + z.re))`. -/
lemma norm_sbp_bracket_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : -1 < z.re) :
    ‖1 / (n : ℂ) ^ ((2 : ℂ) + z) -
      ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z)‖ ≤
    ‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1z_ne : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  -- Step 1: Express `(n^(-(1+z)) - (n+1)^(-(1+z))) / (1+z)` as `∫ t in n..(n+1), t^(-(2+z))`.
  have hftc1 : (∫ t : ℝ in (n : ℝ)..((n : ℝ) + 1), (t : ℂ) ^ (-((2 : ℂ) + z))) =
      ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z) := by
    let F : ℝ → ℂ := fun t => -((t : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z)
    have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt F ((t : ℂ) ^ (-((2 : ℂ) + z))) t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
      have hcpow : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-((1 : ℂ) + z)))
          ((-((1 : ℂ) + z)) * (t : ℂ) ^ (-((1 : ℂ) + z) - 1)) t := by
        have h1 : HasDerivAt (fun u : ℂ => u ^ (-((1 : ℂ) + z)))
            ((-((1 : ℂ) + z)) * (t : ℂ) ^ (-((1 : ℂ) + z) - 1) * 1) (t : ℂ) :=
          (hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht_pos))
        simpa [Function.comp_def, mul_one] using h1.comp_ofReal
      have hF := (hcpow.neg).div_const ((1 : ℂ) + z)
      convert hF using 1
      have hexp : -((1 : ℂ) + z) - 1 = -((2 : ℂ) + z) := by ring
      rw [hexp]
      field_simp [h1z_ne]
    have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-((2 : ℂ) + z)))
        MeasureTheory.volume (n : ℝ) ((n : ℝ) + 1) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht => ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
      have h1 : ContinuousAt (fun u : ℂ => u ^ (-((2 : ℂ) + z))) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht_pos))).continuousAt
      exact (h1.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    push_cast
    ring
  -- Step 2: Write `1 / n^(2+z) = ∫ t in n..(n+1), n^(-(2+z))` and combine.
  have hconst : (1 : ℂ) / (n : ℂ) ^ ((2 : ℂ) + z) =
      ∫ _t : ℝ in (n : ℝ)..((n : ℝ) + 1), ((n : ℝ) : ℂ) ^ (-((2 : ℂ) + z)) := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    rw [Complex.ofReal_natCast, Complex.cpow_neg, one_div]
  rw [hconst, ← hftc1, ← intervalIntegral.integral_sub]
  · -- Step 3: For `t ∈ [n, n+1]`, bound `‖n^(-(2+z)) - t^(-(2+z))‖ ≤ ‖2 + z‖ * n^(-(3 + z.re))`.
    have hpt : ∀ t ∈ Set.uIoc (n : ℝ) ((n : ℝ) + 1),
        ‖((n : ℝ) : ℂ) ^ (-((2 : ℂ) + z)) - (t : ℂ) ^ (-((2 : ℂ) + z))‖ ≤
        ‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re)) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hnt : (n : ℝ) ≤ t := le_of_lt ht.1
      -- Express difference as integral of derivative `(2+z) * u^(-(3+z))` on `[n, t]`.
      have hftc2 : ((n : ℝ) : ℂ) ^ (-((2 : ℂ) + z)) - (t : ℂ) ^ (-((2 : ℂ) + z)) =
          ∫ u : ℝ in (n : ℝ)..t, ((2 : ℂ) + z) * (u : ℂ) ^ (-((3 : ℂ) + z)) := by
        have hderiv2 : ∀ u ∈ Set.uIcc (n : ℝ) t,
            HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-((2 : ℂ) + z))))
              (((2 : ℂ) + z) * (u : ℂ) ^ (-((3 : ℂ) + z))) u := by
          intro u hu
          rw [Set.uIcc_of_le hnt] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
          have h1 : HasDerivAt (fun x : ℂ => x ^ (-((2 : ℂ) + z)))
              ((-((2 : ℂ) + z)) * (u : ℂ) ^ (-((2 : ℂ) + z) - 1) * 1) (u : ℂ) :=
            (hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hu_pos))
          have h2 := (h1.comp_ofReal).neg
          convert h2 using 1
          have hexp : -((2 : ℂ) + z) - 1 = -((3 : ℂ) + z) := by ring
          rw [hexp]; ring
        have hint2 : IntervalIntegrable (fun u : ℝ => ((2 : ℂ) + z) * (u : ℂ) ^ (-((3 : ℂ) + z)))
            MeasureTheory.volume (n : ℝ) t := by
          refine ContinuousOn.intervalIntegrable_of_Icc hnt fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
          have h1 : ContinuousAt (fun x : ℂ => x ^ (-((3 : ℂ) + z))) (u : ℂ) :=
            ((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hu_pos))).continuousAt
          exact (continuousAt_const.mul (h1.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint2]
        ring
      rw [hftc2]
      have hbd2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => ((2 : ℂ) + z) * (u : ℂ) ^ (-((3 : ℂ) + z)))
        (a := (n : ℝ)) (b := t)
        (C := ‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re))) (fun u hu => ?_)
      · have hlen : |t - (n : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; linarith [ht.2]
        calc ‖∫ u : ℝ in (n : ℝ)..t, ((2 : ℂ) + z) * (u : ℂ) ^ (-((3 : ℂ) + z))‖
            ≤ ‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re)) * |t - (n : ℝ)| := hbd2
          _ ≤ ‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re)) * 1 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = ‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re)) := mul_one _
      · rw [Set.uIoc_of_le hnt] at hu
        have hu_pos : 0 < u := lt_trans hn_pos hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (-((3 : ℂ) + z)).re = -(3 + z.re) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hn_pos (le_of_lt hu.1) (by linarith)) (norm_nonneg _)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |((n : ℝ) + 1) - (n : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at hbd
    exact hbd
  · exact intervalIntegrable_const
  · refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht => ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have h1 : ContinuousAt (fun u : ℂ => u ^ (-((2 : ℂ) + z))) (t : ℂ) :=
      ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht_pos))).continuousAt
    exact (h1.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- `thetaSbpError` is holomorphic on `{Re(z) > -1}`. -/
theorem differentiableOn_thetaSbpError :
    DifferentiableOn ℂ thetaSbpError {z : ℂ | (-1 : ℝ) < z.re} := by
  intro z₀ hz₀
  set δ : ℝ := (z₀.re + 1) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [Set.mem_ofPred.mp hz₀]
  set U : Set ℂ := Metric.ball z₀ δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hz₀_U : z₀ ∈ U := Metric.mem_ball_self hδ_pos
  set σ₀ : ℝ := z₀.re - δ
  have hσ₀_gt : (-1 : ℝ) < σ₀ := by dsimp only [σ₀, δ]; linarith [Set.mem_ofPred.mp hz₀]
  set M_z : ℝ := ‖(2 : ℂ) + z₀‖ + δ
  have hM_nn : 0 ≤ M_z := by positivity
  have hdom : Summable (fun n : ℕ => ((3 * Real.log 4) * M_z) * (n : ℝ) ^ (-(2 + σ₀))) := by
    have hp : 1 < 2 + σ₀ := by linarith
    exact (Real.summable_nat_rpow_inv.mpr hp).congr (fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]) |>.mul_left ((3 * Real.log 4) * M_z)
  have hdiffU : DifferentiableOn ℂ thetaSbpError U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hdom (fun n => ?_) hU_open (fun n w hw => ?_)
    · unfold thetaSbpErrorTerm
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have h1 : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (n : ℂ) ^ ((2 : ℂ) + w)) U :=
          (differentiableOn_const 1).div
            (fun w _ => (DifferentiableAt.const_cpow ((differentiableAt_const 2).add differentiableAt_id)
              (Or.inl hn_ne)).differentiableWithinAt)
            (fun w _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
        have h2 : DifferentiableOn ℂ (fun w : ℂ => (n : ℂ) ^ (-((1 : ℂ) + w))) U := fun w _ =>
          (DifferentiableAt.const_cpow (((differentiableAt_const 1).add differentiableAt_id).neg)
            (Or.inl hn_ne)).differentiableWithinAt
        have h3 : DifferentiableOn ℂ (fun w : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + w))) U := fun w _ =>
          (DifferentiableAt.const_cpow (((differentiableAt_const 1).add differentiableAt_id).neg)
            (Or.inl hn1_ne)).differentiableWithinAt
        have hden : ∀ w ∈ U, (1 : ℂ) + w ≠ 0 := by
          intro w hw h0
          have hw_dist : ‖w - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          have hre_diff : |w.re - z₀.re| < δ :=
            lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)) hw_dist
          have hw_re : σ₀ < w.re := by linarith [(abs_lt.mp hre_diff).1]
          have hre0 := congrArg Complex.re h0
          simp at hre0; linarith
        exact (differentiableOn_const _).mul (h1.sub ((h2.sub h3).div
          ((differentiableOn_const 1).add differentiableOn_id) hden))
    · unfold thetaSbpErrorTerm
      by_cases hn : n = 0
      · simp [hn]; positivity
      · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubicTheta_nonneg _)]
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hw_dist : ‖w - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have hre_diff : |w.re - z₀.re| < δ :=
          lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)) hw_dist
        have hw_re : σ₀ < w.re := by linarith [(abs_lt.mp hre_diff).1]
        have h2w : ‖(2 : ℂ) + w‖ ≤ M_z := by
          have : (2 : ℂ) + w = ((2 : ℂ) + z₀) + (w - z₀) := by ring
          rw [this]
          calc ‖((2 : ℂ) + z₀) + (w - z₀)‖ ≤ ‖(2 : ℂ) + z₀‖ + ‖w - z₀‖ := norm_add_le _ _
            _ ≤ ‖(2 : ℂ) + z₀‖ + δ := by linarith
        have hbr := norm_sbp_bracket_le hn1 (lt_trans hσ₀_gt hw_re)
        have hth := cubicTheta_le_three_log4_mul (n : ℝ) (Nat.cast_nonneg n)
        have hrpow_le : (n : ℝ) ^ (-(3 + w.re)) ≤ (n : ℝ) ^ (-(3 + σ₀)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        have hrpow_mul : (n : ℝ) * (n : ℝ) ^ (-(3 + σ₀)) = (n : ℝ) ^ (-(2 + σ₀)) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(3 + σ₀))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 + σ₀)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 + -(3 + σ₀)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (-(2 + σ₀)) := by congr 1; ring
        calc cubicTheta (n : ℝ) * ‖1 / (n : ℂ) ^ ((2 : ℂ) + w) -
              ((n : ℂ) ^ (-((1 : ℂ) + w)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + w))) / ((1 : ℂ) + w)‖
            ≤ ((3 * Real.log 4) * (n : ℝ)) * (‖(2 : ℂ) + w‖ * (n : ℝ) ^ (-(3 + w.re))) :=
              mul_le_mul hth hbr (norm_nonneg _) (by positivity)
          _ ≤ ((3 * Real.log 4) * (n : ℝ)) * (M_z * (n : ℝ) ^ (-(3 + σ₀))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2w hrpow_le (Real.rpow_nonneg hn_pos.le _) hM_nn)
                (by positivity)
          _ = ((3 * Real.log 4) * M_z) * ((n : ℝ) * (n : ℝ) ^ (-(3 + σ₀))) := by ring
          _ = ((3 * Real.log 4) * M_z) * (n : ℝ) ^ (-(2 + σ₀)) := by rw [hrpow_mul]
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hz₀_U)).differentiableWithinAt

set_option maxHeartbeats 400000 in
/-- Summation-by-parts identity for `Re(z) > 0`:
    `∑' n, (ϑ_K(n)/n - 1) / n^(1+z) = Φ_K(1+z)/(1+z) - ζ(1+z) + thetaSbpError z`. -/
lemma newman_dirichlet_eq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    (∑' n : ℕ, (if n = 0 then (0 : ℂ) else ((cubicTheta (n : ℝ) / (n : ℝ) - 1 : ℝ) : ℂ)) /
        (n : ℂ) ^ ((1 : ℂ) + z)) =
      cubicPrimeDirichlet ((1 : ℂ) + z) / ((1 : ℂ) + z) -
        riemannZeta ((1 : ℂ) + z) + thetaSbpError z := by
  have hs : 1 < ((1 : ℂ) + z).re := by simp [hz]
  have h1z_ne : (1 : ℂ) + z ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  -- Step 1: Show `∑' n, ϑ_K(n) * (n^(-(1+z)) - (n+1)^(-(1+z))) = Φ_K(1+z)`.
  have hsumm_Phi : Summable (fun n : ℕ =>
      ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((1 : ℂ) + z)) := by
    refine Summable.of_norm_bounded (summable_primeIdealNormCount_log_rpow hs) fun n => ?_
    by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [primeIdealNormCount_zero]
      · simp [primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      rw [norm_div, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn),
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          div_eq_mul_inv, Real.rpow_neg hn_pos.le]
  -- Summability of `ϑ_K(n) / n^(2+z)` and `1 / n^(1+z)`.
  have hsumm_th : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ) else (cubicTheta (n : ℝ) : ℂ) / (n : ℂ) ^ ((2 : ℂ) + z)) := by
    have hp : 1 < 1 + z.re := by linarith
    have hdom : Summable (fun n : ℕ => (3 * Real.log 4) * (n : ℝ) ^ (-(1 + z.re))) :=
      (Real.summable_nat_rpow_inv.mpr hp).congr (fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]) |>.mul_left (3 * Real.log 4)
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : n = 0
    · simp [hn]; positivity
    · simp only [hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (cubicTheta_nonneg _)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : ((2 : ℂ) + z).re = 2 + z.re := by simp
      rw [hre]
      have hth := cubicTheta_le_three_log4_mul (n : ℝ) (Nat.cast_nonneg n)
      have hdiv_rpow : (n : ℝ) / (n : ℝ) ^ (2 + z.re) = (n : ℝ) ^ (-(1 + z.re)) := by
        calc (n : ℝ) / (n : ℝ) ^ (2 + z.re)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 + z.re)) := by
              rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hn_pos.le]
          _ = (n : ℝ) ^ (1 + -(2 + z.re)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(1 + z.re)) := by congr 1; ring
      calc cubicTheta (n : ℝ) / (n : ℝ) ^ (2 + z.re)
          ≤ ((3 * Real.log 4) * (n : ℝ)) / (n : ℝ) ^ (2 + z.re) :=
            div_le_div_of_nonneg_right hth (Real.rpow_nonneg hn_pos.le _)
        _ = (3 * Real.log 4) * ((n : ℝ) / (n : ℝ) ^ (2 + z.re)) := by ring
        _ = (3 * Real.log 4) * (n : ℝ) ^ (-(1 + z.re)) := by rw [hdiv_rpow]
  have hsumm_zeta : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ) else (1 : ℂ) / (n : ℂ) ^ ((1 : ℂ) + z)) := by
    have hp : 1 < 1 + z.re := by linarith
    have hdom : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + z.re))) :=
      (Real.summable_nat_rpow_inv.mpr hp).congr (fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n)])
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : n = 0
    · simp [hn]; exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
    · simp only [hn, ↓reduceIte, norm_div, norm_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          one_div, Real.rpow_neg hn_pos.le]
      simp
  have hsumm_err : Summable (fun n : ℕ => thetaSbpErrorTerm n z) := by
    have hp : 1 < 2 + z.re := by linarith
    have hdom : Summable (fun n : ℕ => ((3 * Real.log 4) * ‖(2 : ℂ) + z‖) * (n : ℝ) ^ (-(2 + z.re))) :=
      (Real.summable_nat_rpow_inv.mpr hp).congr (fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]) |>.mul_left ((3 * Real.log 4) * ‖(2 : ℂ) + z‖)
    refine Summable.of_norm_bounded hdom fun n => ?_
    unfold thetaSbpErrorTerm
    by_cases hn : n = 0
    · simp [hn]; positivity
    · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (cubicTheta_nonneg _)]
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hth := cubicTheta_le_three_log4_mul (n : ℝ) (Nat.cast_nonneg n)
      have hbr := norm_sbp_bracket_le (z := z) hn1 (by linarith)
      have hrpow_mul : (n : ℝ) * (n : ℝ) ^ (-(3 + z.re)) = (n : ℝ) ^ (-(2 + z.re)) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(3 + z.re))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 + z.re)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(3 + z.re)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(2 + z.re)) := by congr 1; ring
      have hlog4_nn : 0 ≤ (3 * Real.log 4) * (n : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg n)
      have hmul_le := mul_le_mul hth hbr (norm_nonneg _) hlog4_nn
      have hrew : ((3 * Real.log 4) * (n : ℝ)) * (‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re))) =
          ((3 * Real.log 4) * ‖(2 : ℂ) + z‖) * (n : ℝ) ^ (-(2 + z.re)) := by
        calc ((3 * Real.log 4) * (n : ℝ)) * (‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re)))
            = ((3 * Real.log 4) * ‖(2 : ℂ) + z‖) * ((n : ℝ) * (n : ℝ) ^ (-(3 + z.re))) := by ring
          _ = ((3 * Real.log 4) * ‖(2 : ℂ) + z‖) * (n : ℝ) ^ (-(2 + z.re)) := by rw [hrpow_mul]
      rw [hrew] at hmul_le
      exact hmul_le
  -- Finite summation by parts: `∑_{n=1}^N ϑ_K(n) * (n^(-(1+z)) - (n+1)^(-(1+z))) =
  --   ∑_{n=1}^N a_n / n^(1+z) - ϑ_K(N) / (N+1)^(1+z)`.
  have hsbp_fin : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) : ℂ) *
        ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)))) =
      (∑ n ∈ Finset.Icc 1 N, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
        (n : ℂ) ^ ((1 : ℂ) + z)) -
      (cubicTheta (N : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) := by
    intro N
    induction N with
    | zero => simp [cubicTheta]
    | succ N ih =>
      have hsub : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      have hdiff : (cubicTheta ((N + 1 : ℕ) : ℝ) : ℂ) - (cubicTheta (N : ℝ) : ℂ) =
          ((primeIdealNormCount (N + 1) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, cubicTheta_nat_succ_sub N, Complex.ofReal_mul]
      have hpow_neg : ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) =
          1 / ((N + 1 : ℕ) : ℂ) ^ ((1 : ℂ) + z) := by
        rw [Complex.cpow_neg, one_div]
      calc (cubicTheta ((N + 1 : ℕ) : ℝ) : ℂ) *
              (((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) - ((N + 1 + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) +
            ((∑ n ∈ Finset.Icc 1 N, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
                (n : ℂ) ^ ((1 : ℂ) + z)) -
              (cubicTheta (N : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)))
          = ((cubicTheta ((N + 1 : ℕ) : ℝ) : ℂ) - (cubicTheta (N : ℝ) : ℂ)) *
              ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) +
            (∑ n ∈ Finset.Icc 1 N, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
                (n : ℂ) ^ ((1 : ℂ) + z)) -
            (cubicTheta ((N + 1 : ℕ) : ℝ) : ℂ) * ((N + 1 + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) := by ring
        _ = ((primeIdealNormCount (N + 1) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) : ℂ) /
              ((N + 1 : ℕ) : ℂ) ^ ((1 : ℂ) + z) +
            (∑ n ∈ Finset.Icc 1 N, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
                (n : ℂ) ^ ((1 : ℂ) + z)) -
            (cubicTheta ((N + 1 : ℕ) : ℝ) : ℂ) * ((N + 1 + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) := by
            rw [hdiff, hpow_neg]; ring
  -- Boundary term `ϑ_K(N) * (N+1)^(-(1+z)) → 0` as `N → ∞`.
  have hbd_tend : Tendsto (fun N : ℕ =>
      (cubicTheta (N : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun N : ℕ => (3 * Real.log 4) * ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hz).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h1.const_mul (3 * Real.log 4)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hmaj
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubicTheta_nonneg _),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (-((1 : ℂ) + z)).re = -(1 + z.re) := by simp
    rw [hre]
    have hth : cubicTheta (N : ℝ) ≤ (3 * Real.log 4) * ((N + 1 : ℕ) : ℝ) := by
      calc cubicTheta (N : ℝ) ≤ (3 * Real.log 4) * (N : ℝ) :=
            cubicTheta_le_three_log4_mul (N : ℝ) (Nat.cast_nonneg N)
        _ ≤ (3 * Real.log 4) * ((N + 1 : ℕ) : ℝ) := by
            gcongr; exact_mod_cast Nat.le_succ N
    have hmul : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) =
        ((N + 1 : ℕ) : ℝ) ^ (-z.re) := by
      calc ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re))
          = ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) := by rw [Real.rpow_one]
        _ = ((N + 1 : ℕ) : ℝ) ^ (1 + -(1 + z.re)) := (Real.rpow_add (by positivity) _ _).symm
        _ = ((N + 1 : ℕ) : ℝ) ^ (-z.re) := by congr 1; ring
    calc cubicTheta (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re))
        ≤ ((3 * Real.log 4) * ((N + 1 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) :=
          mul_le_mul_of_nonneg_right hth (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (3 * Real.log 4) * (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re))) := by ring
      _ = (3 * Real.log 4) * ((N + 1 : ℕ) : ℝ) ^ (-z.re) := by rw [hmul]
  -- Deduce `∑' n, ϑ_K(n) / n^(2+z) - thetaSbpError z = Φ_K(1+z) / (1+z)`.
  have htsum_diff :
      (∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cubicTheta (n : ℝ) : ℂ) / (n : ℂ) ^ ((2 : ℂ) + z))) -
        thetaSbpError z = cubicPrimeDirichlet ((1 : ℂ) + z) / ((1 : ℂ) + z) := by
    unfold thetaSbpError
    rw [← hsumm_th.tsum_sub hsumm_err]
    have htend1 := (hsumm_th.sub hsumm_err).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have htend2 : Tendsto (fun N : ℕ =>
        ((∑ n ∈ Finset.Icc 1 N, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
            (n : ℂ) ^ ((1 : ℂ) + z)) -
          (cubicTheta (N : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z))
        atTop (nhds (cubicPrimeDirichlet ((1 : ℂ) + z) / ((1 : ℂ) + z))) := by
      have hPhi_tend : Tendsto (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N, ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) : ℂ) /
            (n : ℂ) ^ ((1 : ℂ) + z)) atTop (nhds (cubicPrimeDirichlet ((1 : ℂ) + z))) := by
        have h0 := hsumm_Phi.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        refine h0.congr fun N => ?_
        have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [Function.comp_apply, hr, Finset.sum_insert (by simp)]
        simp [primeIdealNormCount_zero]
      simpa using (hPhi_tend.sub hbd_tend).div_const ((1 : ℂ) + z)
    refine tendsto_nhds_unique ?_ htend2
    refine htend1.congr fun N => ?_
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Function.comp_apply, hr, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, thetaSbpErrorTerm, sub_zero, zero_add]
    rw [← hsbp_fin N, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp only [hn0, ↓reduceIte]
    ring
  -- Also `∑' n, (if n = 0 then 0 else 1 / n^(1+z)) = riemannZeta (1 + z)`.
  have hzeta_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else (1 : ℂ) / (n : ℂ) ^ ((1 : ℂ) + z)) =
      riemannZeta ((1 : ℂ) + z) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    congr 1; ext n
    by_cases hn : n = 0
    · subst hn; simp [Complex.zero_cpow h1z_ne]
    · simp [hn]
  -- Combine `c(n) / n^(1+z) = ϑ_K(n) / n^(2+z) - 1 / n^(1+z)`.
  have hlhs : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else ((cubicTheta (n : ℝ) / (n : ℝ) - 1 : ℝ) : ℂ)) /
      (n : ℂ) ^ ((1 : ℂ) + z)) =
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else (cubicTheta (n : ℝ) : ℂ) / (n : ℂ) ^ ((2 : ℂ) + z)) -
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else (1 : ℂ) / (n : ℂ) ^ ((1 : ℂ) + z)) := by
    rw [← hsumm_th.tsum_sub hsumm_zeta]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpow : (n : ℂ) ^ ((2 : ℂ) + z) = (n : ℂ) * (n : ℂ) ^ ((1 : ℂ) + z) := by
        rw [show (2 : ℂ) + z = 1 + ((1 : ℂ) + z) by ring, Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
      rw [hpow]
      push_cast
      field_simp [hn_ne, Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)]
  rw [hlhs, hzeta_eq]
  linear_combination htsum_diff

/-- **Convergence of the Newman Integral Sum for `ϑ_K`**:
    `∃ L : ℝ, ∑_{n=1}^N (ϑ_K(n) - n) / n^2 → L` as `N → ∞`. -/
theorem exists_tendsto_sum_cubicTheta_sub_div_sq :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) atTop (nhds L) := by
  let c : ℕ → ℂ := fun n =>
    if n = 0 then 0 else ((cubicTheta (n : ℝ) / (n : ℝ) - 1 : ℝ) : ℂ)
  set M : ℝ := 3 * Real.log 4 + 1
  have hM : 0 ≤ M := by positivity
  have hc0 : c 0 = 0 := by simp [c]
  have hc_bound : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ M := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp only [c]
    rw [ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hnn : 0 ≤ cubicTheta (n : ℝ) / (n : ℝ) := div_nonneg (cubicTheta_nonneg _) hn_pos.le
    have hle : cubicTheta (n : ℝ) / (n : ℝ) ≤ 3 * Real.log 4 :=
      (div_le_iff₀ hn_pos).mpr (cubicTheta_le_three_log4_mul (n : ℝ) hn_pos.le)
    constructor <;> linarith
  -- Analytic continuation function `g(z)` on `{Re(z) > -1/3, F_K(1+z) ≠ 0}`.
  let g : ℂ → ℂ := fun z =>
    (-deriv clearedDedekindZeta ((1 : ℂ) + z) / clearedDedekindZeta ((1 : ℂ) + z) -
      cubicLogDerivDiff ((1 : ℂ) + z) - 1) / ((1 : ℂ) + z) -
    regularRiemannZeta ((1 : ℂ) + z) + thetaSbpError z
  -- Verify `h_ext` for `newman_tauberian_dirichlet`.
  have h_ext : ∀ R : ℝ, 2 ≤ R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∃ g' : ℂ → ℂ,
        (∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ g' z) ∧
        (∀ z : ℂ, 0 < z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
          g' z = ∑' n : ℕ, c n / (n : ℂ) ^ ((1 : ℂ) + z)) ∧
        g' 0 = g 0 := by
    intro R hR
    -- Step 1: Compactness on `{1 + it : t ∈ [-R, R]}` yields `δ ∈ (0, 1/6]` with `clearedDedekindZeta (1+z) ≠ 0`.
    have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hF_cont_line : ContinuousOn (fun t : ℝ => ‖clearedDedekindZeta (1 + (t : ℂ) * I)‖)
        (Set.Icc (-R) R) := by
      refine ContinuousOn.norm fun t _ => ?_
      have hd : DifferentiableAt ℂ clearedDedekindZeta (1 + (t : ℂ) * I) :=
        differentiableOn_clearedDedekindZeta.differentiableAt
          (hU_open.mem_nhds (by change (2 : ℝ) / 3 < (1 + (t : ℂ) * I).re; simp; norm_num))
      have hmap : ContinuousAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) t :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (ContinuousAt.comp (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) hd.continuousAt hmap).continuousWithinAt
    obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩ hF_cont_line
    set η : ℝ := ‖clearedDedekindZeta (1 + (t₀ : ℂ) * I)‖
    have hη_pos : 0 < η :=
      norm_pos_iff.mpr (clearedDedekindZeta_ne_zero_of_re_ge_one (by simp))
    -- Uniform continuity of `clearedDedekindZeta` on the compact rectangle `[5/6, 1] × [-R, R]`.
    set K : Set ℂ := {w : ℂ | (5 : ℝ) / 6 ≤ w.re ∧ w.re ≤ 1 ∧ -R ≤ w.im ∧ w.im ≤ R}
    have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc ((5 : ℝ) / 6) 1 ×ˢ Set.Icc (-R) R) := by
      ext w
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(w.re, w.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨h1, h2, h3, h4⟩
    have hK_comp : IsCompact K := by
      rw [hK_eq]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hF_cont_K : ContinuousOn clearedDedekindZeta K := fun w hw =>
      (differentiableOn_clearedDedekindZeta.differentiableAt
        (hU_open.mem_nhds (by change (2 : ℝ) / 3 < w.re; linarith [hw.1]))).continuousAt.continuousWithinAt
    have huc := hK_comp.uniformContinuousOn_of_continuous hF_cont_K
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (η / 2) (by linarith)
    set δ : ℝ := min (1 / 6) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le_sixth : δ ≤ 1 / 6 := min_le_left _ _
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hF_ne_box : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
        clearedDedekindZeta ((1 : ℂ) + z) ≠ 0 := by
      intro z hz1 hz2 hz3 hz4
      by_cases hre : 0 ≤ z.re
      · exact clearedDedekindZeta_ne_zero_of_re_ge_one (by simp; linarith)
      · have hw_K : (1 : ℂ) + z ∈ K := ⟨by simp; linarith, by simp; linarith, by simp; exact hz3, by simp; exact hz4⟩
        have hw1_K : (1 : ℂ) + (z.im : ℂ) * I ∈ K := ⟨by simp; norm_num, by simp, by simp; exact hz3, by simp; exact hz4⟩
        have hdist : dist ((1 : ℂ) + z) ((1 : ℂ) + (z.im : ℂ) * I) < δ₀ := by
          rw [dist_eq_norm]
          have hsub : ((1 : ℂ) + z) - ((1 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (not_le.mp hre)]
          linarith
        have hdiff_lt := hδ₀ _ hw_K _ hw1_K hdist
        rw [dist_eq_norm] at hdiff_lt
        have hmin_ge : η ≤ ‖clearedDedekindZeta (1 + (z.im : ℂ) * I)‖ :=
          ht₀_min ⟨hz3, hz4⟩
        intro hzero
        rw [hzero, zero_sub, norm_neg] at hdiff_lt
        linarith
    -- Step 2: Differentiability of `g` on `[-δ, R] × [-R, R]`.
    refine ⟨δ, hδ_pos, by linarith, g, ?_, ?_, rfl⟩
    · intro z hz1 hz2 hz3 hz4
      have h1z_gt : (2 : ℝ) / 3 < ((1 : ℂ) + z).re := by simp; linarith
      have h1z_half : (1 : ℝ) / 2 < ((1 : ℂ) + z).re := by simp; linarith
      have h1z_ne : (1 : ℂ) + z ≠ 0 := by
        intro h; have hre := congrArg Complex.re h; simp at hre; linarith
      have hshift : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) + w) z :=
        (differentiableAt_const 1).add differentiableAt_id
      have hF_diff : DifferentiableAt ℂ clearedDedekindZeta ((1 : ℂ) + z) :=
        differentiableOn_clearedDedekindZeta.differentiableAt (hU_open.mem_nhds h1z_gt)
      have hF'_diff : DifferentiableAt ℂ (deriv clearedDedekindZeta) ((1 : ℂ) + z) :=
        (differentiableOn_clearedDedekindZeta.deriv hU_open).differentiableAt (hU_open.mem_nhds h1z_gt)
      have hD_open : IsOpen {w : ℂ | (1 : ℝ) / 2 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hD_diff : DifferentiableAt ℂ cubicLogDerivDiff ((1 : ℂ) + z) :=
        differentiableOn_cubicLogDerivDiff.differentiableAt (hD_open.mem_nhds h1z_half)
      have hE_open : IsOpen {w : ℂ | (-1 : ℝ) < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hE_diff : DifferentiableAt ℂ thetaSbpError z :=
        differentiableOn_thetaSbpError.differentiableAt (hE_open.mem_nhds (by change (-1 : ℝ) < z.re; linarith))
      have h1 : DifferentiableAt ℂ (fun w : ℂ =>
          -deriv clearedDedekindZeta ((1 : ℂ) + w) / clearedDedekindZeta ((1 : ℂ) + w)) z :=
        ((hF'_diff.comp z hshift).neg).div (hF_diff.comp z hshift) (hF_ne_box z hz1 hz2 hz3 hz4)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => cubicLogDerivDiff ((1 : ℂ) + w)) z :=
        hD_diff.comp z hshift
      have h3 : DifferentiableAt ℂ (fun w : ℂ => regularRiemannZeta ((1 : ℂ) + w)) z :=
        (differentiable_regularRiemannZeta _).comp z hshift
      exact (((h1.sub h2).sub (differentiableAt_const 1)).div hshift h1z_ne).sub h3 |>.add hE_diff
    · -- Step 3: Agreement of `g z` with `∑' n, c n / n^(1+z)` on `{0 < z.re}`.
      intro z hz1 _ _ _
      rw [newman_dirichlet_eq_of_re_pos hz1]
      dsimp only [g]
      have hs : 1 < ((1 : ℂ) + z).re := by simp [hz1]
      have h1z_ne1 : (1 : ℂ) + z ≠ 1 := by
        intro h; have hre := congrArg Complex.re h; simp at hre; linarith
      have h1z_ne0 : (1 : ℂ) + z ≠ 0 := by
        intro h; have hre := congrArg Complex.re h; simp at hre; linarith
      have hz_ne0 : z ≠ 0 := by
        intro h; rw [h, Complex.zero_re] at hz1; linarith
      rw [neg_log_deriv_clearedDedekindZeta hs, regularRiemannZeta_of_ne h1z_ne1]
      have hsub1 : (1 : ℂ) + z - 1 = z := by ring
      rw [hsub1]
      field_simp [h1z_ne0, hz_ne0]
      ring
  -- Apply `newman_tauberian_dirichlet`!
  have htendC := newman_tauberian_dirichlet hM hc0 hc_bound (g 0) h_ext
  refine ⟨(g 0).re, ?_⟩
  have htendR := (Complex.continuous_re.tendsto (g 0)).comp htendC
  refine htendR.congr fun N => ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  dsimp only [c]
  rw [ite_eq_right hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp [hn_ne]

/-! ### 4. Prime Ideal Theorem for `K = Q(2^(1/3))`: `ϑ_K(X) ~ X` and `π_K(X) ~ X / log X` -/

/-- **Prime Ideal Theorem (Chebyshev form)**: `ϑ_K(X) / X → 1` as `X → ∞`. -/
theorem tendsto_cubicTheta_div_self :
    Tendsto (fun X : ℝ => cubicTheta X / X) atTop (nhds 1) := by
  obtain ⟨L, hL⟩ := exists_tendsto_sum_cubicTheta_sub_div_sq
  -- Cauchy criterion for the convergent sequence `S_N = ∑_{n=1}^N (ϑ_K(n) - n) / n^2`.
  have hCauchy : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → M ≤ N →
      |∑ n ∈ Finset.Ioc M N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)| < δ := by
    intro δ hδ
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N₀, hN₀⟩ := hL (δ / 2) (by linarith)
    refine ⟨max N₀ 1, fun M N hM hMN => ?_⟩
    have hM0 : N₀ ≤ M := le_trans (le_max_left _ _) hM
    have hN0 : N₀ ≤ N := le_trans hM0 hMN
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hsplit : (∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) -
        (∑ n ∈ Finset.Icc 1 M, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) =
        ∑ n ∈ Finset.Ioc M N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]
        intro k h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [← hsplit]
    have dM := hN₀ M hM0
    have dN := hN₀ N hN0
    rw [Real.dist_eq] at dM dN
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) L
      (∑ n ∈ Finset.Icc 1 M, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2))
    rw [abs_sub_comm L] at htri
    linarith
  -- Step 1: Upper bound: for every `ε ∈ (0, 1)`, eventually `cubicTheta m ≤ (1 + 2*ε) * m`.
  have hupper : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      cubicTheta (m : ℝ) ≤ (1 + 2 * ε) * (m : ℝ) := by
    intro ε hε hε1
    set δ : ℝ := ε ^ 2 / (4 * (1 + ε) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₀, hN₀⟩ := hCauchy δ hδ_pos
    refine ⟨max N₀ (Nat.ceil (4 / ε) + 2), fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hm_N0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_large : 4 / ε + 2 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (4 / ε) + 2 ≤ m := le_trans (le_max_right _ _) hm
      have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 / ε) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    set N : ℕ := ⌊(1 + ε) * (m : ℝ)⌋₊
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 4 / ε := by positivity
      linarith
    have hN_gt : (1 + ε) * (m : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have hN_le : (N : ℝ) ≤ (1 + ε) * (m : ℝ) := Nat.floor_le (by positivity)
    have hεm : 4 ≤ ε * (m : ℝ) := by
      have h1 : 4 / ε ≤ (m : ℝ) := by linarith
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hcard : ε * (m : ℝ) / 2 ≤ ((N - m : ℕ) : ℝ) := by
      have hMN : m ≤ N := by
        have : (m : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hMN]
      linarith
    have hMN : m ≤ N := by
      have : (m : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hterm_ge : ∀ n ∈ Finset.Ioc m N,
        ε / ((1 + ε) ^ 2 * (m : ℝ)) ≤ (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      intro n hn
      have hn1 : m < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ N := (Finset.mem_Ioc.mp hn).2
      have hth_ge : (1 + 2 * ε) * (m : ℝ) ≤ cubicTheta (n : ℝ) :=
        le_trans (le_of_lt hlt) (cubicTheta_mono (by exact_mod_cast (le_of_lt hn1)))
      have hn_le : (n : ℝ) ≤ (1 + ε) * (m : ℝ) := le_trans (by exact_mod_cast hn2) hN_le
      have hnum : ε * (m : ℝ) ≤ cubicTheta (n : ℝ) - (n : ℝ) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hden : (n : ℝ) ^ 2 ≤ ((1 + ε) * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hn_pos.le hn_le 2
      calc ε / ((1 + ε) ^ 2 * (m : ℝ))
          = (ε * (m : ℝ)) / ((1 + ε) * (m : ℝ)) ^ 2 := by
            field_simp [hm_pos.ne', (show (1 + ε : ℝ) ≠ 0 by linarith)]
        _ ≤ (cubicTheta (n : ℝ) - (n : ℝ)) / ((1 + ε) * (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (cubicTheta (n : ℝ) - (n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith [mul_pos hε hm_pos]) (by positivity) hden
    have hsum_ge : δ * 2 ≤ ∑ n ∈ Finset.Ioc m N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      calc δ * 2 = (ε * (m : ℝ) / 2) * (ε / ((1 + ε) ^ 2 * (m : ℝ))) := by
            dsimp only [δ]; field_simp [hm_pos.ne', (show (1 + ε : ℝ) ≠ 0 by linarith)]; ring
        _ ≤ ((N - m : ℕ) : ℝ) * (ε / ((1 + ε) ^ 2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ∑ _n ∈ Finset.Ioc m N, ε / ((1 + ε) ^ 2 * (m : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ioc m N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_ge
    have hcau := hN₀ m N hm_N0 hMN
    have hlt_abs : ∑ n ∈ Finset.Ioc m N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) < δ :=
      lt_of_le_of_lt (le_abs_self _) hcau
    linarith
  -- Step 2: Lower bound: for every `ε ∈ (0, 1/2)`, eventually `(1 - 2*ε) * m ≤ cubicTheta m`.
  have hlower : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      (1 - 2 * ε) * (m : ℝ) ≤ cubicTheta (m : ℝ) := by
    intro ε hε hεhalf
    set δ : ℝ := ε ^ 2 / 4
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₀, hN₀⟩ := hCauchy δ hδ_pos
    refine ⟨max (2 * N₀ + 2) (Nat.ceil (4 / ε) + 4), fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hm_large : 4 / ε + 4 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (4 / ε) + 4 ≤ m := le_trans (le_max_right _ _) hm
      have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 / ε) : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 4 / ε := by positivity
      linarith
    set K : ℕ := ⌊(1 - ε) * (m : ℝ)⌋₊
    have hK_le : (K : ℝ) ≤ (1 - ε) * (m : ℝ) := Nat.floor_le (by nlinarith)
    have hK_gt : (1 - ε) * (m : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
    have hεm : 4 ≤ ε * (m : ℝ) := by
      have h2 := (div_le_iff₀ hε).mp (by linarith : 4 / ε ≤ (m : ℝ))
      linarith
    have hK_N0 : N₀ ≤ K := by
      have hm_N0 : 2 * N₀ + 2 ≤ m := le_trans (le_max_left _ _) hm
      have h1 : (N₀ : ℝ) ≤ (K : ℝ) := by
        have hmR : 2 * (N₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_N0
        nlinarith
      exact_mod_cast h1
    have hKm : K ≤ m := by
      have : (K : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast this
    have hcard : ε * (m : ℝ) / 2 ≤ ((m - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub hKm]; linarith
    have hterm_le : ∀ n ∈ Finset.Ioc K m,
        (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) ≤ -(ε / (m : ℝ)) := by
      intro n hn
      have hn1 : K < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ m := (Finset.mem_Ioc.mp hn).2
      have hth_le : cubicTheta (n : ℝ) ≤ (1 - 2 * ε) * (m : ℝ) :=
        le_trans (cubicTheta_mono (by exact_mod_cast hn2)) (le_of_lt hlt)
      have hn_ge : (1 - ε) * (m : ℝ) ≤ (n : ℝ) := by
        have h1 : (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hnum : cubicTheta (n : ℝ) - (n : ℝ) ≤ -(ε * (m : ℝ)) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hden : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ hn_pos.le (by exact_mod_cast hn2) 2
      have h1 : (ε * (m : ℝ)) / (m : ℝ) ^ 2 ≤ (-(cubicTheta (n : ℝ) - (n : ℝ))) / (n : ℝ) ^ 2 := by
        calc (ε * (m : ℝ)) / (m : ℝ) ^ 2
            ≤ (-(cubicTheta (n : ℝ) - (n : ℝ))) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (-(cubicTheta (n : ℝ) - (n : ℝ))) / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by linarith [mul_pos hε hm_pos]) (by positivity) hden
      have hrew1 : (ε * (m : ℝ)) / (m : ℝ) ^ 2 = ε / (m : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hrew1, neg_div] at h1
      linarith
    have hsum_le : ∑ n ∈ Finset.Ioc K m, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) ≤ -(δ * 2) := by
      calc ∑ n ∈ Finset.Ioc K m, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)
          ≤ ∑ _n ∈ Finset.Ioc K m, -(ε / (m : ℝ)) := Finset.sum_le_sum hterm_le
        _ = -(((m - K : ℕ) : ℝ) * (ε / (m : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
        _ ≤ -((ε * (m : ℝ) / 2) * (ε / (m : ℝ))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ = -(δ * 2) := by dsimp only [δ]; field_simp [hm_pos.ne']; ring
    have hcau := hN₀ K m hK_N0 hKm
    have hgt_neg : -δ < ∑ n ∈ Finset.Ioc K m, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) :=
      (abs_lt.mp hcau).1
    linarith
  -- Step 3: Combine upper and lower bounds for real `X → ∞`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_half : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := hupper η hη_pos (by linarith)
  obtain ⟨M₂, hM₂⟩ := hlower η hη_pos hη_half
  refine ⟨max (max (M₁ : ℝ) (M₂ : ℝ)) (4 / η + 2), fun X hX => ?_⟩
  have hX_pos : 0 < X := by
    have : 4 / η + 2 ≤ X := le_trans (le_max_right _ _) hX
    have : (0 : ℝ) < 4 / η := by positivity
    linarith
  set m : ℕ := ⌊X⌋₊
  have hm_le : (m : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hm_gt : X - 1 < (m : ℝ) := Nat.sub_one_lt_floor X
  have hm1 : M₁ ≤ m := by
    have h1 : (M₁ : ℝ) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    exact Nat.le_floor h1
  have hm2 : M₂ ≤ m := by
    have h1 : (M₂ : ℝ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    exact Nat.le_floor h1
  have hth_eq : cubicTheta X = cubicTheta (m : ℝ) := by
    unfold cubicTheta; rw [Nat.floor_natCast]
  have h1_div_X : 1 / X ≤ η / 4 := by
    have h1 : 4 / η ≤ X := by linarith [le_trans (le_max_right _ _) hX]
    rw [div_le_div_iff₀ hX_pos (by norm_num)]
    have := (div_le_iff₀ hη_pos).mp h1
    linarith
  rw [Real.dist_eq, abs_lt, hth_eq]
  have hup := hM₁ m hm1
  have hlo := hM₂ m hm2
  have hup_div : cubicTheta (m : ℝ) / X ≤ 1 + 2 * η := by
    rw [div_le_iff₀ hX_pos]
    calc cubicTheta (m : ℝ) ≤ (1 + 2 * η) * (m : ℝ) := hup
      _ ≤ (1 + 2 * η) * X := mul_le_mul_of_nonneg_left hm_le (by linarith)
  have hlo_div : 1 - 3 * η ≤ cubicTheta (m : ℝ) / X := by
    rw [le_div_iff₀ hX_pos]
    have h1 : (1 - 2 * η) * (X - 1) ≤ (1 - 2 * η) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hm_gt) (by linarith)
    have h2 : 1 ≤ η * X := by
      have : 4 / η ≤ X := by linarith [le_trans (le_max_right _ _) hX]
      have := (div_le_iff₀ hη_pos).mp this
      linarith
    nlinarith [hlo, h1, h2]
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  constructor <;> linarith

/-- **Prime Ideal Theorem for `K = Q(2^(1/3))` (Heath-Brown 2001, equation (2.3))**:
    `π_K(X) / (X / log X) → 1` as `X → ∞`. -/
theorem tendsto_cubicPi_div_x_div_log :
    Tendsto (fun X : ℝ => cubicPi X / (X / Real.log X)) atTop (nhds 1) := by
  have hth := tendsto_cubicTheta_div_self
  rw [Metric.tendsto_atTop] at hth ⊢
  intro ε hε
  set δ : ℝ := min (ε / 10) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ ε / 10 := min_le_left _ _
  have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨X₀, hX₀⟩ := hth δ hδ_pos
  -- Choose `X₁` large enough so that `X^(1 - δ) ≤ X / (log X)^2` and `X^(1 - δ) ≥ 2` and `X ≥ X₀`.
  have hpow_log : Tendsto (fun X : ℝ => (Real.log X) ^ 2 / X ^ δ) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 2 by linarith)
    have h2 : Tendsto (fun X : ℝ => Real.log X / X ^ (δ / 2)) atTop (nhds 0) := h1.tendsto_div_nhds_zero
    have hsq := h2.pow 2
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with X hX
    rw [div_pow, ← Real.rpow_natCast (X ^ (δ / 2)) 2, ← Real.rpow_mul (by linarith)]
    congr 2; ring
  rw [Metric.tendsto_atTop] at hpow_log
  obtain ⟨X₁, hX₁⟩ := hpow_log δ hδ_pos
  refine ⟨max (max X₀ X₁) 16, fun X hX => ?_⟩
  have hX_X0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_X1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  -- Elementary bounds: `ϑ_K(X) / log X ≤ π_K(X) ≤ 3 * X^(1-δ) + ϑ_K(X) / ((1 - δ) * log X)`.
  have hlow_pi : cubicTheta X / Real.log X ≤ cubicPi X := by
    rw [div_le_iff₀ hlog_pos]
    unfold cubicTheta cubicPi
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_le : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hX_pos.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hn_le) (Nat.cast_nonneg _)
  set Y : ℝ := X ^ (1 - δ)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hX_pos _
  have hY_le_X : Y ≤ X := by
    dsimp only [Y]
    calc X ^ (1 - δ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hlogY : Real.log Y = (1 - δ) * Real.log X := by
    dsimp only [Y]; rw [Real.log_rpow hX_pos]
  have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; nlinarith
  have hup_pi : cubicPi X ≤ cubicPi Y + cubicTheta X / ((1 - δ) * Real.log X) := by
    have hsplit : cubicPi X = cubicPi Y +
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, (primeIdealNormCount n : ℝ) := by
      unfold cubicPi
      have hunion : Finset.Icc 1 ⌊X⌋₊ = Finset.Icc 1 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊ := by
        have hfl : ⌊Y⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hY_le_X
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 ⌊Y⌋₊) (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊) := by
        rw [Finset.disjoint_left]
        intro k h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    gcongr
    rw [le_div_iff₀ (by nlinarith)]
    rw [Finset.sum_mul]
    have hsub_le : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, (primeIdealNormCount n : ℝ) * ((1 - δ) * Real.log X) ≤
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn_gtY : Y < (n : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1
      rw [← hlogY]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hY_pos (le_of_lt hn_gtY)) (Nat.cast_nonneg _)
    refine le_trans hsub_le ?_
    unfold cubicTheta
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
    · intro n hn
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
      exact ⟨by omega, hn.2⟩
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
  -- Crude bound `cubicPi Y ≤ cubicTheta Y / Real.log 2 ≤ (3 * log 4 / log 2) * Y = 6 * Y`.
  have hpiY_le : cubicPi Y ≤ 6 * Y := by
    have h1 : cubicPi Y * Real.log 2 ≤ cubicTheta Y := by
      unfold cubicPi cubicTheta
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hn1 : n = 1
      · subst hn1; simp [primeIdealNormCount_one]
      · have hge2 : (2 : ℝ) ≤ (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 2 ≤ n by omega)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hge2) (Nat.cast_nonneg _)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hthY := cubicTheta_le_three_log4_mul Y hY_pos.le
    rw [hlog4] at hthY
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  -- Bound `Y * log X / X = log X / X^δ ≤ δ`.
  have hY_ratio : 6 * Y / (X / Real.log X) ≤ 6 * δ := by
    have hpl := hX₁ X hX_X1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpl
    have hlog_ge1 : 1 ≤ Real.log X := by
      have : Real.exp 1 ≤ X := by
        have := Real.exp_one_lt_d9
        linarith
      exact (Real.le_log_iff_exp_le hX_pos).mpr this
    have hlog_le_sq : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
    have hrat : Y / (X / Real.log X) = Real.log X / X ^ δ := by
      dsimp only [Y]
      rw [Real.rpow_sub hX_pos, Real.rpow_one]
      field_simp [hX_pos.ne', (Real.rpow_pos_of_pos hX_pos δ).ne']
    rw [mul_div_assoc, hrat]
    have h1 : Real.log X / X ^ δ ≤ (Real.log X) ^ 2 / X ^ δ :=
      div_le_div_of_nonneg_right hlog_le_sq (Real.rpow_nonneg hX_pos.le _)
    linarith
  -- Combine with `|cubicTheta X / X - 1| < δ`.
  have hth_X := hX₀ X hX_X0
  rw [Real.dist_eq, abs_lt] at hth_X
  have hrew : cubicTheta X / Real.log X / (X / Real.log X) = cubicTheta X / X := by
    field_simp [hX_pos.ne', hlog_pos.ne']
  have hlow_rat : 1 - δ < cubicPi X / (X / Real.log X) := by
    have h1 : cubicTheta X / X ≤ cubicPi X / (X / Real.log X) := by
      rw [← hrew]
      exact div_le_div_of_nonneg_right hlow_pi (by positivity)
    linarith [hth_X.1, h1]
  have hup_rat : cubicPi X / (X / Real.log X) ≤ 6 * δ + (cubicTheta X / X) / (1 - δ) := by
    have h1 : cubicPi X / (X / Real.log X) ≤
        (6 * Y + cubicTheta X / ((1 - δ) * Real.log X)) / (X / Real.log X) :=
      div_le_div_of_nonneg_right (by linarith [hup_pi, hpiY_le]) (by positivity)
    have h2 : (6 * Y + cubicTheta X / ((1 - δ) * Real.log X)) / (X / Real.log X) =
        6 * Y / (X / Real.log X) + (cubicTheta X / X) / (1 - δ) := by
      field_simp [hX_pos.ne', hlog_pos.ne', (show (1 - δ : ℝ) ≠ 0 by linarith)]
    linarith [h1, h2, hY_ratio]
  have hup_fin : 6 * δ + (cubicTheta X / X) / (1 - δ) < 1 + ε := by
    have hfrac : (cubicTheta X / X) / (1 - δ) < (1 + δ) / (1 - δ) :=
      div_lt_div_of_pos_right (by linarith [hth_X.2]) (by linarith)
    have hbound : (1 + δ) / (1 - δ) ≤ 1 + 3 * δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hδ_q]
    linarith [hδ_le, hfrac, hbound]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end HeathBrown2001
