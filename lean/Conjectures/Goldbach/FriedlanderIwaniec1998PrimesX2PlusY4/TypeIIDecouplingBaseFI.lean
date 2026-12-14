import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.HarmanWindowReductionFI

/-!
# Type II Decoupling Infrastructure for Friedlander-Iwaniec (1998)

Provides the clean combinatorial and analytic building blocks needed to decouple both
`buchstabTerm Δ N V u` and `harmanBoundary z₀ A V` into dyadic Type II bilinear boxes:
1. `PrimeFactoredCoeff Y D₀ D₁ α`: unified prime-top factorization `d = d₀ * p` (`p > Y` prime
   in a single interval `[L d₀, R d₀]`), satisfied by both prime indicators `1_{p ∈ [D₀, D₁]}`
   and non-smooth Harman boundary weights `(-μ(d)) * 1_{d ∈ B_{j,r}, P⁺(d) > Y}` and
   `1_{d ∈ B_{j,r}, P⁺(d) > Y}`.
2. `TypeIIBoxBoundFI`: the single clean dyadic Type II bilinear cancellation predicate on
   `[D₀, D₁] × [M₀, M₁]` with `PrimeFactoredCoeff Y D₀ D₁ α` and arbitrary `|β m| ≤ 1`.
3. Universal `fiCompWeight` multiple upper bound `sum_fiCompWeight_mul_le` (no additive tail!)
   and divisor-harmonic bound `sum_divisors_div_le`.
4. Geometric short-interval partitioning `geomBlockPts` and dyadic splitting `dyadicPts`.
5. Rankin's trick `sum_harmanBoundary_smooth_fiLocalDensity_le` killing all `Y`-smooth
   boundary moduli (`maxPrimeFac d ≤ exp((log x)^(2/3))`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: `maxPrimeFac`, `PrimeFactoredCoeff`, and `TypeIIBoxBoundFI` -/

/-- Largest prime factor of `n` (returning `0` for `n ≤ 1`). -/
def maxPrimeFac (n : ℕ) : ℕ :=
  n.primeFactors.sup id

lemma maxPrimeFac_le_of_dvd {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ maxPrimeFac n :=
  Finset.le_sup (f := id) hp

lemma maxPrimeFac_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFac n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := by
    refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  simpa [maxPrimeFac, hmax] using hp

lemma maxPrimeFac_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFac n).Prime :=
  (Nat.mem_primeFactors.mp (maxPrimeFac_mem_primeFactors hn)).1

lemma maxPrimeFac_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFac n ∣ n :=
  (Nat.mem_primeFactors.mp (maxPrimeFac_mem_primeFactors hn)).2.1

lemma maxPrimeFac_le_iff {n Y : ℕ} :
    maxPrimeFac n ≤ Y ↔ ∀ p ∈ n.primeFactors, p ≤ Y := by
  unfold maxPrimeFac
  exact Finset.sup_le_iff

lemma maxPrimeFac_mul_prime_of_gt {d₀ p : ℕ} (hd₀ : 1 ≤ d₀) (hp : p.Prime)
    (hgt : ∀ q ∈ d₀.primeFactors, q < p) :
    maxPrimeFac (d₀ * p) = p := by
  have hne : d₀ * p ≠ 0 := mul_ne_zero (by omega) hp.ne_zero
  have hpf : (d₀ * p).primeFactors = d₀.primeFactors ∪ {p} := by
    rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors]
  apply le_antisymm
  · rw [maxPrimeFac_le_iff, hpf]
    intro q hq
    rcases Finset.mem_union.mp hq with hq0 | hqp
    · exact le_of_lt (hgt q hq0)
    · rw [Finset.mem_singleton.mp hqp]
  · exact maxPrimeFac_le_of_dvd (by rw [hpf]; exact Finset.mem_union_right _ (Finset.mem_singleton_self p))

lemma minFac_mul_prime_of_gt {d₀ p : ℕ} (hd₀ : 2 ≤ d₀) (hp : p.Prime)
    (hgt : ∀ q ∈ d₀.primeFactors, q < p) :
    (d₀ * p).minFac = d₀.minFac := by
  have hm_pr : d₀.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : d₀.minFac ∣ d₀ := Nat.minFac_dvd d₀
  have hm_mem : d₀.minFac ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hm_pr, hm_dvd, by omega⟩
  have hm_lt_p : d₀.minFac < p := hgt d₀.minFac hm_mem
  have hdp_ne1 : d₀ * p ≠ 1 := by have := hp.two_le; nlinarith
  have hdp_pr : (d₀ * p).minFac.Prime := Nat.minFac_prime hdp_ne1
  have hle1 : (d₀ * p).minFac ≤ d₀.minFac :=
    Nat.minFac_le_of_dvd hm_pr.two_le (dvd_mul_of_dvd_left hm_dvd p)
  have hle2 : d₀.minFac ≤ (d₀ * p).minFac := by
    rcases hdp_pr.dvd_mul.mp (Nat.minFac_dvd (d₀ * p)) with h1 | h2
    · exact Nat.minFac_le_of_dvd hdp_pr.two_le h1
    · have heq : (d₀ * p).minFac = p := (hp.eq_one_or_self_of_dvd _ h2).resolve_left hdp_pr.ne_one
      omega
  omega

/-- A coefficient function `α : ℕ → ℝ` supported on odd squarefree `d ∈ [D₀, D₁]` that admits a
unique prime-top factorization `d = d₀ * p` with `p > Y` prime running over a single interval
`[L d₀, R d₀]` for each odd squarefree base `d₀ ≤ D₁`, with `|c d₀| ≤ 1`.
Both prime indicators `1_{p ∈ [D₀, D₁]}` and non-smooth Harman boundary weights satisfy this. -/
structure PrimeFactoredCoeff (Y D₀ D₁ : ℕ) (α : ℕ → ℝ) : Type where
  supp : ∀ d, α d ≠ 0 → D₀ ≤ d ∧ d ≤ D₁ ∧ Squarefree d ∧ Odd d
  bound : ∀ d, |α d| ≤ 1
  base : Finset ℕ
  base_spec : ∀ d₀ ∈ base, 1 ≤ d₀ ∧ d₀ ≤ D₁ ∧ Squarefree d₀ ∧ Odd d₀
  c : ℕ → ℝ
  c_bound : ∀ d₀ ∈ base, |c d₀| ≤ 1
  L : ℕ → ℕ
  R : ℕ → ℕ
  L_gt_Y : ∀ d₀ ∈ base, Y < L d₀
  L_gt_fac : ∀ d₀ ∈ base, ∀ q ∈ d₀.primeFactors, q < L d₀
  R_le : ∀ d₀ ∈ base, d₀ * R d₀ ≤ D₁
  eq_sum : ∀ d : ℕ, α d =
    ∑ d₀ ∈ base, c d₀ *
      if d₀ ∣ d ∧ (d / d₀).Prime ∧ L d₀ ≤ d / d₀ ∧ d / d₀ ≤ R d₀ then 1 else 0

/-- Clean dyadic Type II bilinear box cancellation hypothesis on `[D₀, D₁] × [M₀, M₁]`
for all `PrimeFactoredCoeff` sequences `α` (with smoothness cutoff `Y = ⌊exp((log x)^(2/3))⌋₊`)
and arbitrary bounded `|β m| ≤ 1`. -/
def TypeIIBoxBoundFI : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
    ∃ X_box : ℝ, 16 ≤ X_box ∧
      ∀ x : ℝ, X_box ≤ x →
        ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
          ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
          D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
          1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
          D₁ * M₁ ≤ ⌊x⌋₊ →
          x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
          PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
          (∀ m, |β m| ≤ 1) →
          |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
              α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
            x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20

/-! ### Section 2: Universal `fiCompWeight` Multiple Bound and Divisor-Harmonic Bound -/

/-- Submultiplicativity of `fiModelWeight`: for all `a, b : ℕ`,
`fiModelWeight (a * b) ≤ fiModelWeight a * fiModelWeight b`. -/
lemma fiModelWeight_mul_le (a b : ℕ) :
    fiModelWeight (a * b) ≤ fiModelWeight a * fiModelWeight b := by
  by_cases ha : a = 0
  · subst ha; simp [fiModelWeight_zero]
  by_cases hb : b = 0
  · subst hb; simp [fiModelWeight_zero]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  unfold fiModelWeight
  rw [if_neg hab, if_neg ha, if_neg hb]
  by_cases hall : ∀ q ∈ (a * b).primeFactors, q % 4 = 1
  · have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
    have ha1 : ∀ q ∈ a.primeFactors, q % 4 = 1 :=
      fun q hq => hall q (hpf ▸ Finset.mem_union_left _ hq)
    have hb1 : ∀ q ∈ b.primeFactors, q % 4 = 1 :=
      fun q hq => hall q (hpf ▸ Finset.mem_union_right _ hq)
    rw [if_pos hall, if_pos ha1, if_pos hb1, ← pow_add]
    have hcard : (a * b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card := by
      rw [hpf]; exact Finset.card_union_le _ _
    exact Nat.pow_le_pow_right (by norm_num) hcard
  · rw [if_neg hall]; exact Nat.zero_le _

lemma fiModelWeight_le_divisors_card (n : ℕ) : fiModelWeight n ≤ n.divisors.card := by
  by_cases hn : n = 0
  · subst hn; simp [fiModelWeight_zero]
  unfold fiModelWeight
  rw [if_neg hn]
  split_ifs
  · rw [Nat.card_divisors hn]
    have h1 : ∏ p ∈ n.primeFactors, 2 ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hpd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
      have hpos : 0 < n.factorization p := (hp_pr.dvd_iff_one_le_factorization hn).mp hpd
      omega
    simpa [Finset.prod_const] using h1
  · exact Nat.zero_le _

/-- Pointwise submultiplicativity of `fiCompWeight`:
`fiCompWeight (a * m) ≤ (fiModelWeight a : ℝ) * (a : ℝ)^(-1/4) * fiCompWeight m`. -/
lemma fiCompWeight_mul_le {a m : ℕ} (ha : 1 ≤ a) :
    fiCompWeight (a * m) ≤ (fiModelWeight a : ℝ) * (a : ℝ) ^ (-(1 : ℝ) / 4) * fiCompWeight m := by
  by_cases hm : m = 0
  · subst hm; simp [fiCompWeight_zero]
  have hm1 : 1 ≤ m := by omega
  have ham1 : 1 ≤ a * m := Nat.mul_pos ha hm1
  rw [fiCompWeight_of_pos ham1, fiCompWeight_of_pos hm1]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpow : ((a * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) =
      (a : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [Nat.cast_mul, Real.mul_rpow ha_pos.le hm_pos.le]
  rw [hpow]
  have hmw : (fiModelWeight (a * m) : ℝ) ≤ (fiModelWeight a : ℝ) * (fiModelWeight m : ℝ) := by
    exact_mod_cast fiModelWeight_mul_le a m
  have hC_nn : 0 ≤ 3 * fiIntegral / Real.pi := by
    have := fiIntegral_pos; have := Real.pi_pos; positivity
  calc (3 * fiIntegral / Real.pi) * (fiModelWeight (a * m) : ℝ) *
          ((a : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 4))
      ≤ (3 * fiIntegral / Real.pi) * ((fiModelWeight a : ℝ) * (fiModelWeight m : ℝ)) *
          ((a : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hmw hC_nn
    _ = (fiModelWeight a : ℝ) * (a : ℝ) ^ (-(1 : ℝ) / 4) *
          ((3 * fiIntegral / Real.pi) * (fiModelWeight m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 4)) := by
        ring

/-- Clean total bound on `∑_{m=1}^M fiCompWeight m ≤ 200 * M^(3/4)` for all `M ≥ 1`. -/
lemma sum_fiCompWeight_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, fiCompWeight m ≤ 200 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have h1 := abs_sum_fiCompWeight_dvd_sub_main_le (x := (M : ℝ)) (d := 1) hM1 le_rfl odd_one squarefree_one
  have hfl : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
  rw [hfl, Nat.div_one] at h1
  simp only [one_mul, fiLocalDensity_one, one_mul, rho_one, Nat.divisors_one, Finset.card_singleton,
    Nat.cast_one, Real.sqrt_one, div_one, mul_one] at h1
  have hub := (abs_le.mp h1).2
  have hms : fiMainScale (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := by
    unfold fiMainScale
    have hI : fiIntegral ≤ 1 := fiIntegral_le_one
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hrat : 4 / Real.pi ^ 2 * fiIntegral ≤ 1 := by
      have h1 : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi2
      nlinarith [fiIntegral_pos]
    calc (4 / Real.pi ^ 2) * fiIntegral * (M : ℝ) ^ ((3 : ℝ) / 4)
        ≤ 1 * (M : ℝ) ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (M : ℝ) ^ ((3 : ℝ) / 4) := one_mul _
  have hlog : Real.log (M : ℝ) + 1 ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_pos ((1 : ℝ) / 2))
    rw [Real.log_rpow hM_pos] at h2
    have h3 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hM1 (by norm_num)
    linarith
  have hprod : (M : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (M : ℝ) + 1) ≤ 4 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (M : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (M : ℝ) + 1)
        ≤ (M : ℝ) ^ ((1 : ℝ) / 4) * (4 * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * ((M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = 4 * (M : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hM_pos]; norm_num
  have hM34 : (1 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hM1 (by norm_num)
  linarith

/-- **Universal `fiCompWeight` Multiple Upper Bound** (with ZERO additive tail term!):
for all `N : ℕ` and `a ≥ 1`,
`∑_{m=1}^{N/a} fiCompWeight (a * m) ≤ 200 * (fiModelWeight a / a) * N^(3/4)`. -/
lemma sum_fiCompWeight_mul_le (N a : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Icc 1 (N / a), fiCompWeight (a * m) ≤
      200 * ((fiModelWeight a : ℝ) / (a : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  by_cases hq : N / a = 0
  · rw [hq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have hq1 : 1 ≤ N / a := Nat.pos_of_ne_zero hq
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hq_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos]
    exact_mod_cast Nat.div_mul_le_self N a
  have hpow : (a : ℝ) ^ (-(1 : ℝ) / 4) * ((N / a : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤
      (N : ℝ) ^ ((3 : ℝ) / 4) / (a : ℝ) := by
    calc (a : ℝ) ^ (-(1 : ℝ) / 4) * ((N / a : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (a : ℝ) ^ (-(1 : ℝ) / 4) * ((N : ℝ) / (a : ℝ)) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le (by norm_num)) (by positivity)
      _ = (a : ℝ) ^ (-(1 : ℝ) / 4) * ((N : ℝ) ^ ((3 : ℝ) / 4) / (a : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [Real.div_rpow (Nat.cast_nonneg N) ha_pos.le]
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) * ((a : ℝ) ^ (-(1 : ℝ) / 4) * ((a : ℝ) ^ ((3 : ℝ) / 4))⁻¹) := by ring
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) * ((a : ℝ) ^ (-(1 : ℝ) / 4) * (a : ℝ) ^ (-(3 : ℝ) / 4)) := by
          rw [← Real.rpow_neg ha_pos.le]; ring_nf
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add ha_pos]; norm_num
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) / (a : ℝ) := by
          rw [Real.rpow_neg_one]; ring
  calc ∑ m ∈ Finset.Icc 1 (N / a), fiCompWeight (a * m)
      ≤ ∑ m ∈ Finset.Icc 1 (N / a),
          ((fiModelWeight a : ℝ) * (a : ℝ) ^ (-(1 : ℝ) / 4) * fiCompWeight m) :=
        Finset.sum_le_sum (fun m _ => fiCompWeight_mul_le ha)
    _ = (fiModelWeight a : ℝ) * (a : ℝ) ^ (-(1 : ℝ) / 4) *
          (∑ m ∈ Finset.Icc 1 (N / a), fiCompWeight m) := by
        rw [← Finset.mul_sum]
    _ ≤ (fiModelWeight a : ℝ) * (a : ℝ) ^ (-(1 : ℝ) / 4) *
          (200 * ((N / a : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (sum_fiCompWeight_Icc_le (N / a) hq1) (by positivity)
    _ = 200 * (fiModelWeight a : ℝ) * ((a : ℝ) ^ (-(1 : ℝ) / 4) * ((N / a : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
        ring
    _ ≤ 200 * (fiModelWeight a : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 200 * ((fiModelWeight a : ℝ) / (a : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 4) := by ring

/-- Elementary divisor-harmonic bound: `∑_{d=1}^N τ(d) / d ≤ (Real.log N + 1)^2` for `N ≥ 1`. -/
lemma sum_divisors_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 2 := by
  have h1 : ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ d.divisors, (1 : ℝ) / ((a : ℝ) * ((d / a : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl; intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hinner : ∑ a ∈ d.divisors, (1 : ℝ) / ((a : ℝ) * ((d / a : ℕ) : ℝ)) =
        ∑ _a ∈ d.divisors, (1 : ℝ) / (d : ℝ) := by
      apply Finset.sum_congr rfl; intro a ha
      have had : a ∣ d := (Nat.mem_divisors.mp ha).1
      have hmul : a * (d / a) = d := Nat.mul_div_cancel' had
      rw [← Nat.cast_mul, hmul]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ d.divisors, (1 : ℝ) / ((a : ℝ) * ((d / a : ℕ) : ℝ)) ≤
      ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    let S := (Finset.Icc 1 N).sigma (fun d => d.divisors)
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmaps : ∀ x ∈ S, f x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
      rcases Nat.mem_divisors.mp ha with ⟨had, _⟩
      have ha1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos had (by omega)
      have haN : x.2 ≤ N := le_trans (Nat.le_of_dvd (by omega) had) hdN
      have hb1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) had) ha1
      have hbN : x.1 / x.2 ≤ N := le_trans (Nat.div_le_self _ _) hdN
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩
    have hinj : Set.InjOn f (↑S : Set _) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1_eq : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have h2_eq : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd heq
      have hd1 : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hx₁)).2).1
      have hd2 : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hx₂)).2).1
      have hfst : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2_eq, h1_eq]
      cases x₁; cases x₂; simp only at hfst h1_eq; subst hfst; subst h1_eq; rfl
    have hsig : ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ d.divisors, (1 : ℝ) / ((a : ℝ) * ((d / a : ℕ) : ℝ)) =
        ∑ x ∈ S, (1 : ℝ) / ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ)) :=
      (Finset.sum_sigma (Finset.Icc 1 N) (fun d => d.divisors)
        (fun x => (1 : ℝ) / ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ)))).symm
    rw [hsig]
    calc ∑ x ∈ S, (1 : ℝ) / ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ))
        = ∑ ab ∈ S.image f, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
          (Finset.sum_image (f := fun ab : ℕ × ℕ => (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)))
            (fun a ha b hb h => hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
      _ ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
  have h3 : ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
      (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  have h4 := sum_Icc_one_div_le_log_add_one N hN
  have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ)
      ≤ (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by linarith
    _ ≤ (Real.log (N : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hnn h4 2

/-! ### Section 3: Geometric Short-Interval and Dyadic Partition Helpers -/

/-- Geometric partition points on `[a, b]` with step ratio `1 + η`:
`geomPt a b η k = min b ⌊a * (1 + η)^k⌋₊`. -/
noncomputable def geomPt (a b : ℕ) (η : ℝ) (k : ℕ) : ℕ :=
  min b ⌊(a : ℝ) * (1 + η) ^ k⌋₊

lemma geomPt_zero {a b : ℕ} {η : ℝ} (hab : a ≤ b) : geomPt a b η 0 = a := by
  unfold geomPt; simp [Nat.floor_natCast, hab]

lemma geomPt_mono {a b : ℕ} {η : ℝ} (hη : 0 ≤ η) : Monotone (geomPt a b η) := by
  intro j k hjk
  unfold geomPt
  apply min_le_min le_rfl
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hjk) (Nat.cast_nonneg a)

lemma geomPt_le_b (a b : ℕ) (η : ℝ) (k : ℕ) : geomPt a b η k ≤ b := min_le_left _ _

lemma a_le_geomPt {a b : ℕ} {η : ℝ} (hab : a ≤ b) (hη : 0 ≤ η) (k : ℕ) :
    a ≤ geomPt a b η k :=
  calc a = geomPt a b η 0 := (geomPt_zero hab).symm
    _ ≤ geomPt a b η k := geomPt_mono hη (Nat.zero_le k)

lemma geomPt_end_eq {a b : ℕ} {η : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) {K : ℕ} (hK : (2 / η) * Real.log (b : ℝ) ≤ (K : ℝ)) :
    geomPt a b η K = b := by
  unfold geomPt
  apply min_eq_left
  apply Nat.le_floor
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  -- `1 + η ≥ exp(η / 2)` since `exp(η / 2) ≤ 1 + η` for `0 ≤ η ≤ 1`
  have hexp_le : Real.exp (η / 2) ≤ 1 + η := by
    have h1 := Real.exp_bound (x := η / 2) (n := 2) (by rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 2, (η / 2) ^ m / (Nat.factorial m : ℝ)) = 1 + η / 2 := by
      simp [Finset.sum_range_succ]
    rw [hsum] at h1
    have habs := (abs_le.mp h1).2
    have hrem : |η / 2| ^ 2 * ((2 + 1 : ℕ) / ((Nat.factorial 2 : ℝ) * (2 : ℝ))) ≤ η / 2 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ η / 2)]
      norm_num
      nlinarith
    linarith
  have hpow : (b : ℝ) ≤ (1 + η) ^ K := by
    calc (b : ℝ) = Real.exp (Real.log (b : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((η / 2) * (K : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ η / 2)
          have hsimp : (η / 2) * ((2 / η) * Real.log (b : ℝ)) = Real.log (b : ℝ) := by
            field_simp [hη_pos.ne']
          linarith
      _ = (Real.exp (η / 2)) ^ K := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 + η) ^ K := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le K
  nlinarith

/-- Adjacent geometric ratio bound: if `2 / η ≤ a`, then `geomPt a b η (k + 1) ≤ (1 + 2 * η) * geomPt a b η k`. -/
lemma geomPt_step_ratio {a b : ℕ} {η : ℝ} (hab : a ≤ b) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_big : 2 / η ≤ (a : ℝ)) (k : ℕ) :
    (geomPt a b η (k + 1) : ℝ) ≤ (1 + 2 * η) * (geomPt a b η k : ℝ) := by
  by_cases hsat : b ≤ ⌊(a : ℝ) * (1 + η) ^ k⌋₊
  · have hk : geomPt a b η k = b := min_eq_left hsat
    have hk1 : geomPt a b η (k + 1) = b := by
      apply min_eq_left
      exact hsat.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) (Nat.cast_nonneg a)))
    rw [hk, hk1]
    have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    nlinarith
  · push Not at hsat
    have hk : geomPt a b η k = ⌊(a : ℝ) * (1 + η) ^ k⌋₊ := min_eq_right (le_of_lt hsat)
    have hk1_le : (geomPt a b η (k + 1) : ℝ) ≤ (a : ℝ) * (1 + η) ^ (k + 1) :=
      (by exact_mod_cast min_le_right b _ : (geomPt a b η (k + 1) : ℝ) ≤ (⌊(a : ℝ) * (1 + η) ^ (k + 1)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have ht_lt : (a : ℝ) * (1 + η) ^ k < (geomPt a b η k : ℝ) + 1 := by
      rw [hk]; exact Nat.lt_floor_add_one _
    have hge_a : (a : ℝ) ≤ (geomPt a b η k : ℝ) := by exact_mod_cast a_le_geomPt hab hη_pos.le k
    have h2_le : 2 ≤ η * (geomPt a b η k : ℝ) := by
      have h1 := (div_le_iff₀ hη_pos).mp ha_big
      nlinarith
    calc (geomPt a b η (k + 1) : ℝ)
        ≤ (a : ℝ) * (1 + η) ^ (k + 1) := hk1_le
      _ = (1 + η) * ((a : ℝ) * (1 + η) ^ k) := by rw [pow_succ]; ring
      _ ≤ (1 + η) * ((geomPt a b η k : ℝ) + 1) := mul_le_mul_of_nonneg_left ht_lt.le (by linarith)
      _ = (1 + η) * (geomPt a b η k : ℝ) + (1 + η) := by ring
      _ ≤ (1 + 2 * η) * (geomPt a b η k : ℝ) := by nlinarith

/-- Harmonic weight of a single geometric block `[P k, P (k + 1) - 1]` is `≤ 2 * η`. -/
lemma sum_inv_geomBlock_le {a b : ℕ} {η : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (ha_big : 2 / η ≤ (a : ℝ)) (k : ℕ) :
    ∑ n ∈ Finset.Icc (geomPt a b η k) (geomPt a b η (k + 1) - 1), (1 : ℝ) / (n : ℝ) ≤ 2 * η := by
  set p0 := geomPt a b η k
  set p1 := geomPt a b η (k + 1)
  by_cases hlt : p0 < p1
  · have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by
      have := le_trans ha (a_le_geomPt hab hη_pos.le k); exact_mod_cast this
    have hstep := geomPt_step_ratio hab hη_pos hη_le ha_big k
    calc ∑ n ∈ Finset.Icc p0 (p1 - 1), (1 : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Icc p0 (p1 - 1), (1 : ℝ) / (p0 : ℝ) := by
          apply Finset.sum_le_sum; intro n hn
          exact one_div_le_one_div_of_le hp0_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      _ = ((Finset.Icc p0 (p1 - 1)).card : ℝ) * ((1 : ℝ) / (p0 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((p1 : ℝ) - (p0 : ℝ)) / (p0 : ℝ) := by
          rw [Nat.card_Icc]
          have hsub : p1 - 1 + 1 - p0 = p1 - p0 := by omega
          rw [hsub, Nat.cast_sub (le_of_lt hlt)]; ring
      _ ≤ (2 * η * (p0 : ℝ)) / (p0 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hp0_pos.le
      _ = 2 * η := by field_simp [hp0_pos.ne']
  · have hp0 : 1 ≤ p0 := le_trans ha (a_le_geomPt hab hη_pos.le k)
    have hemp : Finset.Icc p0 (p1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity

/-- Exact partition of any sum over `Finset.Icc (P 0) (P K - 1)` for a monotone sequence `P : ℕ → ℕ`
with `1 ≤ P 0`. -/
lemma sum_Icc_eq_sum_monotone_blocks {α : Type*} [AddCommMonoid α]
    (P : ℕ → ℕ) (hmono : Monotone P) (hP0 : 1 ≤ P 0) (K : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc (P 0) (P K - 1), f n =
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Icc (P k) (P (k + 1) - 1), f n := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h0k : P 0 ≤ P k := hmono (Nat.zero_le k)
    have hkk1 : P k ≤ P (k + 1) := hmono (Nat.le_succ k)
    have hunion : Finset.Icc (P 0) (P (k + 1) - 1) =
        Finset.Icc (P 0) (P k - 1) ∪ Finset.Icc (P k) (P (k + 1) - 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (P 0) (P k - 1)) (Finset.Icc (P k) (P (k + 1) - 1)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]

/-- Dyadic partition points on `[a, b]` with step ratio `2`:
`dyadicPt a b k = min b (a * 2 ^ k)`. -/
def dyadicPt (a b k : ℕ) : ℕ :=
  min b (a * 2 ^ k)

lemma dyadicPt_zero {a b : ℕ} (hab : a ≤ b) : dyadicPt a b 0 = a := by
  unfold dyadicPt; simp [hab]

lemma dyadicPt_mono (a b : ℕ) : Monotone (dyadicPt a b) := by
  intro j k hjk
  unfold dyadicPt
  exact min_le_min le_rfl (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by norm_num) hjk))

lemma dyadicPt_step_le (a b k : ℕ) : dyadicPt a b (k + 1) ≤ 2 * dyadicPt a b k := by
  unfold dyadicPt
  by_cases h : b ≤ a * 2 ^ k
  · rw [min_eq_left h]
    have h1 : min b (a * 2 ^ (k + 1)) ≤ b := min_le_left _ _
    omega
  · push Not at h
    rw [min_eq_right (le_of_lt h)]
    calc min b (a * 2 ^ (k + 1)) ≤ a * 2 ^ (k + 1) := min_le_right _ _
      _ = 2 * (a * 2 ^ k) := by rw [pow_succ]; ring

lemma dyadicPt_end_eq {a b K : ℕ} (hK : b ≤ a * 2 ^ K) : dyadicPt a b K = b :=
  min_eq_left hK

/-! ### Section 4: Rankin's Trick for `Y`-Smooth Boundary Moduli -/

/-- Multiplicative weighted Euler product bound: for any finite set `P` of odd primes and
exponent `σ ≥ 0`, any sum over odd squarefree `d` with `d.primeFactors ⊆ P` satisfies
`∑ d ∈ T, fiLocalDensity d * (d : ℝ)^σ ≤ ∏ p ∈ P, (1 + fiLocalDensity p * (p : ℝ)^σ)`. -/
lemma sum_sqf_fiLocalDensity_rpow_le_prod (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (σ : ℝ) :
    ∀ (T : Finset ℕ),
      (∀ d ∈ T, 1 ≤ d ∧ Squarefree d ∧ d.primeFactors ⊆ P) →
      ∑ d ∈ T, fiLocalDensity d * (d : ℝ) ^ σ ≤
        ∏ p ∈ P, (1 + fiLocalDensity p * (p : ℝ) ^ σ) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro T hT
    have hsub1 : T ⊆ {1} := by
      intro d hd
      rcases hT d hd with ⟨hd1, _, hd_sub⟩
      rw [Finset.mem_singleton]
      by_contra hne1
      have hm_pr : d.minFac.Prime := Nat.minFac_prime hne1
      have hm_mem : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hm_pr, Nat.minFac_dvd d, by omega⟩
      exact Finset.notMem_empty _ (hd_sub hm_mem)
    calc ∑ d ∈ T, fiLocalDensity d * (d : ℝ) ^ σ
        ≤ ∑ d ∈ ({1} : Finset ℕ), fiLocalDensity d * (d : ℝ) ^ σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun d _ _ =>
            mul_nonneg (fiLocalDensity_nonneg d) (Real.rpow_nonneg (Nat.cast_nonneg d) σ))
      _ = 1 := by simp [fiLocalDensity_one]
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 + fiLocalDensity p * (p : ℝ) ^ σ) := Finset.prod_empty.symm
  | @insert p P hp_notMem ih =>
    intro T hT
    have hp_props : p.Prime ∧ Odd p := hP p (Finset.mem_insert_self p P)
    have hP_sub : ∀ q ∈ P, q.Prime ∧ Odd q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set T0 := T.filter (fun d => ¬ p ∣ d)
    set T1 := T.filter (fun d => p ∣ d)
    have hsplit := (Finset.sum_filter_add_sum_filter_not T (fun d => p ∣ d)
      (fun d => fiLocalDensity d * (d : ℝ) ^ σ)).symm
    have hT0_cond : ∀ d ∈ T0, 1 ≤ d ∧ Squarefree d ∧ d.primeFactors ⊆ P := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdT, hndvd⟩
      rcases hT d hdT with ⟨hd1, hd_sqf, hd_sub⟩
      refine ⟨hd1, hd_sqf, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp (hd_sub hq) with rfl | hqP
      · exact False.elim (hndvd (Nat.mem_primeFactors.mp hq).2.1)
      · exact hqP
    have h0_le := ih hP_sub T0 hT0_cond
    set T1' := T1.image (fun d => d / p)
    have hT1'_cond : ∀ d' ∈ T1', 1 ≤ d' ∧ Squarefree d' ∧ d'.primeFactors ⊆ P := by
      intro d' hd'
      rcases Finset.mem_image.mp hd' with ⟨d, hd1_mem, rfl⟩
      rcases Finset.mem_filter.mp hd1_mem with ⟨hdT, hpd⟩
      rcases hT d hdT with ⟨hd1, hd_sqf, hd_sub⟩
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hd'1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp_props.1.pos
      have hd'_sqf : Squarefree (d / p) := Squarefree.of_mul_right (hd_eq.symm ▸ hd_sqf)
      have hndvd' : ¬ p ∣ (d / p) := by
        intro hpd'; rcases hpd' with ⟨k, hk⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp_props.1 ⟨k, by rw [← hd_eq, hk]; ring⟩
      refine ⟨hd'1, hd'_sqf, fun q hq => ?_⟩
      have hq_mem_d : q ∈ d.primeFactors := by
        rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hqd', _⟩
        exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hqd' ⟨p, by rw [mul_comm]; exact hd_eq.symm⟩, by omega⟩
      rcases Finset.mem_insert.mp (hd_sub hq_mem_d) with rfl | hqP
      · exact False.elim (hndvd' (Nat.mem_primeFactors.mp hq).2.1)
      · exact hqP
    have hsum_T1 :
        ∑ d ∈ T1, fiLocalDensity d * (d : ℝ) ^ σ =
          (fiLocalDensity p * (p : ℝ) ^ σ) * ∑ d' ∈ T1', fiLocalDensity d' * (d' : ℝ) ^ σ := by
      rw [Finset.mul_sum]
      have hinj : ∀ a ∈ T1, ∀ b ∈ T1, a / p = b / p → a = b := by
        intro a ha b hb hab
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, hab]
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl; intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdT, hpd⟩
      rcases hT d hdT with ⟨_, hd_sqf, hd_sub⟩
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hndvd' : ¬ p ∣ (d / p) := by
        intro hpd'; rcases hpd' with ⟨k, hk⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp_props.1 ⟨k, by rw [← hd_eq, hk]; ring⟩
      have hcop : Nat.Coprime p (d / p) := hp_props.1.coprime_iff_not_dvd.mpr hndvd'
      have hd'_odd : Odd (d / p) := by
        by_contra hnot_odd
        have h2d : 2 ∣ d := dvd_trans (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd))
          ⟨p, by rw [mul_comm]; exact hd_eq.symm⟩
        have h2odd : Odd 2 := (hP 2 (hd_sub (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd_sqf.ne_zero⟩))).2
        rcases h2odd with ⟨m, hm⟩; omega
      have hdens := fiLocalDensity_mul_of_coprime hcop hp_props.2 hd'_odd
      have hrpow : (d : ℝ) ^ σ = (p : ℝ) ^ σ * ((d / p : ℕ) : ℝ) ^ σ := by
        conv_lhs => rw [← hd_eq]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg (d / p))]
      rw [hrpow, ← hd_eq, hdens, Nat.mul_div_cancel_left _ hp_props.1.pos]; ring
    have h1_le : ∑ d ∈ T1, fiLocalDensity d * (d : ℝ) ^ σ ≤
        (fiLocalDensity p * (p : ℝ) ^ σ) * ∏ q ∈ P, (1 + fiLocalDensity q * (q : ℝ) ^ σ) := by
      rw [hsum_T1]
      exact mul_le_mul_of_nonneg_left (ih hP_sub T1' hT1'_cond)
        (mul_nonneg (fiLocalDensity_nonneg p) (Real.rpow_nonneg (Nat.cast_nonneg p) σ))
    rw [Finset.prod_insert hp_notMem, hsplit]
    linarith [h0_le, h1_le]

/-- **Rankin's Trick for `Y`-Smooth Harman Boundary Moduli**:
For `Y = ⌊exp((log x)^(2/3))⌋₊`, the total `fiLocalDensity` of all `Y`-smooth boundary leaves
`d ∈ harmanBoundary z₀ A V` (with `V ≥ x^(1/4)`) decays faster than any power of `log x`:
`∑_{d ∈ B, maxPrimeFac d ≤ Y} fiLocalDensity d ≤ 1 / (Real.log x)^20` for all sufficiently large `x`. -/
theorem sum_harmanBoundary_smooth_fiLocalDensity_le :
    ∃ X_rk : ℝ, Real.exp 2000 ≤ X_rk ∧
      ∀ x : ℝ, X_rk ≤ x →
        ∀ (z₀ A V : ℕ), 16 ≤ z₀ →
          (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (V : ℝ) →
          ∑ d ∈ (harmanBoundary z₀ A V).filter
              (fun d => maxPrimeFac d ≤ ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊),
              fiLocalDensity d ≤ 1 / (Real.log x) ^ 20 := by
  obtain ⟨C_M, hCM1, hMertens⟩ := sum_fiLocalDensity_oddPrimesLt_le
  -- Choose `X_rk` large enough that `(1/4) L^(1/3) ≥ 3 C_M (log L + 1) + 20 log L + 10` for `L = log x`
  set C₀ : ℝ := 3 * C_M + 20
  have hC₀_pos : 0 < C₀ := by positivity
  set L₀ : ℝ := max 2000 ((100 * C₀) ^ 6)
  refine ⟨Real.exp L₀, Real.exp_le_exp.mpr (le_max_left _ _), fun x hx z₀ A V hz16 hV_lb => ?_⟩
  have hL_ge : L₀ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L₀) hx; rwa [Real.log_exp] at this
  have hL_ge2000 : (2000 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hL_ge_pow : (100 * C₀) ^ 6 ≤ Real.log x := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L₀) hx
  set L : ℝ := Real.log x
  set Y : ℕ := ⌊Real.exp (L ^ ((2 : ℝ) / 3))⌋₊
  set σ : ℝ := L ^ (-(2 : ℝ) / 3)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hL_pos _
  have hL23_ge : (10 : ℝ) ≤ L ^ ((2 : ℝ) / 3) := by
    have h1 : (10 : ℝ) ^ 3 ≤ (2000 : ℝ) ^ 2 := by norm_num
    have h2 : (2000 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
    have h3 : (10 : ℝ) = ((10 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : L ^ ((2 : ℝ) / 3) = (L ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [h3, h4]
    exact Real.rpow_le_rpow (by norm_num) (h1.trans h2) (by norm_num)
  have hY_ge16 : 16 ≤ Y := by
    apply Nat.le_floor
    have h1 : (16 : ℝ) ≤ Real.exp 10 := by
      have h2 := Real.add_one_le_exp (10 : ℝ)
      have h3 : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
      have h4 := Real.add_one_le_exp (5 : ℝ)
      nlinarith
    exact h1.trans (Real.exp_le_exp.mpr hL23_ge)
  set B_sm := (harmanBoundary z₀ A V).filter (fun d => maxPrimeFac d ≤ Y)
  have hP_odd : ∀ p ∈ oddPrimesLt (Y + 1), p.Prime ∧ Odd p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    exact ⟨hpr, hpr.odd_of_ne_two (by have := (Finset.mem_Icc.mp hpI).1; omega)⟩
  have hBsm_cond : ∀ d ∈ B_sm, 1 ≤ d ∧ Squarefree d ∧ d.primeFactors ⊆ oddPrimesLt (Y + 1) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdB, hmaxY⟩
    rcases mem_harmanBoundary_iff.mp hdB with ⟨⟨hdV, _⟩, hsqf, hrough, _, _⟩
    have hd1 : 1 ≤ d := by
      have hV1 : 1 ≤ V := by
        have hpos : (1 : ℝ) ≤ (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) := by
          have : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
            have h1 : Real.exp 2000 ≤ x := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hx
            have h2 : Real.exp 500 ≤ x ^ ((1 : ℝ) / 4) := by
              rw [Real.rpow_def_of_pos hx_pos]
              exact Real.exp_le_exp.mpr (by nlinarith)
            have := Real.add_one_le_exp (500 : ℝ); linarith
          linarith
        exact_mod_cast (show (1 : ℝ) ≤ (V : ℝ) by linarith)
      omega
    refine ⟨hd1, hsqf, fun p hp => ?_⟩
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpd, _⟩
    have hp_leY : p ≤ Y := maxPrimeFac_le_iff.mp hmaxY p hp
    have hp_ge3 : 3 ≤ p := by
      by_contra hlt3; push Not at hlt3
      have hp2 : p = 2 := by have := hp_pr.two_le; omega
      subst hp2; exact hrough 2 (by omega) Nat.prime_two hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, by omega⟩, hp_pr⟩
  -- For every `p ∈ oddPrimesLt (Y + 1)`, `p^σ ≤ Y^σ ≤ exp 1 ≤ 3`
  have hp_rpow_le3 : ∀ p ∈ oddPrimesLt (Y + 1), (p : ℝ) ^ σ ≤ 3 := by
    intro p hp
    have hp_leY : (p : ℝ) ≤ (Y : ℝ) := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; exact_mod_cast (by omega : p ≤ Y)
    have hY_le : (Y : ℝ) ≤ Real.exp (L ^ ((2 : ℝ) / 3)) := Nat.floor_le (Real.exp_pos _).le
    calc (p : ℝ) ^ σ ≤ (Real.exp (L ^ ((2 : ℝ) / 3))) ^ σ :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) (hp_leY.trans hY_le) hσ_pos.le
      _ = Real.exp (L ^ ((2 : ℝ) / 3) * σ) := by rw [← Real.exp_mul]
      _ = Real.exp 1 := by
          congr 1; dsimp only [σ]
          rw [← Real.rpow_add hL_pos]; norm_num
      _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  -- Euler product bound `≤ exp(3 * ∑_{p ≤ Y} fiLocalDensity p)`
  have heuler : ∑ d ∈ B_sm, fiLocalDensity d * (d : ℝ) ^ σ ≤
      Real.exp (3 * C_M * (Real.log L + 1)) := by
    have hprod := sum_sqf_fiLocalDensity_rpow_le_prod (oddPrimesLt (Y + 1)) hP_odd σ B_sm hBsm_cond
    have hprod_exp : ∏ p ∈ oddPrimesLt (Y + 1), (1 + fiLocalDensity p * (p : ℝ) ^ σ) ≤
        Real.exp (3 * ∑ p ∈ oddPrimesLt (Y + 1), fiLocalDensity p) := by
      have hple : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
          (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
            (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp)) (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
            (Finset.prod_nonneg (fun p hp => hf p (Finset.mem_insert_of_mem hp)))
            (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
      calc ∏ p ∈ oddPrimesLt (Y + 1), (1 + fiLocalDensity p * (p : ℝ) ^ σ)
          ≤ ∏ p ∈ oddPrimesLt (Y + 1), Real.exp (3 * fiLocalDensity p) := by
            apply hple
            · intro p _; exact add_nonneg zero_le_one
                (mul_nonneg (fiLocalDensity_nonneg p) (Real.rpow_nonneg (Nat.cast_nonneg p) σ))
            · intro p hp
              have h1 : 1 + fiLocalDensity p * (p : ℝ) ^ σ ≤ 1 + 3 * fiLocalDensity p := by
                have := mul_le_mul_of_nonneg_left (hp_rpow_le3 p hp) (fiLocalDensity_nonneg p)
                linarith
              exact h1.trans (by linarith [Real.add_one_le_exp (3 * fiLocalDensity p)])
        _ = Real.exp (∑ p ∈ oddPrimesLt (Y + 1), 3 * fiLocalDensity p) := (Real.exp_sum _ _).symm
        _ = Real.exp (3 * ∑ p ∈ oddPrimesLt (Y + 1), fiLocalDensity p) := by rw [← Finset.mul_sum]
    have hmert := hMertens (Y + 1) (by omega)
    have hlogY1 : Real.log ((Y + 1 : ℕ) : ℝ) ≤ L := by
      have hY1_le : ((Y + 1 : ℕ) : ℝ) ≤ Real.exp L := by
        have hY_le : (Y : ℝ) ≤ Real.exp (L ^ ((2 : ℝ) / 3)) := Nat.floor_le (Real.exp_pos _).le
        have hL23_lt : L ^ ((2 : ℝ) / 3) + 1 ≤ L := by
          have h1 : L ^ ((2 : ℝ) / 3) ≤ L / 2 := by
            have hL13 : (2 : ℝ) ≤ L ^ ((1 : ℝ) / 3) := by
              have h2 : (8 : ℝ) ≤ L := by linarith
              have h3 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
                rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num)]; norm_num
              rw [h3]; exact Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
            have hmul : L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) = L := by
              rw [← Real.rpow_add hL_pos]; norm_num
            nlinarith [Real.rpow_pos_of_pos hL_pos ((2 : ℝ) / 3)]
          linarith
        have h1 : (1 : ℝ) ≤ Real.exp (L ^ ((2 : ℝ) / 3)) := Real.one_le_exp (by linarith)
        have h2 : 2 * Real.exp (L ^ ((2 : ℝ) / 3)) ≤ Real.exp (L ^ ((2 : ℝ) / 3) + 1) := by
          rw [Real.exp_add]; have := Real.exp_one_gt_d9; nlinarith [Real.exp_pos (L ^ ((2 : ℝ) / 3))]
        push_cast
        exact (by linarith : (Y : ℝ) + 1 ≤ 2 * Real.exp (L ^ ((2 : ℝ) / 3))).trans
          (h2.trans (Real.exp_le_exp.mpr hL23_lt))
      have h := Real.log_le_log (by positivity) hY1_le
      rwa [Real.log_exp] at h
    have hloglog : Real.log (Real.log ((Y + 1 : ℕ) : ℝ)) ≤ Real.log L := by
      apply Real.log_le_log _ hlogY1
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < Y + 1))
    calc ∑ d ∈ B_sm, fiLocalDensity d * (d : ℝ) ^ σ
        ≤ Real.exp (3 * ∑ p ∈ oddPrimesLt (Y + 1), fiLocalDensity p) := hprod.trans hprod_exp
      _ ≤ Real.exp (3 * (C_M * (Real.log (Real.log ((Y + 1 : ℕ) : ℝ)) + 1))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmert (by norm_num))
      _ ≤ Real.exp (3 * C_M * (Real.log L + 1)) :=
          Real.exp_le_exp.mpr (by nlinarith)
  -- Lower bound `(d : ℝ)^σ ≥ (1/2) * exp((1/4) * L^(1/3))` for every `d ∈ B_sm`
  have hd_lb : ∀ d ∈ B_sm, (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) ≤ (d : ℝ) ^ σ := by
    intro d hd
    have hdV : (V : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (mem_harmanBoundary_iff.mp (Finset.mem_filter.mp hd).1).1.1
    have hσ_le1 : σ ≤ 1 := by
      dsimp only [σ]
      rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hL_pos.le,
          inv_le_one₀ (Real.rpow_pos_of_pos hL_pos _)]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ σ := by
      conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ_le1
    have hxpow : (x ^ ((1 : ℝ) / 4)) ^ σ = Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) := by
      rw [← Real.rpow_mul hx_pos.le, Real.rpow_def_of_pos hx_pos]
      congr 1; dsimp only [σ, L]
      have h1 : Real.log x * ((1 : ℝ) / 4 * Real.log x ^ (-(2 : ℝ) / 3)) =
          (1 / 4 : ℝ) * (Real.log x ^ (1 : ℝ) * Real.log x ^ (-(2 : ℝ) / 3)) := by
        rw [Real.rpow_one]; ring
      rw [h1, ← Real.rpow_add hL_pos]; norm_num; rfl
    calc (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3))
        ≤ (1 / 2 : ℝ) ^ σ * (x ^ ((1 : ℝ) / 4)) ^ σ := by
          rw [hxpow]; exact mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = ((1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4)) ^ σ := (Real.mul_rpow (by norm_num) (by positivity)).symm
      _ ≤ (d : ℝ) ^ σ := Real.rpow_le_rpow (by positivity) (hV_lb.trans hdV) hσ_pos.le
  -- Combine: `exp((1/4) L^(1/3))` beats `2 * exp(3 C_M (log L + 1)) * L^20`!
  have hsum_mul : (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) *
      (∑ d ∈ B_sm, fiLocalDensity d) ≤ Real.exp (3 * C_M * (Real.log L + 1)) := by
    rw [Finset.mul_sum]
    calc ∑ d ∈ B_sm, (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) * fiLocalDensity d
        ≤ ∑ d ∈ B_sm, fiLocalDensity d * (d : ℝ) ^ σ := by
          apply Finset.sum_le_sum; intro d hd
          have := mul_le_mul_of_nonneg_left (hd_lb d hd) (fiLocalDensity_nonneg d)
          linarith
      _ ≤ Real.exp (3 * C_M * (Real.log L + 1)) := heuler
  have hexp_dom : 2 * Real.exp (3 * C_M * (Real.log L + 1)) * L ^ 20 ≤
      Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) := by
    -- Show `log 2 + 3 C_M (log L + 1) + 20 log L ≤ (1/4) L^(1/3)`
    have hL16 : 100 * C₀ ≤ L ^ ((1 : ℝ) / 6) := by
      have h1 : ((100 * C₀) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) ≤ L ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (by positivity) hL_ge_pow (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hlogL_le : Real.log L ≤ 6 * L ^ ((1 : ℝ) / 6) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 6))
      rw [Real.log_rpow hL_pos] at h1; linarith
    have hL13_eq : L ^ ((1 : ℝ) / 3) = L ^ ((1 : ℝ) / 6) * L ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hL16_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 6) := Real.one_le_rpow (by linarith) (by norm_num)
    have hexp_ineq : 1 + 3 * C_M * (Real.log L + 1) + 20 * Real.log L ≤ (1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3) := by
      have h1 : 3 * C_M * (Real.log L + 1) + 20 * Real.log L ≤ C₀ * (Real.log L + 1) := by
        dsimp only [C₀]; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)]
      have h2 : C₀ * (Real.log L + 1) ≤ 7 * C₀ * L ^ ((1 : ℝ) / 6) := by nlinarith
      have h3 : (1 : ℝ) ≤ C₀ * L ^ ((1 : ℝ) / 6) := by
        have : (1 : ℝ) ≤ C₀ := by dsimp only [C₀]; linarith
        nlinarith
      have h4 : 8 * C₀ * L ^ ((1 : ℝ) / 6) ≤ (1 / 4 : ℝ) * (L ^ ((1 : ℝ) / 6) * L ^ ((1 : ℝ) / 6)) := by
        nlinarith [hL16]
      rw [hL13_eq]; linarith
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hL20 : L ^ (20 : ℕ) = Real.exp (20 * Real.log L) := by
      rw [show (20 : ℝ) * Real.log L = ((20 : ℕ) : ℝ) * Real.log L by norm_num,
          Real.exp_nat_mul, Real.exp_log hL_pos]
    calc 2 * Real.exp (3 * C_M * (Real.log L + 1)) * L ^ 20
        ≤ Real.exp 1 * Real.exp (3 * C_M * (Real.log L + 1)) * Real.exp (20 * Real.log L) := by
          rw [hL20]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (1 + 3 * C_M * (Real.log L + 1) + 20 * Real.log L) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) := Real.exp_le_exp.mpr hexp_ineq
  have hS_nn : 0 ≤ ∑ d ∈ B_sm, fiLocalDensity d := Finset.sum_nonneg (fun d _ => fiLocalDensity_nonneg d)
  rw [le_div_iff₀ (by positivity)]
  have h1 : (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) *
      ((∑ d ∈ B_sm, fiLocalDensity d) * L ^ 20) ≤
      (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) * 1 := by
    calc (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) *
          ((∑ d ∈ B_sm, fiLocalDensity d) * L ^ 20)
        = ((1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) *
            (∑ d ∈ B_sm, fiLocalDensity d)) * L ^ 20 := by ring
      _ ≤ Real.exp (3 * C_M * (Real.log L + 1)) * L ^ 20 :=
          mul_le_mul_of_nonneg_right hsum_mul (by positivity)
      _ ≤ (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * L ^ ((1 : ℝ) / 3)) * 1 := by linarith
  exact le_of_mul_le_mul_left h1 (by positivity)

/-! ### Section 5: `PrimeFactoredCoeff` Instances (Primes & Non-Smooth Harman Boundary) -/

/-- Prime indicator on `[D₀, D₁]` (with `Y < D₀`, `3 ≤ D₀`, and `D₀ ≤ D₁`) satisfies `PrimeFactoredCoeff`. -/
def primes_primeFactored {Y D₀ D₁ : ℕ} (hY : Y < D₀) (h3 : 3 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) :
    PrimeFactoredCoeff Y D₀ D₁ (fun d => if D₀ ≤ d ∧ d ≤ D₁ ∧ d.Prime then 1 else 0) :=
  { supp := fun d hd => by
      split_ifs at hd with h
      · exact ⟨h.1, h.2.1, h.2.2.squarefree, h.2.2.odd_of_ne_two (by omega)⟩
      · exact False.elim (hd rfl)
    bound := fun d => by split_ifs <;> norm_num
    base := {1}
    base_spec := fun d₀ hd₀ => by
      rw [Finset.mem_singleton.mp hd₀]
      exact ⟨le_rfl, by omega, squarefree_one, odd_one⟩
    c := fun _ => 1
    c_bound := fun _ _ => by norm_num
    L := fun _ => D₀
    R := fun _ => D₁
    L_gt_Y := fun _ _ => hY
    L_gt_fac := fun d₀ hd₀ q hq => by
      rw [Finset.mem_singleton.mp hd₀, Nat.primeFactors_one] at hq
      exact False.elim (Finset.notMem_empty _ hq)
    R_le := fun d₀ hd₀ => by rw [Finset.mem_singleton.mp hd₀, one_mul]
    eq_sum := fun d => by
      simp only [Finset.sum_singleton, one_mul, one_dvd, Nat.div_one, true_and]
      by_cases h1 : D₀ ≤ d ∧ d ≤ D₁ ∧ d.Prime
      · rw [if_pos h1, if_pos ⟨h1.2.2, h1.1, h1.2.1⟩]
      · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.2.1, h2.2.2, h2.1⟩)] }

/-- Non-smooth Harman boundary weights `w(d) * 1_{d ∈ harmanBoundary z₀ A V, d ∈ [D₀, D₁], d.minFac ∈ [Q₀, Q₁], Y < maxPrimeFac d}`
for `w(d) = -μ(d)` (when `signed = true`) or `w(d) = 1` (when `signed = false`)
satisfy `PrimeFactoredCoeff Y D₀ D₁`. -/
noncomputable def harmanBoundary_primeFactored {z₀ A V Y D₀ D₁ Q₀ Q₁ : ℕ}
    (hz16 : 16 ≤ z₀) (hAV : A ≤ V) (hVD₀ : V ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (signed : Bool) :
    PrimeFactoredCoeff Y D₀ D₁
      (fun d =>
        if d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧
           Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d
        then (if signed then -(ArithmeticFunction.moebius d : ℝ) else 1)
        else 0) := by
  classical
  set baseSet : Finset ℕ :=
    (harmanInterior z₀ A V).filter (fun d₀ => Q₀ ≤ d₀.minFac ∧ d₀.minFac ≤ Q₁)
  let Lfn : ℕ → ℕ := fun d₀ => max (max (Y + 1) (maxPrimeFac d₀ + 1)) ((D₀ + d₀ - 1) / d₀)
  let Rfn : ℕ → ℕ := fun d₀ => min (A - 1) (min (D₁ / d₀) ((V - 1) / (d₀ / d₀.minFac)))
  let cfn : ℕ → ℝ := fun d₀ => if signed then (ArithmeticFunction.moebius d₀ : ℝ) else 1
  -- Key arithmetic equivalence: for `d₀ ∈ baseSet` and `d : ℕ`:
  have hbase_props : ∀ d₀ ∈ baseSet,
      2 ≤ d₀ ∧ d₀ ≤ V - 1 ∧ Squarefree d₀ ∧ isRough z₀ d₀ ∧
        (∀ q ∈ d₀.primeFactors, q < A) ∧ Q₀ ≤ d₀.minFac ∧ d₀.minFac ≤ Q₁ ∧ Odd d₀ := by
    intro d₀ hd₀
    rcases Finset.mem_filter.mp hd₀ with ⟨hdI, hQ⟩
    rcases mem_harmanInterior_iff.mp hdI with ⟨⟨h2, hV⟩, hsqf, hrough, hltA⟩
    exact ⟨h2, hV, hsqf, hrough, hltA, hQ.1, hQ.2, odd_of_isRough_ge_three (by omega) hrough⟩
  have hiff : ∀ d : ℕ, ∀ d₀ ∈ baseSet,
      (d₀ ∣ d ∧ (d / d₀).Prime ∧ Lfn d₀ ≤ d / d₀ ∧ d / d₀ ≤ Rfn d₀) ↔
      (d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧
       Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d ∧ d₀ = d / maxPrimeFac d) := by
    intro d d₀ hd₀
    rcases hbase_props d₀ hd₀ with ⟨hd₀2, hd₀V, hd₀_sqf, hd₀_rough, hd₀_ltA, hQ0, hQ1, _⟩
    have hd₀_pos : 0 < d₀ := by omega
    have hV2 : 2 ≤ V := by omega
    have hA2 : 2 ≤ A := by
      have hm_pr : d₀.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_mem : d₀.minFac ∈ d₀.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hm_pr, Nat.minFac_dvd d₀, by omega⟩
      have := hd₀_ltA d₀.minFac hm_mem
      have := hm_pr.two_le; omega
    constructor
    · rintro ⟨hdvd, hp_pr, hpL, hpR⟩
      set p := d / d₀
      have hd_eq : d₀ * p = d := Nat.mul_div_cancel' hdvd
      have hp_gt_Y : Y < p := by
        have : Y + 1 ≤ Lfn d₀ := le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      have hp_gt_max : maxPrimeFac d₀ < p := by
        have : maxPrimeFac d₀ + 1 ≤ Lfn d₀ := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      have hp_gt_fac : ∀ q ∈ d₀.primeFactors, q < p :=
        fun q hq => lt_of_le_of_lt (maxPrimeFac_le_of_dvd hq) hp_gt_max
      have hp_ndvd : ¬ p ∣ d₀ := by
        intro hpd₀
        have := hp_gt_fac p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd₀, by omega⟩)
        omega
      have hd_max : maxPrimeFac d = p := by
        rw [← hd_eq]; exact maxPrimeFac_mul_prime_of_gt (by omega) hp_pr hp_gt_fac
      have hd_min : d.minFac = d₀.minFac := by
        rw [← hd_eq]; exact minFac_mul_prime_of_gt hd₀2 hp_pr hp_gt_fac
      have hD0_le : D₀ ≤ d := by
        have h1 : (D₀ + d₀ - 1) / d₀ ≤ p := le_trans (le_max_right _ _) hpL
        have h2 : D₀ ≤ d₀ * ((D₀ + d₀ - 1) / d₀) := by
          have hmod := Nat.div_add_mod (D₀ + d₀ - 1) d₀
          have hlt := Nat.mod_lt (D₀ + d₀ - 1) hd₀_pos
          omega
        rw [← hd_eq]
        exact h2.trans (Nat.mul_le_mul_left d₀ h1)
      have hd_le_D1 : d ≤ D₁ := by
        have h1 : p ≤ D₁ / d₀ := le_trans hpR (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [← hd_eq]
        exact (Nat.mul_le_mul_left d₀ h1).trans (Nat.mul_div_le D₁ d₀)
      have hp_lt_A : p < A := by
        have h1 : p ≤ A - 1 := le_trans hpR (min_le_left _ _)
        omega
      have hdiv_lt_V : d / d.minFac < V := by
        have h1 : p ≤ (V - 1) / (d₀ / d₀.minFac) :=
          le_trans hpR (le_trans (min_le_right _ _) (min_le_right _ _))
        have hmdvd : d₀.minFac ∣ d₀ := Nat.minFac_dvd d₀
        have hm_pos : 0 < d₀.minFac := (Nat.minFac_prime (by omega)).pos
        have hdiv_eq : d / d.minFac = (d₀ / d₀.minFac) * p := by
          rw [hd_min, ← hd_eq, Nat.mul_div_right_comm hmdvd]
        rw [hdiv_eq]
        have hle : (d₀ / d₀.minFac) * p ≤ V - 1 :=
          (Nat.mul_le_mul_left _ h1).trans (Nat.mul_div_le (V - 1) (d₀ / d₀.minFac))
        omega
      have hd_sqf : Squarefree d := by
        rw [← hd_eq]
        exact (Nat.squarefree_mul (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd).symm).mpr
          ⟨hd₀_sqf, hp_pr.squarefree⟩
      have hd_rough : isRough z₀ d := by
        intro q hqz hq_pr hqd
        rw [← hd_eq] at hqd
        rcases hq_pr.dvd_mul.mp hqd with h1 | h2
        · exact hd₀_rough q hqz hq_pr h1
        · have hqp : q = p := (hp_pr.eq_one_or_self_of_dvd q h2).resolve_left hq_pr.ne_one
          have hm_mem : d₀.minFac ∈ d₀.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d₀, by omega⟩
          have hm_ge : z₀ ≤ d₀.minFac := by
            by_contra hlt; push Not at hlt
            exact hd₀_rough d₀.minFac hlt (Nat.minFac_prime (by omega)) (Nat.minFac_dvd d₀)
          have := hp_gt_fac d₀.minFac hm_mem
          omega
      have hd_ltA : ∀ q ∈ d.primeFactors, q < A := by
        intro q hq
        rw [← hd_eq, Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors] at hq
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact hd₀_ltA q h1
        · rw [Finset.mem_singleton.mp h2]; exact hp_lt_A
      have hd_le_VA : d ≤ V * A := by
        rw [← hd_eq]
        exact Nat.mul_le_mul (by omega) (by omega)
      refine ⟨mem_harmanBoundary_iff.mpr ⟨⟨le_trans hVD₀ hD0_le, hd_le_VA⟩, hd_sqf, hd_rough, hd_ltA, hdiv_lt_V⟩,
        hD0_le, hd_le_D1, hd_min ▸ hQ0, hd_min ▸ hQ1, hd_max ▸ hp_gt_Y, ?_⟩
      rw [hd_max, ← hd_eq, Nat.mul_div_cancel d₀ hp_pr.pos]
    · rintro ⟨hdB, hD0_le, hd_le_D1, _, _, hY_lt, hd₀_eq⟩
      rcases mem_harmanBoundary_iff.mp hdB with ⟨⟨hdV, _⟩, hd_sqf, _, hd_ltA, hdiv_lt_V⟩
      have hd2 : 2 ≤ d := by omega
      set p := maxPrimeFac d
      have hp_pr : p.Prime := maxPrimeFac_prime hd2
      have hp_dvd : p ∣ d := maxPrimeFac_dvd hd2
      have hd_eq : d₀ * p = d := by rw [hd₀_eq]; exact Nat.div_mul_cancel hp_dvd
      have hdvd : d₀ ∣ d := ⟨p, hd_eq.symm⟩
      have hquot : d / d₀ = p := by rw [← hd_eq, Nat.mul_div_cancel_left p hd₀_pos]
      have hp_ndvd : ¬ p ∣ d₀ := by
        intro hpd₀; rcases hpd₀ with ⟨k, hk⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp_pr ⟨k, by rw [← hd_eq, hk]; ring⟩
      have hmax_lt : maxPrimeFac d₀ < p := by
        have hle : maxPrimeFac d₀ ≤ p := by
          rw [maxPrimeFac_le_iff]; intro q hq
          have hqd : q ∈ d.primeFactors := by
            rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hqd₀, _⟩
            exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hqd₀ hdvd, by omega⟩
          exact maxPrimeFac_le_of_dvd hqd
        by_contra hge; push Not at hge
        have heq : maxPrimeFac d₀ = p := by omega
        exact hp_ndvd (heq ▸ maxPrimeFac_dvd hd₀2)
      have hd_min : d.minFac = d₀.minFac := by
        rw [← hd_eq]
        exact minFac_mul_prime_of_gt hd₀2 hp_pr (fun q hq => lt_of_le_of_lt (maxPrimeFac_le_of_dvd hq) hmax_lt)
      refine ⟨hdvd, hquot ▸ hp_pr, ?_, ?_⟩
      · rw [hquot]; apply max_le
        · apply max_le <;> omega
        · rw [Nat.div_le_iff_le_mul_add_pred hd₀_pos, hd_eq]; omega
      · rw [hquot]; apply le_min
        · have hp_ltA := hd_ltA p (maxPrimeFac_mem_primeFactors hd2); omega
        · apply le_min
          · exact Nat.le_div_iff_mul_le hd₀_pos |>.mpr (by rw [mul_comm, hd_eq]; exact hd_le_D1)
          · have hmdvd : d₀.minFac ∣ d₀ := Nat.minFac_dvd d₀
            have hq_pos : 0 < d₀ / d₀.minFac := Nat.div_pos (Nat.le_of_dvd hd₀_pos hmdvd) (Nat.minFac_prime (by omega)).pos
            have hdiv_eq : d / d.minFac = (d₀ / d₀.minFac) * p := by
              rw [hd_min, ← hd_eq, Nat.mul_div_right_comm hmdvd]
            exact (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm, ← hdiv_eq]; omega)
  refine
    { supp := fun d hd => by
        by_cases h : d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧
            Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d
        · rcases mem_harmanBoundary_iff.mp h.1 with ⟨_, hsqf, hrough, _, _⟩
          exact ⟨h.2.1, h.2.2.1, hsqf, odd_of_isRough_ge_three (by omega) hrough⟩
        · rw [if_neg h] at hd; exact False.elim (hd rfl)
      bound := fun d => by
        split_ifs
        · rw [abs_neg]; exact abs_moebius_le_one d
        · norm_num
        · norm_num
      base := baseSet
      base_spec := fun d₀ hd₀ => by
        rcases hbase_props d₀ hd₀ with ⟨h2, hV, hsqf, _, _, _, _, hodd⟩
        exact ⟨by omega, by omega, hsqf, hodd⟩
      c := cfn
      c_bound := fun d₀ _ => by
        dsimp only [cfn]; split_ifs
        · exact abs_moebius_le_one d₀
        · norm_num
      L := Lfn
      R := Rfn
      L_gt_Y := fun d₀ _ => by
        have : Y + 1 ≤ Lfn d₀ := le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      L_gt_fac := fun d₀ _ q hq => by
        have h1 : maxPrimeFac d₀ + 1 ≤ Lfn d₀ := le_trans (le_max_right _ _) (le_max_left _ _)
        have h2 := maxPrimeFac_le_of_dvd hq
        omega
      R_le := fun d₀ hd₀ => by
        have h1 : Rfn d₀ ≤ D₁ / d₀ := le_trans (min_le_right _ _) (min_le_left _ _)
        exact (Nat.mul_le_mul_left d₀ h1).trans (Nat.mul_div_le D₁ d₀)
      eq_sum := fun d => by
        -- Rewrite the RHS sum using `hiff`: at most one term `d₀ = d / maxPrimeFac d` survives!
        have hsum_eq :
            (∑ d₀ ∈ baseSet, cfn d₀ *
              if d₀ ∣ d ∧ (d / d₀).Prime ∧ Lfn d₀ ≤ d / d₀ ∧ d / d₀ ≤ Rfn d₀ then 1 else 0) =
            ∑ d₀ ∈ baseSet, cfn d₀ *
              if d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧
                 Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d ∧ d₀ = d / maxPrimeFac d
              then 1 else 0 := by
          apply Finset.sum_congr rfl; intro d₀ hd₀
          rw [if_congr (hiff d d₀ hd₀) rfl rfl]
        rw [hsum_eq]
        by_cases hcond : d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧
            Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d
        · rw [if_pos hcond]
          -- Show `d / maxPrimeFac d ∈ baseSet`
          set p := maxPrimeFac d
          set d₀' := d / p
          have hd2 : 2 ≤ d := by
            rcases mem_harmanBoundary_iff.mp hcond.1 with ⟨⟨hdV, _⟩, _, hrough, _, _⟩
            have : z₀ ≤ d := by
              by_contra hlt; push Not at hlt
              by_cases hd1 : d ≤ 1
              · have := hcond.2.2.2.2.2; have : maxPrimeFac d = 0 := by
                  unfold maxPrimeFac; interval_cases d <;> simp
                omega
              · exact hrough d.minFac (lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt)
                  (Nat.minFac_prime (by omega)) (Nat.minFac_dvd d)
            omega
          have hp_pr : p.Prime := maxPrimeFac_prime hd2
          have hp_dvd : p ∣ d := maxPrimeFac_dvd hd2
          have hd_eq : d₀' * p = d := Nat.div_mul_cancel hp_dvd
          rcases mem_harmanBoundary_iff.mp hcond.1 with ⟨⟨hdV, _⟩, hd_sqf, hd_rough, hd_ltA, hdiv_lt_V⟩
          have hd₀'_ge2 : 2 ≤ d₀' := by
            by_contra hlt2; push Not at hlt2
            have hd₀'1 : d₀' = 1 := by
              have hpos : 1 ≤ d₀' := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
              omega
            rw [hd₀'1, one_mul] at hd_eq
            have hp_ltA := hd_ltA p (maxPrimeFac_mem_primeFactors hd2)
            omega
          have hd₀'_ltV : d₀' < V := by
            have hm_le_p : d.minFac ≤ p := maxPrimeFac_le_of_dvd
              (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩)
            have hdiv_le : d / p ≤ d / d.minFac :=
              Nat.div_le_div_left hm_le_p (Nat.minFac_prime (by omega)).pos
            omega
          have hd₀'_sqf : Squarefree d₀' := Squarefree.of_mul_left (hd_eq.symm ▸ hd_sqf)
          have hd₀'_rough : isRough z₀ d₀' := fun q hqz hq_pr hqd₀' =>
            hd_rough q hqz hq_pr (dvd_trans hqd₀' ⟨p, hd_eq.symm⟩)
          have hd₀'_ltA : ∀ q ∈ d₀'.primeFactors, q < A := fun q hq =>
            hd_ltA q (Nat.mem_primeFactors.mpr
              ⟨(Nat.mem_primeFactors.mp hq).1, dvd_trans (Nat.mem_primeFactors.mp hq).2.1 ⟨p, hd_eq.symm⟩, by omega⟩)
          have hp_ndvd : ¬ p ∣ d₀' := by
            intro hpd; rcases hpd with ⟨k, hk⟩
            exact Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp_pr ⟨k, by rw [← hd_eq, hk]; ring⟩
          have hgt_fac : ∀ q ∈ d₀'.primeFactors, q < p := by
            intro q hq
            have hle := maxPrimeFac_le_of_dvd (Nat.mem_primeFactors.mpr
              ⟨(Nat.mem_primeFactors.mp hq).1, dvd_trans (Nat.mem_primeFactors.mp hq).2.1 ⟨p, hd_eq.symm⟩, by omega⟩)
            have hne : q ≠ p := fun hqp => hp_ndvd (hqp ▸ (Nat.mem_primeFactors.mp hq).2.1)
            omega
          have hmin_eq : d.minFac = d₀'.minFac := by
            rw [← hd_eq]; exact minFac_mul_prime_of_gt hd₀'_ge2 hp_pr hgt_fac
          have hd₀'_mem : d₀' ∈ baseSet := by
            refine Finset.mem_filter.mpr ⟨mem_harmanInterior_iff.mpr
              ⟨⟨hd₀'_ge2, by omega⟩, hd₀'_sqf, hd₀'_rough, hd₀'_ltA⟩, hmin_eq ▸ hcond.2.2.2.1, hmin_eq ▸ hcond.2.2.2.2.1⟩
          rw [Finset.sum_eq_single d₀']
          · simp only [hcond, true_and, ↓reduceIte, mul_one]
            dsimp only [cfn]
            cases signed
            · simp
            · simp only [↓reduceIte]
              have hcop : Nat.Coprime d₀' p := (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd).symm
              rw [← hd_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
                  ArithmeticFunction.moebius_apply_prime hp_pr]
              push_cast; ring
          · intro d₀ _ hne
            rw [if_neg (fun h => hne h.2.2.2.2.2.2), mul_zero]
          · intro hnot; exact False.elim (hnot hd₀'_mem)
        · rw [if_neg hcond]
          symm
          apply Finset.sum_eq_zero; intro d₀ _
          rw [if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩), mul_zero] }

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
