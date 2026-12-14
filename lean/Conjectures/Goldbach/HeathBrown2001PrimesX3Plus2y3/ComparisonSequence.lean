import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicLFunction
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIEquidistribution

/-!
# Module 7A: Heath-Brown Comparison Sequence, Local Factor Identity & Sharp Chebyshev Bridge

Constructs the multiplicative comparison weight W_R(n) for Heath-Brown (2001) whose Type I
local density matches typeIDensity(d) = rhoCubic(d) * prod_{p | d} 1/(p + 1) identically,
and whose singular-series normalization reproduces localFactor(p) = 1 - (rho(p) - 1)/p.

Sections:
1. Local weight compPhiPrime(p) = (p * g(p) - 1) / (1 - g(p)) and multiplicative extension
   compPhi(r), explicit bounds |compPhiPrime p| <= 4, and the exact local factor identity
     (1 - 1/p^2) * (1 - g(p)) / (1 - 1/p) = localFactor(p).
2. Truncated comparison weight compWeight(R, n) and exact Type I equidistribution bound
   for compTypeISum(X, R, d).
3. Exact finite factorization of the Type I main term for squarefree d | Q:
     (1 / d) * sum_{r | Q} compPhi(r) * gcd(d, r) / r
       = (prod_{p | Q} compEulerFactor(p)) * typeIDensity(d).
4. Sharp prime-power bridge for compVonMangoldtSum(X, R):
     |compVonMangoldtSum(X, R) - sum_{n=1}^X Lambda(n)| <= 4 * R * log X
   for all X >= 1, R >= 1.
-/

namespace HeathBrown2001

open Finset ArithmeticFunction

/-! ## Section 1: Local Comparison Weight compPhi & Exact Local Factor Identity -/

/-- Local prime weight phi(p) = (p * g(p) - 1) / (1 - g(p)) where g(p) = typeIDensity p. -/
noncomputable def compPhiPrime (p : ℕ) : ℝ :=
  ((p : ℝ) * typeIDensity p - 1) / (1 - typeIDensity p)

/-- Local Euler factor E(p) = (1 - 1/p) / (1 - g(p)) for prime p, and 1 otherwise. -/
noncomputable def compEulerFactor (p : ℕ) : ℝ :=
  if p.Prime then (1 - 1 / (p : ℝ)) / (1 - typeIDensity p) else 1

/-- Multiplicative extension of compPhiPrime to squarefree integers (0 on non-squarefree). -/
noncomputable def compPhi (r : ℕ) : ℝ :=
  if Squarefree r then ∏ p ∈ r.primeFactors, compPhiPrime p else 0

lemma compPhi_one : compPhi 1 = 1 := by
  simp [compPhi]

lemma compPhi_zero : compPhi 0 = 0 := by
  simp [compPhi]

lemma compPhi_prime {p : ℕ} (hp : p.Prime) : compPhi p = compPhiPrime p := by
  simp [compPhi, hp.squarefree, hp.primeFactors]

lemma compPhi_eq_zero_of_not_squarefree {r : ℕ} (hr : ¬ Squarefree r) : compPhi r = 0 := by
  simp [compPhi, hr]

lemma compPhi_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    compPhi (m * n) = compPhi m * compPhi n := by
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · have hmn : Squarefree (m * n) := (Nat.squarefree_mul hcop).mpr ⟨hm, hn⟩
      simp only [compPhi, hm, hn, hmn, ↓reduceIte]
      rw [Nat.primeFactors_mul hm.ne_zero hn.ne_zero]
      have hdisj : Disjoint m.primeFactors n.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpm hpn
        have h1 : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
        have h2 : p ∣ n := Nat.dvd_of_mem_primeFactors hpn
        exact (Nat.prime_of_mem_primeFactors hpm).ne_one
          (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2))
      exact Finset.prod_union hdisj
    · have hmn : ¬ Squarefree (m * n) := fun h => hn h.of_mul_right
      simp [compPhi, hn, hmn]
  · have hmn : ¬ Squarefree (m * n) := fun h => hm h.of_mul_left
    simp [compPhi, hm, hmn]

lemma one_sub_typeIDensity_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - typeIDensity p := by
  linarith [typeIDensity_prime_lt_one hp]

lemma compEulerFactor_pos (p : ℕ) : 0 < compEulerFactor p := by
  unfold compEulerFactor
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hnum : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact div_pos hnum (one_sub_typeIDensity_pos hp)
  · norm_num

/-- Algebraic identity: 1 + compPhiPrime p / p = (1 - 1/p) / (1 - typeIDensity p). -/
lemma one_add_compPhiPrime_div {p : ℕ} (hp : p.Prime) :
    1 + compPhiPrime p / (p : ℝ) = compEulerFactor p := by
  unfold compPhiPrime compEulerFactor
  simp only [hp, ↓reduceIte]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hden : 1 - typeIDensity p ≠ 0 := (one_sub_typeIDensity_pos hp).ne'
  field_simp [hp0, hden]
  ring

/-- Algebraic identity: (1 + compPhiPrime p) / (p * compEulerFactor p) = typeIDensity p. -/
lemma one_add_compPhiPrime_div_euler {p : ℕ} (hp : p.Prime) :
    (1 + compPhiPrime p) / ((p : ℝ) * compEulerFactor p) = typeIDensity p := by
  unfold compPhiPrime compEulerFactor
  simp only [hp, ↓reduceIte]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hden : 1 - typeIDensity p ≠ 0 := (one_sub_typeIDensity_pos hp).ne'
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  field_simp [hp0, hden, hp1]
  ring

/-- Exact local factor identity linking coprimeLatticeDensity 1 = 1/zeta(2) and typeIDensity p
    to localFactor p = 1 - (cubicRootCount p - 1) / p for every prime p. -/
theorem localFactor_eq_coprime_mul_inv_compEulerFactor {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ) ^ 2) * (compEulerFactor p)⁻¹ = localFactor p := by
  unfold compEulerFactor localFactor
  simp only [hp, ↓reduceIte]
  rw [typeIDensity_prime hp, rhoCubic_eq_cubicRootCount]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have h1sub : 1 - 1 / (p : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  field_simp [hp0, hp1, hpm1, h1sub]
  ring

/-- Finite Euler product identity over any finite set P of primes:
      (prod_{p in P} (1 - 1/p^2)) * (prod_{p in P} compEulerFactor p)^(-1) = prod_{p in P} localFactor p. -/
theorem prod_localFactor_eq_coprime_mul_inv_compEulerFactor (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)) * (∏ p ∈ P, compEulerFactor p)⁻¹ =
      ∏ p ∈ P, localFactor p := by
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  exact localFactor_eq_coprime_mul_inv_compEulerFactor (hP p hp)

/-- Explicit uniform bound: |compPhiPrime p| <= 4 for every prime p. -/
lemma abs_compPhiPrime_le_four {p : ℕ} (hp : p.Prime) : |compPhiPrime p| ≤ 4 := by
  unfold compPhiPrime
  rw [typeIDensity_prime hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hden_pos : 0 < 1 - (rhoCubic p : ℝ) / ((p : ℝ) + 1) := by
    rw [← typeIDensity_prime hp]; exact one_sub_typeIDensity_pos hp
  -- Rewrite numerator / denominator cleanly:
  -- ((p * rho / (p + 1)) - 1) / (1 - rho / (p + 1)) = (p * rho - p - 1) / (p + 1 - rho).
  have hsimp : ((p : ℝ) * ((rhoCubic p : ℝ) / ((p : ℝ) + 1)) - 1) /
      (1 - (rhoCubic p : ℝ) / ((p : ℝ) + 1)) =
      ((p : ℝ) * (rhoCubic p : ℝ) - (p : ℝ) - 1) / ((p : ℝ) + 1 - (rhoCubic p : ℝ)) := by
    have hden2 : (p : ℝ) + 1 - (rhoCubic p : ℝ) ≠ 0 := by
      have : (rhoCubic p : ℝ) / ((p : ℝ) + 1) < 1 := by
        rw [← typeIDensity_prime hp]; exact typeIDensity_prime_lt_one hp
      have := (div_lt_one hp1_pos).mp this
      linarith
    field_simp [hp1_pos.ne', hden_pos.ne', hden2]
    ring
  rw [hsimp]
  by_cases hp5 : 5 ≤ p
  · have hrho_le3 : (rhoCubic p : ℝ) ≤ 3 := by exact_mod_cast rhoCubic_le_three_of_prime hp
    have hrho_nn : (0 : ℝ) ≤ (rhoCubic p : ℝ) := Nat.cast_nonneg _
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hden_ge : (p : ℝ) / 2 ≤ (p : ℝ) + 1 - (rhoCubic p : ℝ) := by linarith
    have hden_p : 0 < (p : ℝ) + 1 - (rhoCubic p : ℝ) := by linarith
    rw [abs_div, abs_of_pos hden_p, div_le_iff₀ hden_p]
    rw [abs_le]
    constructor <;> nlinarith
  · have hp_cases : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    rcases hp_cases with rfl | rfl
    · rw [rhoCubic_two]; norm_num
    · rw [rhoCubic_three]; norm_num

/-- Bound on |compPhi r| <= 4 ^ omega(r) for every natural number r. -/
lemma abs_compPhi_le_four_pow (r : ℕ) :
    |compPhi r| ≤ (4 : ℝ) ^ r.primeFactors.card := by
  unfold compPhi
  split_ifs with hr
  · rw [Finset.abs_prod]
    have hle : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∏ p ∈ S, |compPhiPrime p| ≤ (4 : ℝ) ^ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (abs_compPhiPrime_le_four (hS a (Finset.mem_insert_self a s)))
          (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
    exact hle r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  · rw [abs_zero]; positivity

/-! ## Section 2: Truncated Comparison Weight & Type I Equidistribution -/

/-- Truncated comparison weight W_R(n) = sum_{1 <= r <= R, r | n} compPhi(r). -/
noncomputable def compWeight (R n : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 R).filter (fun r => r ∣ n), compPhi r

/-- Type I sum of the comparison sequence: sum_{1 <= n <= X, d | n} W_R(n). -/
noncomputable def compTypeISum (X R d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), compWeight R n

/-- Number of integers n in [1, X] divisible by m equals X / m (for m >= 1). -/
lemma card_Icc_dvd (X m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 X).filter (fun n => m ∣ n)).card = X / m := by
  have hbij : (Finset.Icc 1 X).filter (fun n => m ∣ n) =
      (Finset.Icc 1 (X / m)).image (fun k => m * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le hm).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right m k⟩
      have := (Nat.le_div_iff_mul_le hm).mp hkX
      linarith
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (by omega) h)]
  simp

/-- Exact Type I swap identity for the comparison sequence. -/
theorem compTypeISum_eq_sum_div (X R d : ℕ) (hd : 1 ≤ d) :
    compTypeISum X R d =
      ∑ r ∈ Finset.Icc 1 R, compPhi r * ((X / Nat.lcm d r : ℕ) : ℝ) := by
  unfold compTypeISum compWeight
  trans ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
      ∑ r ∈ Finset.Icc 1 R, if r ∣ n then compPhi r else 0
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).filter (fun n => r ∣ n) =
      (Finset.Icc 1 X).filter (fun n => Nat.lcm d r ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Nat.lcm_dvd_iff]
    tauto
  rw [hfilt, card_Icc_dvd X (Nat.lcm d r) (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)))]
  ring

/-- Explicit Type I equidistribution bound for the comparison sequence:
      |compTypeISum X R d - (X / d) * sum_{r=1}^R compPhi(r) * gcd(d, r) / r|
        <= sum_{r=1}^R |compPhi(r)|. -/
theorem abs_compTypeISum_sub_le (X R d : ℕ) (hd : 1 ≤ d) :
    |compTypeISum X R d -
        ((X : ℝ) / (d : ℝ)) *
          ∑ r ∈ Finset.Icc 1 R, compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ))| ≤
      ∑ r ∈ Finset.Icc 1 R, |compPhi r| := by
  rw [compTypeISum_eq_sum_div X R d hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r hr => ?_))
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hlcm_pos : 0 < Nat.lcm d r := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hlcm_eq : ((X : ℝ) / (d : ℝ)) * (compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ))) =
      compPhi r * ((X : ℝ) / ((Nat.lcm d r : ℕ) : ℝ)) := by
    have hmul : (Nat.gcd d r : ℝ) * (Nat.lcm d r : ℝ) = (d : ℝ) * (r : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d r
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hl0 : (Nat.lcm d r : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
    field_simp [hd0, hr0, hl0]
    linear_combination compPhi r * (X : ℝ) * hmul
  rw [hlcm_eq, ← mul_sub, abs_mul]
  have hdiv_err : |((X / Nat.lcm d r : ℕ) : ℝ) - (X : ℝ) / ((Nat.lcm d r : ℕ) : ℝ)| ≤ 1 := by
    have hm_pos : (0 : ℝ) < (Nat.lcm d r : ℝ) := by exact_mod_cast hlcm_pos
    have hlo : (X : ℝ) / (Nat.lcm d r : ℝ) - 1 < ((X / Nat.lcm d r : ℕ) : ℝ) := by
      have h1 : X < (X / Nat.lcm d r + 1) * Nat.lcm d r := by
        have hmod := Nat.mod_lt X hlcm_pos
        have hdiv := Nat.div_add_mod X (Nat.lcm d r)
        nlinarith
      have h1R : (X : ℝ) < (((X / Nat.lcm d r : ℕ) : ℝ) + 1) * (Nat.lcm d r : ℝ) := by
        exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]
      linarith
    have hhi : ((X / Nat.lcm d r : ℕ) : ℝ) ≤ (X : ℝ) / (Nat.lcm d r : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self X (Nat.lcm d r)
    rw [abs_le]
    constructor <;> linarith
  calc |compPhi r| * |((X / Nat.lcm d r : ℕ) : ℝ) - (X : ℝ) / ((Nat.lcm d r : ℕ) : ℝ)|
      ≤ |compPhi r| * 1 := mul_le_mul_of_nonneg_left hdiv_err (abs_nonneg _)
    _ = |compPhi r| := mul_one _

/-! ## Section 3: Exact Finite Factorization of the Comparison Type I Main Term -/

/-- For any squarefree Q and divisor d | Q, the finite divisor sum factors exactly:
      (1 / d) * sum_{r | Q} compPhi(r) * (gcd(d, r) / r)
        = (prod_{p in Q.primeFactors} compEulerFactor p) * typeIDensity d. -/
theorem sum_divisors_compPhi_gcd_div_eq {Q d : ℕ} (hQ : Squarefree Q) (hdQ : d ∣ Q) :
    (1 / (d : ℝ)) *
        ∑ r ∈ Q.divisors, compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ)) =
      (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d := by
  have hd : Squarefree d := hQ.squarefree_of_dvd hdQ
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hd0 : d ≠ 0 := hd.ne_zero
  -- Induct on Q by peeling off a prime factor p | Q.
  induction Q using Nat.strongRecOn generalizing d with
  | ind Q ih =>
    by_cases hQ1 : Q = 1
    · subst hQ1
      have hd1 : d = 1 := Nat.eq_one_of_dvd_one hdQ
      subst hd1
      simp [compPhi_one, typeIDensity, rhoCubic_one]
    · obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQ1
      obtain ⟨M, rfl⟩ := hpQ
      have hM0 : M ≠ 0 := fun h => hQ0 (by simp [h])
      have hM_sqf : Squarefree M := hQ.of_mul_right
      have hpndvdM : ¬ p ∣ M := by
        intro hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hQ p (mul_dvd_mul_left p hpm)))
      have hcop_pM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hpndvdM
      have hM_lt : M < p * M := by
        have hp2 := hp.two_le
        have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
        nlinarith
      -- Split (p * M).divisors = M.divisors ∪ image (p * ·) M.divisors (disjoint).
      have hdiv_split : (p * M).divisors = M.divisors ∪ M.divisors.image (fun t => p * t) := by
        ext r
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hr, _⟩
          by_cases hpr : p ∣ r
          · rcases hpr with ⟨t, rfl⟩
            right
            refine ⟨t, ⟨?_, hM0⟩, rfl⟩
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hr
          · left
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left hr, hM0⟩
        · rintro (⟨hr, _⟩ | ⟨t, ⟨ht, _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hr p, hQ0⟩
          · exact ⟨mul_dvd_mul_left p ht, hQ0⟩
      have hdiv_disj : Disjoint M.divisors (M.divisors.image (fun t => p * t)) := by
        rw [Finset.disjoint_left]
        intro r hrM hrImg
        rcases Finset.mem_image.mp hrImg with ⟨t, _, rfl⟩
        have hr_dvd : p * t ∣ M := (Nat.mem_divisors.mp hrM).1
        exact hpndvdM (dvd_trans (dvd_mul_right p t) hr_dvd)
      have hpf : (p * M).primeFactors = insert p M.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hM0, hp.primeFactors]
        ext q; simp
      have hp_not_pf : p ∉ M.primeFactors := by
        simp [Nat.mem_primeFactors, hpndvdM]
      rw [hdiv_split, Finset.sum_union hdiv_disj,
        Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h),
        hpf, Finset.prod_insert hp_not_pf]
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨d', rfl⟩
        have hd'0 : d' ≠ 0 := fun h => hd0 (by simp [h])
        have hd'M : d' ∣ M := (mul_dvd_mul_iff_left hp.ne_zero).mp hdQ
        have hpd'_ndvd : ¬ p ∣ d' := fun h => hpndvdM (dvd_trans h hd'M)
        have hcop_pd' : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hpd'_ndvd
        have hih := ih M hM_lt hM_sqf hd'M (hM_sqf.squarefree_of_dvd hd'M) hM0 hd'0
        have hsum1 : ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd (p * d') t : ℝ) / (t : ℝ)) =
            ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d' t : ℝ) / (t : ℝ)) := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have hcop_pt : Nat.Coprime p t :=
            hp.coprime_iff_not_dvd.mpr (fun h => hpndvdM (dvd_trans h (Nat.mem_divisors.mp ht).1))
          rw [Nat.gcd_comm (p * d') t, Nat.Coprime.gcd_mul_left_cancel_right d' hcop_pt,
            Nat.gcd_comm t d']
        have hsum2 : ∑ t ∈ M.divisors, compPhi (p * t) * ((Nat.gcd (p * d') (p * t) : ℝ) / ((p * t : ℕ) : ℝ)) =
            compPhiPrime p * ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d' t : ℝ) / (t : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have hcop_pt : Nat.Coprime p t :=
            hp.coprime_iff_not_dvd.mpr (fun h => hpndvdM (dvd_trans h (Nat.mem_divisors.mp ht).1))
          rw [compPhi_mul_of_coprime hcop_pt, compPhi_prime hp, Nat.gcd_mul_left]
          push_cast
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          field_simp [hp0]
        rw [hsum1, hsum2, typeIDensity_mul_of_coprime hp.ne_zero hd'0 hcop_pd']
        have h1 : (1 / ((p * d' : ℕ) : ℝ)) *
            ((∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d' t : ℝ) / (t : ℝ))) +
             compPhiPrime p * ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d' t : ℝ) / (t : ℝ))) =
            ((1 + compPhiPrime p) / (p : ℝ)) *
              ((1 / (d' : ℝ)) * ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d' t : ℝ) / (t : ℝ))) := by
          push_cast; ring
        rw [h1, hih]
        have hloc := one_add_compPhiPrime_div_euler hp
        have hEne : compEulerFactor p ≠ 0 := (compEulerFactor_pos p).ne'
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hloc' : (1 + compPhiPrime p) / (p : ℝ) = compEulerFactor p * typeIDensity p := by
          rw [← hloc]
          field_simp [hp0, hEne]
        rw [hloc']
        ring
      · have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
        have hdM : d ∣ M := hcop_pd.symm.dvd_of_dvd_mul_left hdQ
        have hih := ih M hM_lt hM_sqf hdM hd hM0 hd0
        have hsum2 : ∑ t ∈ M.divisors, compPhi (p * t) * ((Nat.gcd d (p * t) : ℝ) / ((p * t : ℕ) : ℝ)) =
            (compPhiPrime p / (p : ℝ)) * ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d t : ℝ) / (t : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have hcop_pt : Nat.Coprime p t :=
            hp.coprime_iff_not_dvd.mpr (fun h => hpndvdM (dvd_trans h (Nat.mem_divisors.mp ht).1))
          rw [compPhi_mul_of_coprime hcop_pt, compPhi_prime hp,
            Nat.Coprime.gcd_mul_left_cancel_right t hcop_pd]
          push_cast
          ring
        rw [hsum2]
        have h1 : (1 / (d : ℝ)) *
            ((∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d t : ℝ) / (t : ℝ))) +
             compPhiPrime p / (p : ℝ) * ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d t : ℝ) / (t : ℝ))) =
            (1 + compPhiPrime p / (p : ℝ)) *
              ((1 / (d : ℝ)) * ∑ t ∈ M.divisors, compPhi t * ((Nat.gcd d t : ℝ) / (t : ℝ))) := by
          ring
        rw [h1, hih, one_add_compPhiPrime_div hp]
        ring

/-! ## Section 4: Sharp Prime-Power Bridge for compVonMangoldtSum -/

/-- Weighted von Mangoldt sum of the comparison sequence. -/
noncomputable def compVonMangoldtSum (X R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * compWeight R n

/-- Chebyshev psi function sum_{n=1}^X Lambda(n). -/
noncomputable def chebyshevPsi (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n

/-- On any prime power p^k (k >= 1), only r = 1 and (if p <= R) r = p are squarefree divisors
    of p^k in [1, R]. -/
lemma compWeight_prime_pow {R p k : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (hk : 1 ≤ k) :
    compWeight R (p ^ k) = if p ≤ R then 1 + compPhiPrime p else 1 := by
  unfold compWeight
  have h1mem : 1 ∈ (Finset.Icc 1 R).filter (fun r => r ∣ p ^ k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, one_dvd _⟩
  by_cases hpR : p ≤ R
  · simp only [hpR, ↓reduceIte]
    have hpmem : p ∈ (Finset.Icc 1 R).filter (fun r => r ∣ p ^ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpR⟩, dvd_pow_self p (by omega)⟩
    have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
    have hsub : ({1, p} : Finset ℕ) ⊆ (Finset.Icc 1 R).filter (fun r => r ∣ p ^ k) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact h1mem
      · exact hpmem
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne, compPhi_one, compPhi_prime hp]
    · intro r hr hnot
      have hrdvd : r ∣ p ^ k := (Finset.mem_filter.mp hr).2
      rcases (Nat.dvd_prime_pow hp).mp hrdvd with ⟨j, _, rfl⟩
      have hj0 : j ≠ 0 := by intro h; subst h; exact hnot (by simp)
      have hj1 : j ≠ 1 := by intro h; subst h; exact hnot (by simp)
      have hj2 : 2 ≤ j := by omega
      have hnsqf : ¬ Squarefree (p ^ j) := by
        intro hsq
        have hp2 : p * p ∣ p ^ j := by rw [← sq]; exact pow_dvd_pow p hj2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
      exact compPhi_eq_zero_of_not_squarefree hnsqf
  · simp only [hpR, ↓reduceIte]
    have hsub : ({1} : Finset ℕ) ⊆ (Finset.Icc 1 R).filter (fun r => r ∣ p ^ k) := by
      intro r hr; rw [Finset.mem_singleton.mp hr]; exact h1mem
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_singleton, compPhi_one]
    · intro r hr hnot
      have hrmem := Finset.mem_filter.mp hr
      have hrle : r ≤ R := (Finset.mem_Icc.mp hrmem.1).2
      rcases (Nat.dvd_prime_pow hp).mp hrmem.2 with ⟨j, _, rfl⟩
      have hj0 : j ≠ 0 := by intro h; subst h; exact hnot (by simp)
      have hp_le_pj : p ≤ p ^ j := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
      omega

/-- Sharp prime-power bridge:
      |compVonMangoldtSum X R - chebyshevPsi X| <= 4 * R * log X
    for every X >= 1 and R >= 1. -/
theorem abs_compVonMangoldtSum_sub_chebyshevPsi_le {X R : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R) :
    |compVonMangoldtSum X R - chebyshevPsi X| ≤ 4 * (R : ℝ) * Real.log (X : ℝ) := by
  classical
  unfold compVonMangoldtSum chebyshevPsi
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 X,
      ArithmeticFunction.vonMangoldt n * compWeight R n - ArithmeticFunction.vonMangoldt n =
        ArithmeticFunction.vonMangoldt n * (compWeight R n - 1) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hterm]
  -- Only prime powers p^k with p <= R contribute!
  let S := (Finset.Icc 1 X).filter (fun n => ∃ p k, p.Prime ∧ p ≤ R ∧ 1 ≤ k ∧ n = p ^ k)
  have hsum_S : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * (compWeight R n - 1) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (compWeight R n - 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
    by_cases hpp : IsPrimePow n
    · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
      have hpR : ¬ p ≤ R := fun hle => hnot (Finset.mem_filter.mpr ⟨hn, ⟨p, k, hp, hle, hk, rfl⟩⟩)
      rw [compWeight_prime_pow hR hp hk]
      simp [hpR]
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
  rw [hsum_S]
  -- Bound each term by 4 * Lambda(n), and group S by prime p in [1, R].
  have h1 : |∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (compWeight R n - 1)| ≤
      ∑ n ∈ S, 4 * ArithmeticFunction.vonMangoldt n := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n hn => ?_))
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, k, hp, hpR, hk, rfl⟩
    rw [compWeight_prime_pow hR hp hk]
    simp only [hpR, ↓reduceIte, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h4 := abs_compPhiPrime_le_four hp
    have := mul_le_mul_of_nonneg_left h4 (ArithmeticFunction.vonMangoldt_nonneg (n := p ^ k))
    linarith
  -- Group S into biUnion over primes p <= R of {p^k : 1 <= k <= Nat.log p X}.
  have hS_sub : S ⊆ ((Finset.Icc 1 R).filter Nat.Prime).biUnion
      (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k)) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp hmem.1).2
    rcases hmem.2 with ⟨p, k, hp, hpR, hk, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpR⟩, hp⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnX⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (((Finset.Icc 1 R).filter Nat.Prime) : Set ℕ)
      (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨k₂, hk₂, heq⟩
    have hp₁' : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp₂' : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hk₁_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
    have hdvd : p₁ ∣ p₂ ^ k₂ := by
      rw [heq]; exact dvd_pow_self p₁ (by omega)
    have h12 : p₁ ∣ p₂ := hp₁'.dvd_of_dvd_pow hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp₁' hp₂').mp h12)
  have h2 : ∑ n ∈ S, 4 * ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k),
          4 * ArithmeticFunction.vonMangoldt n := by
    calc ∑ n ∈ S, 4 * ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ ((Finset.Icc 1 R).filter Nat.Prime).biUnion
            (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k)),
            4 * ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            (fun _ _ _ => mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := Finset.sum_biUnion hdisj
  have hper_p : ∀ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k),
        4 * ArithmeticFunction.vonMangoldt n ≤ 4 * Real.log (X : ℝ) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hinj : Set.InjOn (fun k : ℕ => p ^ k) (Finset.Icc 1 (Nat.log p X) : Set ℕ) :=
      fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h
    rw [Finset.sum_image hinj]
    have hval : ∑ k ∈ Finset.Icc 1 (Nat.log p X), 4 * ArithmeticFunction.vonMangoldt (p ^ k) =
        ((Nat.log p X : ℕ) : ℝ) * (4 * Real.log (p : ℝ)) := by
      have heq : ∀ k ∈ Finset.Icc 1 (Nat.log p X),
          4 * ArithmeticFunction.vonMangoldt (p ^ k) = 4 * Real.log (p : ℝ) := by
        intro k hk
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (Finset.mem_Icc.mp hk).1; omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      simp
    rw [hval]
    have hpow : (p : ℝ) ^ (Nat.log p X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : X ≠ 0)
    have hlog : ((Nat.log p X : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have := Real.log_le_log (pow_pos hp_pos _) hpow
      rwa [Real.log_pow] at this
    linarith
  have h3 : ∑ p ∈ (Finset.Icc 1 R).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k),
          4 * ArithmeticFunction.vonMangoldt n ≤
      4 * (R : ℝ) * Real.log (X : ℝ) := by
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 R).filter Nat.Prime, (4 * Real.log (X : ℝ)) :=
          Finset.sum_le_sum hper_p
      _ = (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) * (4 * Real.log (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (4 * Real.log (X : ℝ)) := by
          have hcard : (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) ≤ (R : ℝ) := by
            have hle : ((Finset.Icc 1 R).filter Nat.Prime).card ≤ (Finset.Icc 1 R).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
            exact_mod_cast hle
          exact mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hX)))
      _ = 4 * (R : ℝ) * Real.log (X : ℝ) := by ring
  exact le_trans h1 (le_trans h2 h3)

end HeathBrown2001
