import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComparisonSequence
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.PrimeAndCoprimeReduction
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.LargeSieve

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Friedlander-Iwaniec (1998) Asymptotic Sieve Core Framework

This module implements the self-contained asymptotic sieve comparison framework for
`fiOddRep` against the multiplicative model `fiModelWeight`:

1. Exact rough-number sifting (`isRough`, `siftedSum`, `siftedCongSum`, `buchstabTerm`),
   exact 1-step and 2-step Buchstab identities, and exact prime-count extraction at
   `z = Nat.sqrt N + 1`.
2. Combinatorial upper/lower sieve weights (`IsUpperSieveWeight`, `IsLowerSieveWeight`),
   explicit Brun-Hooley truncated Mobius weights (`brunWeight`), and the symmetric
   sieve-comparison theorem (`siftedSum_comparison_bounds`).
3. Unconditional Type I coupling of `fiOddRep` and `fiScaledModel` using the compiled
   `TypeIEstimate.abs_fiCongCount_sub_main_le` and
   `ComparisonSequence.abs_sum_fiModelWeight_dvd_sub_main_le`.
4. Parity-breaking bilinear assembly (1-step and 2-step Buchstab discrepancies) and
   conditional main prime lower-bound theorems taking the remaining Type II / divisor /
   model prime-count bounds as explicit hypothesis parameters.
-/

/-! ### Section 1: Rough Numbers and Exact Buchstab Identities -/

/-- `n` has no prime factor strictly smaller than `z`. -/
def isRough (z n : ℕ) : Prop :=
  ∀ p < z, p.Prime → ¬ p ∣ n

instance instDecidableIsRough (z n : ℕ) : Decidable (isRough z n) :=
  Nat.decidableBallLT z (fun p _ => p.Prime → ¬ p ∣ n)

lemma isRough_one (z : ℕ) : isRough z 1 := by
  intro p _ hp hdvd
  exact hp.not_dvd_one hdvd

lemma isRough_two (n : ℕ) : isRough 2 n := by
  intro p hp_lt hp
  have := hp.two_le
  omega

lemma isRough_three_iff_odd {n : ℕ} : isRough 3 n ↔ Odd n := by
  constructor
  · intro h
    have h2 : ¬ 2 ∣ n := h 2 (by omega) Nat.prime_two
    exact Nat.odd_iff.mpr (by omega)
  · intro hodd p hp_lt hp hdvd
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    have hmod := Nat.odd_iff.mp hodd
    omega

lemma isRough_mono {y z n : ℕ} (hyz : y ≤ z) (h : isRough z n) : isRough y n := by
  intro p hp_lt hp
  exact h p (lt_of_lt_of_le hp_lt hyz) hp

lemma isRough_mul_iff {z a b : ℕ} : isRough z (a * b) ↔ isRough z a ∧ isRough z b := by
  constructor
  · intro h
    refine ⟨fun p hp_lt hp hd => h p hp_lt hp (dvd_mul_of_dvd_left hd b),
            fun p hp_lt hp hd => h p hp_lt hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha, hb⟩ p hp_lt hp hd
    rcases hp.dvd_mul.mp hd with hda | hdb
    · exact ha p hp_lt hp hda
    · exact hb p hp_lt hp hdb

lemma isRough_sqrt_succ_iff {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    isRough (Nat.sqrt N + 1) n ↔ n = 1 ∨ (n.Prime ∧ Nat.sqrt N < n) := by
  constructor
  · intro h
    by_cases h1 : n = 1
    · exact Or.inl h1
    · right
      have hne1 : n ≠ 1 := h1
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpd : p ∣ n := Nat.minFac_dvd n
      have hpgt : Nat.sqrt N < p := by
        by_contra hle
        push Not at hle
        exact h p (Nat.lt_succ_of_le hle) hp hpd
      have hprime : n.Prime := by
        by_contra hnotp
        have hsq : p ^ 2 ≤ n := by
          have := Nat.minFac_sq_le_self (by omega : 0 < n) hnotp
          simpa [p, sq] using this
        have hple : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith [hsq, hnN])
        omega
      have hpn : p = n := hprime.minFac_eq
      exact ⟨hprime, hpn ▸ hpgt⟩
  · rintro (rfl | ⟨hp, hgt⟩)
    · exact isRough_one _
    · intro q hq_lt hq hdvd
      have hqn : q = n := (hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one
      omega

/-- Sifted sum `S(w, N, z) = sum_{1 <= n <= N, isRough z n} w n`. -/
noncomputable def siftedSum (w : ℕ → ℝ) (N z : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => isRough z n), w n

/-- Sifted congruence sum `S_d(w, N, z) = sum_{1 <= m <= N / d, isRough z m} w (d * m)`. -/
noncomputable def siftedCongSum (w : ℕ → ℝ) (N d z : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => isRough z m), w (d * m)

/-- Single-prime Buchstab sum `B(w, N, y, z) = sum_{y <= p < z, p prime} S_p(w, N, p)`. -/
noncomputable def buchstabTerm (w : ℕ → ℝ) (N y z : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, siftedCongSum w N p p

lemma siftedSum_sub (a b : ℕ → ℝ) (N z : ℕ) :
    siftedSum (fun n => a n - b n) N z = siftedSum a N z - siftedSum b N z := by
  unfold siftedSum
  rw [Finset.sum_sub_distrib]

lemma siftedCongSum_sub (a b : ℕ → ℝ) (N d z : ℕ) :
    siftedCongSum (fun n => a n - b n) N d z = siftedCongSum a N d z - siftedCongSum b N d z := by
  unfold siftedCongSum
  rw [Finset.sum_sub_distrib]

lemma buchstabTerm_sub (a b : ℕ → ℝ) (N y z : ℕ) :
    buchstabTerm (fun n => a n - b n) N y z = buchstabTerm a N y z - buchstabTerm b N y z := by
  unfold buchstabTerm
  calc ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, siftedCongSum (fun n => a n - b n) N p p
      = ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime,
          (siftedCongSum a N p p - siftedCongSum b N p p) := by
        apply Finset.sum_congr rfl; intro p _; exact siftedCongSum_sub a b N p p
    _ = _ := by rw [Finset.sum_sub_distrib]

lemma siftedSum_smul (c : ℝ) (w : ℕ → ℝ) (N z : ℕ) :
    siftedSum (fun n => c * w n) N z = c * siftedSum w N z := by
  unfold siftedSum
  rw [Finset.mul_sum]

lemma siftedCongSum_one (w : ℕ → ℝ) (N z : ℕ) :
    siftedCongSum w N 1 z = siftedSum w N z := by
  unfold siftedCongSum siftedSum
  simp only [Nat.div_one, one_mul]

/-- Exact 1-step Buchstab identity: for `2 <= y <= z`,
`S(w, N, y) = S(w, N, z) + sum_{y <= p < z, p prime} S_p(w, N, p)`. -/
theorem buchstab_identity (w : ℕ → ℝ) (N y z : ℕ) (hy : 2 ≤ y) (hyz : y ≤ z) :
    siftedSum w N y = siftedSum w N z + buchstabTerm w N y z := by
  unfold siftedSum buchstabTerm siftedCongSum
  set A := (Finset.Icc 1 N).filter (fun n => isRough y n)
  set A_keep := A.filter (fun n => isRough z n)
  set A_drop := A.filter (fun n => ¬ isRough z n)
  have hpart : ∑ n ∈ A, w n = (∑ n ∈ A_keep, w n) + (∑ n ∈ A_drop, w n) :=
    (Finset.sum_filter_add_sum_filter_not A (fun n => isRough z n) w).symm
  have hkeep_eq : A_keep = (Finset.Icc 1 N).filter (fun n => isRough z n) := by
    ext n
    simp only [A_keep, A, Finset.mem_filter]
    exact ⟨fun ⟨⟨hI, _⟩, hz⟩ => ⟨hI, hz⟩, fun ⟨hI, hz⟩ => ⟨⟨hI, isRough_mono hyz hz⟩, hz⟩⟩
  rw [hpart, hkeep_eq]
  congr 1
  -- Bijection between A_drop and Sigma (p in [y, z-1] prime) (m in [1, N/p] rough p) via (p, m) -> p * m
  rw [Finset.sum_sigma']
  refine (Finset.sum_nbij (fun pm => pm.1 * pm.2) ?_ ?_ ?_ ?_).symm
  · intro pm hpm
    rw [Finset.mem_sigma] at hpm
    rcases hpm with ⟨hp_mem, hm_mem⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp_mem hm_mem
    rcases hp_mem with ⟨⟨hpy, hpz⟩, hp_prime⟩
    rcases hm_mem with ⟨⟨hm1, hmN⟩, hm_rough⟩
    have hp_pos : 0 < pm.1 := hp_prime.pos
    have hpm_le : pm.1 * pm.2 ≤ N := by
      have := (Nat.le_div_iff_mul_le hp_pos).mp hmN
      rwa [mul_comm] at this
    have hpm_ge1 : 1 ≤ pm.1 * pm.2 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp_pos.ne' (by omega))
    have hrough_y : isRough y (pm.1 * pm.2) := by
      rw [isRough_mul_iff]
      refine ⟨fun q hq_lt hq hdvd => ?_, isRough_mono hpy hm_rough⟩
      have hqp : q = pm.1 := (hp_prime.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one
      omega
    have hnot_z : ¬ isRough z (pm.1 * pm.2) := by
      intro hrz
      have hp_lt_z : pm.1 < z := by omega
      exact hrz pm.1 hp_lt_z hp_prime (dvd_mul_right pm.1 pm.2)
    simp only [A_drop, A, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hpm_ge1, hpm_le⟩, hrough_y⟩, hnot_z⟩
  · intro pm1 hpm1 pm2 hpm2 heq
    have hmin : ∀ (pm : Σ _ : ℕ, ℕ),
        pm ∈ ((Finset.Icc y (z - 1)).filter Nat.Prime).sigma
          (fun p => (Finset.Icc 1 (N / p)).filter (fun m => isRough p m)) →
        (pm.1 * pm.2).minFac = pm.1 := by
      intro pm hpm
      rw [Finset.mem_sigma] at hpm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hpm
      rcases hpm with ⟨⟨_, hp_prime⟩, ⟨⟨hm1, _⟩, hm_rough⟩⟩
      have hne1 : pm.1 * pm.2 ≠ 1 := by
        have := hp_prime.two_le; nlinarith
      have hmf_prime : (pm.1 * pm.2).minFac.Prime := Nat.minFac_prime hne1
      have hmf_le : (pm.1 * pm.2).minFac ≤ pm.1 :=
        Nat.minFac_le_of_dvd hp_prime.two_le (dvd_mul_right pm.1 pm.2)
      have hmf_dvd : (pm.1 * pm.2).minFac ∣ pm.1 * pm.2 := Nat.minFac_dvd _
      rcases hmf_prime.dvd_mul.mp hmf_dvd with h1 | h2
      · exact (hp_prime.eq_one_or_self_of_dvd _ h1).resolve_left hmf_prime.ne_one
      · by_contra hne
        have hlt : (pm.1 * pm.2).minFac < pm.1 := lt_of_le_of_ne hmf_le hne
        exact hm_rough _ hlt hmf_prime h2
    have hpm1' : pm1 ∈ ((Finset.Icc y (z - 1)).filter Nat.Prime).sigma
        (fun p => (Finset.Icc 1 (N / p)).filter (fun m => isRough p m)) :=
      Finset.mem_coe.mp hpm1
    have hpm2' : pm2 ∈ ((Finset.Icc y (z - 1)).filter Nat.Prime).sigma
        (fun p => (Finset.Icc 1 (N / p)).filter (fun m => isRough p m)) :=
      Finset.mem_coe.mp hpm2
    have hp1 : (pm1.1 * pm1.2).minFac = pm1.1 := hmin pm1 hpm1'
    have hp2 : (pm2.1 * pm2.2).minFac = pm2.1 := hmin pm2 hpm2'
    dsimp only at heq
    have hfst : pm1.1 = pm2.1 := by rw [← hp1, heq, hp2]
    have hp1_pos : 0 < pm1.1 := by
      rw [Finset.mem_sigma] at hpm1'
      exact (Finset.mem_filter.mp hpm1'.1).2.pos
    have hsnd : pm1.2 = pm2.2 := by
      rw [hfst] at heq
      have hp2_pos : 0 < pm2.1 := hfst ▸ hp1_pos
      exact Nat.eq_of_mul_eq_mul_left hp2_pos heq
    cases pm1; cases pm2
    simp only at hfst hsnd
    subst hfst; subst hsnd; rfl
  · intro n hn
    simp only [Finset.mem_coe, A_drop, A, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨⟨hn1, hnN⟩, hrough_y⟩, hnot_z⟩
    have hne1 : n ≠ 1 := by
      intro h1; subst h1; exact hnot_z (isRough_one z)
    set p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne1
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hp_lt_z : p < z := by
      by_contra hge
      push Not at hge
      apply hnot_z
      intro q hq_lt hq hdvd
      have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hdvd
      omega
    have hpy : y ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hrough_y p hlt hp_prime hpd
    set m := n / p
    have hpm_eq : p * m = n := Nat.mul_div_cancel' hpd
    have hm1 : 1 ≤ m := by
      have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hpd
      exact Nat.div_pos hp_le_n hp_prime.pos
    have hmN : m ≤ N / p := Nat.div_le_div_right hnN
    have hm_rough : isRough p m := by
      intro q hq_lt hq hqm
      have hqn : q ∣ n := dvd_trans hqm (hpm_eq ▸ dvd_mul_left m p)
      have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
      omega
    refine ⟨⟨p, m⟩, ?_, hpm_eq⟩
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpy, Nat.le_sub_one_of_lt hp_lt_z⟩, hp_prime⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hm_rough⟩⟩
  · intro _ _; rfl

/-- Exact Buchstab identity on multiples of `d`: for `1 <= d` and `2 <= y <= z`,
`S_d(w, N, y) = S_d(w, N, z) + sum_{y <= p < z, p prime} S_{d * p}(w, N, p)`. -/
theorem buchstab_cong_identity (w : ℕ → ℝ) (N d y z : ℕ) (_hd : 1 ≤ d)
    (hy : 2 ≤ y) (hyz : y ≤ z) :
    siftedCongSum w N d y = siftedCongSum w N d z +
      ∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, siftedCongSum w N (d * p) p := by
  have h := buchstab_identity (fun m => w (d * m)) (N / d) y z hy hyz
  unfold siftedCongSum at h ⊢
  unfold siftedSum buchstabTerm at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  unfold siftedCongSum
  rw [Nat.div_div_eq_div_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_assoc]

/-- Exact 2-step Buchstab identity splitting `[y, z)` at `u` (`2 <= y <= u <= z`):
`S(w, N, z) = S(w, N, y) - sum_{y <= p < u} S_p(w, N, y)
              + sum_{y <= p < u} sum_{y <= q < p} S_{p * q}(w, N, q)
              - B(w, N, u, z)`. -/
theorem buchstab_two_step_identity (w : ℕ → ℝ) (N y u z : ℕ)
    (hy : 2 ≤ y) (hyu : y ≤ u) (huz : u ≤ z) :
    siftedSum w N z =
      siftedSum w N y
      - ∑ p ∈ (Finset.Icc y (u - 1)).filter Nat.Prime, siftedCongSum w N p y
      + ∑ p ∈ (Finset.Icc y (u - 1)).filter Nat.Prime,
          ∑ q ∈ (Finset.Icc y (p - 1)).filter Nat.Prime, siftedCongSum w N (p * q) q
      - buchstabTerm w N u z := by
  have h1 := buchstab_identity w N y u hy hyu
  have h2 := buchstab_identity w N u z (le_trans hy hyu) huz
  have hstep2 : buchstabTerm w N y u =
      (∑ p ∈ (Finset.Icc y (u - 1)).filter Nat.Prime, siftedCongSum w N p y) -
      (∑ p ∈ (Finset.Icc y (u - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc y (p - 1)).filter Nat.Prime, siftedCongSum w N (p * q) q) := by
    unfold buchstabTerm
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hbc := buchstab_cong_identity w N p y p hp.2.pos hy hp.1.1
    linarith
  linarith

/-- At `z = Nat.sqrt N + 1`, the sifted sum isolates `n = 1` and all primes `Nat.sqrt N < p <= N`. -/
theorem siftedSum_sqrt_succ_eq_prime_sum (w : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    siftedSum w N (Nat.sqrt N + 1) =
      w 1 + ∑ p ∈ (Finset.Icc (Nat.sqrt N + 1) N).filter Nat.Prime, w p := by
  unfold siftedSum
  have hset : (Finset.Icc 1 N).filter (fun n => isRough (Nat.sqrt N + 1) n) =
      insert 1 ((Finset.Icc (Nat.sqrt N + 1) N).filter Nat.Prime) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hrough⟩
      rcases (isRough_sqrt_succ_iff hn1 hnN).mp hrough with rfl | ⟨hp, hgt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, hnN⟩, hp⟩
    · rintro (rfl | ⟨⟨hgt, hnN⟩, hp⟩)
      · exact ⟨⟨le_rfl, hN⟩, isRough_one _⟩
      · exact ⟨⟨hp.one_le, hnN⟩, (isRough_sqrt_succ_iff hp.one_le hnN).mpr (Or.inr ⟨hp, by omega⟩)⟩
  have hnotmem : (1 : ℕ) ∉ (Finset.Icc (Nat.sqrt N + 1) N).filter Nat.Prime := by
    simp only [Finset.mem_filter, not_and]
    intro _; exact Nat.not_prime_one
  rw [hset, Finset.sum_insert hnotmem]

/-! ### Section 2: Combinatorial Sieve Weights, Brun-Hooley Weights, and Sieve Comparison -/

/-- Odd squarefree integer whose prime factors are all strictly less than `z`. -/
def IsOddSmoothSqf (z d : ℕ) : Prop :=
  Odd d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z

/-- Upper-bound sieve weight at sifting limit `z` and level `D`. -/
def IsUpperSieveWeight (z D : ℕ) (lam : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, lam d ≠ 0 → d ≤ D ∧ IsOddSmoothSqf z d) ∧
  (∀ n : ℕ, 1 ≤ n → Odd n → (if isRough z n then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, lam d)

/-- Lower-bound sieve weight at sifting limit `z` and level `D`. -/
def IsLowerSieveWeight (z D : ℕ) (lam : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, lam d ≠ 0 → d ≤ D ∧ IsOddSmoothSqf z d) ∧
  (∀ n : ℕ, 1 ≤ n → Odd n → ∑ d ∈ n.divisors, lam d ≤ (if isRough z n then (1 : ℝ) else 0))

/-- Congruence sum `A_d(N) = sum_{1 <= n <= N, d | n} w n`. -/
noncomputable def congSum (w : ℕ → ℝ) (N d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), w n

/-- Explicit Brun-Hooley truncated Mobius weight supported on odd squarefree `z`-smooth `d`
with at most `r` distinct prime factors. -/
noncomputable def brunWeight (z r d : ℕ) : ℝ := by
  letI := Classical.propDecidable
  exact if IsOddSmoothSqf z d ∧ d.primeFactors.card ≤ r then
    (ArithmeticFunction.moebius d : ℝ)
  else 0

/-- Elementary alternating binomial sum identity:
`sum_{j=0}^r (-1)^j * C(m, j) = (-1)^r * C(m - 1, r)` for `m >= 1`. -/
lemma alternating_choose_sum (m r : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : Nat.choose m (r + 1) = Nat.choose (m - 1) r + Nat.choose (m - 1) (r + 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
      simpa [Nat.succ_sub_one] using Nat.choose_succ_succ k r
    rw [hch]
    push_cast
    rw [pow_succ]
    ring

lemma alternating_choose_sum_nonneg_even (m k : ℕ) (hm : 1 ≤ m) :
    0 ≤ ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) := by
  rw [alternating_choose_sum m (2 * k) hm]
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hpow, one_mul]
  exact Nat.cast_nonneg _

lemma alternating_choose_sum_nonpos_odd (m k : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (2 * k + 1 + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) ≤ 0 := by
  rw [alternating_choose_sum m (2 * k + 1) hm]
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow]
  have hnn : (0 : ℝ) ≤ (Nat.choose (m - 1) (2 * k + 1) : ℝ) := Nat.cast_nonneg _
  linarith

/-- For any odd `n >= 1`, `sum_{d | n} brunWeight z r d` equals the truncated alternating
binomial sum over the `z`-small prime factors of `n`. -/
lemma brunWeight_sum_divisors_eq {z r n : ℕ} (hn1 : 1 ≤ n) (hodd : Odd n) :
    ∑ d ∈ n.divisors, brunWeight z r d =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ j * (Nat.choose (n.primeFactors.filter (fun p => p < z)).card j : ℝ) := by
  classical
  set S := n.primeFactors.filter (fun p => p < z)
  have hne0 : n ≠ 0 := by omega
  -- Restrict divisor sum to odd z-smooth squarefree divisors with <= r prime factors
  have hfilt : ∑ d ∈ n.divisors, brunWeight z r d =
      ∑ d ∈ n.divisors.filter (fun d => IsOddSmoothSqf z d ∧ d.primeFactors.card ≤ r),
        (ArithmeticFunction.moebius d : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro d _
    unfold brunWeight
    split_ifs <;> rfl
  rw [hfilt]
  -- Bijection with subsets T ⊆ S of cardinality <= r via T -> ∏ p ∈ T, p
  set P := S.powerset.filter (fun T => T.card ≤ r)
  have hprime_dvd_prod : ∀ {q : ℕ} (hq : q.Prime) (U : Finset ℕ),
      q ∣ ∏ p ∈ U, p ↔ ∃ p ∈ U, q ∣ p := by
    intro q hq U
    induction U using Finset.induction_on with
    | empty =>
      simp [hq.not_dvd_one]
    | @insert a U ha ih =>
      rw [Finset.prod_insert ha, hq.dvd_mul, ih]
      simp [exists_eq_or_imp]
  have hcardFactors_prod : ∀ (U : Finset ℕ), (∀ p ∈ U, p.Prime) →
      ArithmeticFunction.cardFactors (∏ p ∈ U, p) = U.card := by
    intro U hUp
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      have ha_p : a.Prime := hUp a (Finset.mem_insert_self a U)
      have hUp' : ∀ p ∈ U, p.Prime := fun p hp => hUp p (Finset.mem_insert_of_mem hp)
      have hU_ne : (∏ p ∈ U, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p hp => (hUp' p hp).ne_zero)
      rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul ha_p.ne_zero hU_ne,
        ArithmeticFunction.cardFactors_apply_prime ha_p, ih hUp', Finset.card_insert_of_notMem ha]
      omega
  have hbij : ∑ d ∈ n.divisors.filter (fun d => IsOddSmoothSqf z d ∧ d.primeFactors.card ≤ r),
        (ArithmeticFunction.moebius d : ℝ) =
      ∑ T ∈ P, (-1 : ℝ) ^ T.card := by
    refine (Finset.sum_nbij (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_).symm
    · intro T hT
      simp only [P, Finset.mem_filter, Finset.mem_powerset] at hT
      rcases hT with ⟨hTS, hTcard⟩
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hTS hp)).1).1
      have hTdvd : (∏ p ∈ T, p) ∣ n := by
        have hsub : T ⊆ n.primeFactors := fun p hp => (Finset.mem_filter.mp (hTS hp)).1
        exact dvd_trans (Finset.prod_dvd_prod_of_subset T n.primeFactors id hsub)
          (Nat.prod_primeFactors_dvd n)
      have hTsqf : Squarefree (∏ p ∈ T, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hq hq2
        have hq_mem : q ∈ T := by
          have hq1 : q ∣ ∏ p ∈ T, p := dvd_trans (dvd_mul_left q q) hq2
          rcases (hprime_dvd_prod hq T).mp hq1 with ⟨p, hpT, hqp⟩
          have hp_eq : q = p := ((hTprime p hpT).eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
          exact hp_eq ▸ hpT
        have hsplit : ∏ p ∈ T, p = q * ∏ p ∈ T.erase q, p := (Finset.mul_prod_erase T id hq_mem).symm
        rw [hsplit] at hq2
        have hq_rest : q ∣ ∏ p ∈ T.erase q, p :=
          (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
        rcases (hprime_dvd_prod hq (T.erase q)).mp hq_rest with ⟨p, hpE, hqp⟩
        have hpT : p ∈ T := Finset.mem_of_mem_erase hpE
        have hp_eq : q = p := ((hTprime p hpT).eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
        exact (Finset.ne_of_mem_erase hpE) hp_eq.symm
      have hTpf : (∏ p ∈ T, p).primeFactors = T := by
        ext p
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hdvd, _⟩
          rcases (hprime_dvd_prod hp T).mp hdvd with ⟨q, hqT, hpq⟩
          have hpeq : p = q := ((hTprime q hqT).eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
          exact hpeq ▸ hqT
        · intro hpT
          exact ⟨hTprime p hpT, Finset.dvd_prod_of_mem id hpT, hTsqf.ne_zero⟩
      have hTodd : Odd (∏ p ∈ T, p) := hodd.of_dvd_nat hTdvd
      have hTsmooth : ∀ p ∈ (∏ p ∈ T, p).primeFactors, p < z := by
        rw [hTpf]
        intro p hpT
        exact (Finset.mem_filter.mp (hTS hpT)).2
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hTdvd, hne0⟩, ⟨⟨hTodd, hTsqf, hTsmooth⟩, by rw [hTpf]; exact hTcard⟩⟩
    · intro T1 hT1 T2 hT2 heq
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
      have hpf_eq : ∀ T ⊆ S, (∏ p ∈ T, p).primeFactors = T := by
        intro T hTS
        have hTprime : ∀ p ∈ T, p.Prime := fun p hp =>
          (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hTS hp)).1).1
        ext p
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hdvd, _⟩
          rcases (hprime_dvd_prod hp T).mp hdvd with ⟨q, hqT, hpq⟩
          have hpeq : p = q := ((hTprime q hqT).eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
          exact hpeq ▸ hqT
        · intro hpT
          refine ⟨hTprime p hpT, Finset.dvd_prod_of_mem id hpT, ?_⟩
          exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hTprime q hq).ne_zero)
      dsimp only at heq
      rw [← hpf_eq T1 hT1.1, ← hpf_eq T2 hT2.1, heq]
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdn, _⟩, ⟨⟨_, hdsqf, hdsmooth⟩, hdcard⟩⟩
      have hd_sub : d.primeFactors ⊆ S := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨?_, hdsmooth p hp⟩
        rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hpd, _⟩
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpd hdn, hne0⟩
      refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hdsqf⟩
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hd_sub, hdcard⟩
    · intro T hT
      simp only [P, Finset.mem_filter, Finset.mem_powerset] at hT
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hT.1 hp)).1).1
      have hTsqf : Squarefree (∏ p ∈ T, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hq hq2
        have hq_mem : q ∈ T := by
          have hq1 : q ∣ ∏ p ∈ T, p := dvd_trans (dvd_mul_left q q) hq2
          rcases (hprime_dvd_prod hq T).mp hq1 with ⟨p, hpT, hqp⟩
          have hp_eq : q = p := ((hTprime p hpT).eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
          exact hp_eq ▸ hpT
        have hsplit : ∏ p ∈ T, p = q * ∏ p ∈ T.erase q, p := (Finset.mul_prod_erase T id hq_mem).symm
        rw [hsplit] at hq2
        have hq_rest : q ∣ ∏ p ∈ T.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
        rcases (hprime_dvd_prod hq (T.erase q)).mp hq_rest with ⟨p, hpE, hqp⟩
        have hpT : p ∈ T := Finset.mem_of_mem_erase hpE
        have hp_eq : q = p := ((hTprime p hpT).eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
        exact (Finset.ne_of_mem_erase hpE) hp_eq.symm
      rw [ArithmeticFunction.moebius_apply_of_squarefree hTsqf, hcardFactors_prod T hTprime]
      simp [Int.cast_pow]
  rw [hbij]
  -- Group P by cardinality j in Finset.range (r + 1)
  have hgroup : ∑ T ∈ P, (-1 : ℝ) ^ T.card =
      ∑ j ∈ Finset.range (r + 1), ∑ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card := by
    have hdisj : P = (Finset.range (r + 1)).biUnion (fun j => S.powersetCard j) := by
      ext T
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hTS, hcard⟩
        exact ⟨T.card, by omega, hTS, rfl⟩
      · rintro ⟨j, hj, hTS, hcard⟩
        exact ⟨hTS, by omega⟩
    rw [hdisj, Finset.sum_biUnion]
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    rw [Finset.mem_powersetCard] at hTi hTj
    exact hij (hTi.2.symm.trans hTj.2)
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro j _
  calc ∑ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card
      = ∑ _T ∈ S.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl; intro T hT
        rw [(Finset.mem_powersetCard.mp hT).2]
    _ = ((S.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
        rw [Finset.card_powersetCard]; ring

/-- Brun-Hooley weight with even truncation `2 * k` is a valid upper sieve weight. -/
theorem brunWeight_isUpper_even (z k D : ℕ)
    (hD : ∀ d : ℕ, IsOddSmoothSqf z d → d.primeFactors.card ≤ 2 * k → d ≤ D) :
    IsUpperSieveWeight z D (brunWeight z (2 * k)) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    unfold brunWeight at hd
    split_ifs at hd with h
    · exact ⟨hD d h.1 h.2, h.1⟩
    · exact (hd rfl).elim
  · intro n hn1 hodd
    rw [brunWeight_sum_divisors_eq hn1 hodd]
    set S := n.primeFactors.filter (fun p => p < z)
    by_cases hS : S.card = 0
    · have hrough : isRough z n := by
        intro p hp_lt hp hdvd
        have hmem : p ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, hp_lt⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      simp only [hrough, ↓reduceIte, hS]
      have hsum : ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨t, rfl⟩
          simp
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      linarith
    · have hnot : ¬ isRough z n := by
        intro hrough
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
        rcases Finset.mem_filter.mp hp with ⟨hpf, hlt⟩
        rcases Nat.mem_primeFactors.mp hpf with ⟨hp_prime, hpd, _⟩
        exact hrough p hlt hp_prime hpd
      simp only [hnot, ↓reduceIte]
      exact alternating_choose_sum_nonneg_even S.card k (Nat.pos_of_ne_zero hS)

/-- Brun-Hooley weight with odd truncation `2 * k + 1` is a valid lower sieve weight. -/
theorem brunWeight_isLower_odd (z k D : ℕ)
    (hD : ∀ d : ℕ, IsOddSmoothSqf z d → d.primeFactors.card ≤ 2 * k + 1 → d ≤ D) :
    IsLowerSieveWeight z D (brunWeight z (2 * k + 1)) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    unfold brunWeight at hd
    split_ifs at hd with h
    · exact ⟨hD d h.1 h.2, h.1⟩
    · exact (hd rfl).elim
  · intro n hn1 hodd
    rw [brunWeight_sum_divisors_eq hn1 hodd]
    set S := n.primeFactors.filter (fun p => p < z)
    by_cases hS : S.card = 0
    · have hrough : isRough z n := by
        intro p hp_lt hp hdvd
        have hmem : p ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, hp_lt⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      simp only [hrough, ↓reduceIte, hS]
      have hsum : ∑ j ∈ Finset.range (2 * k + 1 + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨t, rfl⟩
          simp
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      linarith
    · have hnot : ¬ isRough z n := by
        intro hrough
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
        rcases Finset.mem_filter.mp hp with ⟨hpf, hlt⟩
        rcases Nat.mem_primeFactors.mp hpf with ⟨hp_prime, hpd, _⟩
        exact hrough p hlt hp_prime hpd
      simp only [hnot, ↓reduceIte]
      exact alternating_choose_sum_nonpos_odd S.card k (Nat.pos_of_ne_zero hS)

/-- Interchange of summation for any weight `lam` supported on `1 <= d <= D` with `IsOddSmoothSqf z d`. -/
lemma sum_divisors_interchange (w lam : ℕ → ℝ) (N z D : ℕ)
    (hsupp : ∀ d : ℕ, lam d ≠ 0 → d ≤ D ∧ IsOddSmoothSqf z d) :
    letI := Classical.propDecidable
    ∑ n ∈ Finset.Icc 1 N, w n * (∑ d ∈ n.divisors, lam d) =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d), lam d * congSum w N d := by
  classical
  set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
  have hinner : ∀ n ∈ Finset.Icc 1 N,
      ∑ d ∈ n.divisors, lam d = ∑ d ∈ S, if d ∣ n then lam d else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; omega
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.mem_divisors.mpr ⟨hd.2, hn0⟩
    · intro d hd
      simp only [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_filter, S, Finset.mem_Icc] at hd
      by_contra hne
      have hs := hsupp d hne
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hs.2.2.1.ne_zero
      exact hd.2 ⟨⟨⟨hd1, hs.1⟩, hs.2⟩, hd.1.1⟩
    · intro _ _; rfl
  calc ∑ n ∈ Finset.Icc 1 N, w n * (∑ d ∈ n.divisors, lam d)
      = ∑ n ∈ Finset.Icc 1 N, w n * (∑ d ∈ S, if d ∣ n then lam d else 0) := by
        apply Finset.sum_congr rfl; intro n hn; rw [hinner n hn]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ S, if d ∣ n then lam d * w n else 0 := by
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        split_ifs <;> ring
    _ = ∑ d ∈ S, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then lam d * w n else 0 := Finset.sum_comm
    _ = ∑ d ∈ S, lam d * congSum w N d := by
        apply Finset.sum_congr rfl; intro d _
        unfold congSum
        rw [← Finset.sum_filter, Finset.mul_sum]

/-- Upper sieve bound for nonnegative weights vanishing on even integers. -/
theorem siftedSum_le_of_isUpperSieveWeight {w lam : ℕ → ℝ} {N z D : ℕ}
    (hw_nn : ∀ n : ℕ, 0 ≤ w n) (hw_even : ∀ n : ℕ, Even n → w n = 0)
    (hlam : IsUpperSieveWeight z D lam) :
    letI := Classical.propDecidable
    siftedSum w N z ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d), lam d * congSum w N d := by
  classical
  rw [← sum_divisors_interchange w lam N z D hlam.1]
  unfold siftedSum
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hw_even n hev]; simp
  · have hineq := hlam.2 n hn1 hodd
    have hmul := mul_le_mul_of_nonneg_left hineq (hw_nn n)
    simpa [mul_ite] using hmul

/-- Lower sieve bound for nonnegative weights vanishing on even integers. -/
theorem siftedSum_ge_of_isLowerSieveWeight {w lam : ℕ → ℝ} {N z D : ℕ}
    (hw_nn : ∀ n : ℕ, 0 ≤ w n) (hw_even : ∀ n : ℕ, Even n → w n = 0)
    (hlam : IsLowerSieveWeight z D lam) :
    letI := Classical.propDecidable
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d), lam d * congSum w N d ≤
      siftedSum w N z := by
  classical
  rw [← sum_divisors_interchange w lam N z D hlam.1]
  unfold siftedSum
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hw_even n hev]; simp
  · have hineq := hlam.2 n hn1 hodd
    have hmul := mul_le_mul_of_nonneg_left hineq (hw_nn n)
    simpa [mul_ite] using hmul

/-- Symmetric sieve comparison theorem: if `a` and `b` share the same Type I main term `g d * X`,
then `|S(a, N, z) - S(b, N, z)|` is bounded by the sieve weight gap plus the Type I remainders. -/
theorem siftedSum_comparison_bounds {a b g lamU lamL : ℕ → ℝ} {N z D : ℕ} {X : ℝ}
    (ha_nn : ∀ n : ℕ, 0 ≤ a n) (ha_even : ∀ n : ℕ, Even n → a n = 0)
    (hb_nn : ∀ n : ℕ, 0 ≤ b n) (hb_even : ∀ n : ℕ, Even n → b n = 0)
    (hU : IsUpperSieveWeight z D lamU) (hL : IsLowerSieveWeight z D lamL) :
    letI := Classical.propDecidable
    let S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
    |siftedSum a N z - siftedSum b N z| ≤
      |X| * |∑ d ∈ S, (lamU d - lamL d) * g d| +
      ∑ d ∈ S, max |lamU d| |lamL d| *
        (|congSum a N d - g d * X| + |congSum b N d - g d * X|) := by
  classical
  set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
  have haU := siftedSum_le_of_isUpperSieveWeight ha_nn ha_even hU (N := N)
  have haL := siftedSum_ge_of_isLowerSieveWeight ha_nn ha_even hL (N := N)
  have hbU := siftedSum_le_of_isUpperSieveWeight hb_nn hb_even hU (N := N)
  have hbL := siftedSum_ge_of_isLowerSieveWeight hb_nn hb_even hL (N := N)
  have hmain_bound : ∀ (f1 f2 : ℕ → ℝ) (w1 w2 : ℕ → ℝ),
      (∀ d ∈ S, |f1 d| ≤ max |lamU d| |lamL d|) →
      (∀ d ∈ S, |f2 d| ≤ max |lamU d| |lamL d|) →
      |∑ d ∈ S, (f1 d * (congSum w1 N d - g d * X) - f2 d * (congSum w2 N d - g d * X))| ≤
        ∑ d ∈ S, max |lamU d| |lamL d| *
          (|congSum w1 N d - g d * X| + |congSum w2 N d - g d * X|) := by
    intro f1 f2 w1 w2 hf1 hf2
    calc |∑ d ∈ S, (f1 d * (congSum w1 N d - g d * X) - f2 d * (congSum w2 N d - g d * X))|
        ≤ ∑ d ∈ S, |f1 d * (congSum w1 N d - g d * X) - f2 d * (congSum w2 N d - g d * X)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, max |lamU d| |lamL d| *
            (|congSum w1 N d - g d * X| + |congSum w2 N d - g d * X|) := by
          apply Finset.sum_le_sum; intro d hd
          have htri := abs_sub (f1 d * (congSum w1 N d - g d * X)) (f2 d * (congSum w2 N d - g d * X))
          rw [abs_mul, abs_mul] at htri
          have h1 := mul_le_mul_of_nonneg_right (hf1 d hd) (abs_nonneg (congSum w1 N d - g d * X))
          have h2 := mul_le_mul_of_nonneg_right (hf2 d hd) (abs_nonneg (congSum w2 N d - g d * X))
          linarith
  rw [abs_le]
  constructor
  · -- Lower bound: S(a) - S(b) >= sum lamL * A - sum lamU * B
    have hdiff : ∑ d ∈ S, lamL d * congSum a N d - ∑ d ∈ S, lamU d * congSum b N d =
        - (X * ∑ d ∈ S, (lamU d - lamL d) * g d) +
        ∑ d ∈ S, (lamL d * (congSum a N d - g d * X) - lamU d * (congSum b N d - g d * X)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    have hrem := hmain_bound lamL lamU a b (fun d _ => le_max_right _ _) (fun d _ => le_max_left _ _)
    have hrem_lo := (abs_le.mp hrem).1
    have hgap_lo : - (|X| * |∑ d ∈ S, (lamU d - lamL d) * g d|) ≤
        - (X * ∑ d ∈ S, (lamU d - lamL d) * g d) := by
      have hle : X * ∑ d ∈ S, (lamU d - lamL d) * g d ≤ |X * ∑ d ∈ S, (lamU d - lamL d) * g d| :=
        le_abs_self _
      rw [abs_mul] at hle
      linarith
    linarith
  · -- Upper bound: S(a) - S(b) <= sum lamU * A - sum lamL * B
    have hdiff : ∑ d ∈ S, lamU d * congSum a N d - ∑ d ∈ S, lamL d * congSum b N d =
        X * ∑ d ∈ S, (lamU d - lamL d) * g d +
        ∑ d ∈ S, (lamU d * (congSum a N d - g d * X) - lamL d * (congSum b N d - g d * X)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    have hrem := hmain_bound lamU lamL a b (fun d _ => le_max_left _ _) (fun d _ => le_max_right _ _)
    have hrem_hi := (abs_le.mp hrem).2
    have hgap_hi : X * ∑ d ∈ S, (lamU d - lamL d) * g d ≤
        |X| * |∑ d ∈ S, (lamU d - lamL d) * g d| := by
      have hle := le_abs_self (X * ∑ d ∈ S, (lamU d - lamL d) * g d)
      rwa [abs_mul] at hle
    linarith

/-! ### Section 3: Unconditional Type I Coupling of `fiOddRep` and `fiScaledModel` -/

/-- Scaling factor matching `fiModelWeight` to `fiOddRep`:
`fiModelScale x = pi * fiMainScale x / floor(x)`. -/
noncomputable def fiModelScale (x : ℝ) : ℝ :=
  Real.pi * fiMainScale x / (⌊x⌋₊ : ℝ)

/-- Scaled multiplicative model sequence on `1 <= n <= floor(x)`. -/
noncomputable def fiScaledModel (x : ℝ) (n : ℕ) : ℝ :=
  fiModelScale x * (fiModelWeight n : ℝ)

lemma fiMainScale_pos {x : ℝ} (hx : 1 ≤ x) : 0 < fiMainScale x := by
  unfold fiMainScale
  have hx_pos : 0 < x := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : 0 < fiIntegral := fiIntegral_pos
  positivity

lemma fiModelScale_pos {x : ℝ} (hx : 1 ≤ x) : 0 < fiModelScale x := by
  unfold fiModelScale
  have hpi : 0 < Real.pi := Real.pi_pos
  have hms : 0 < fiMainScale x := fiMainScale_pos hx
  have hfl : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.lt_floor_add_one x
      simp [h0] at this
      linarith)
    exact_mod_cast h1
  positivity

lemma fiModelScale_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ fiModelScale x :=
  le_of_lt (fiModelScale_pos hx)

lemma fiOddRep_one : fiOddRep 1 = 0 := by
  unfold fiOddRep fiOddRepSet fiRepSet
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ab hab
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
  rcases hab with ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, heq⟩, _⟩
  have ha2 : 1 ≤ ab.1 ^ 2 := by nlinarith
  have hb4 : 1 ≤ ab.2 ^ 4 := by
    have : 1 ≤ ab.2 ^ 2 := by nlinarith
    nlinarith
  omega

lemma fiOddRep_eq_zero_of_even {n : ℕ} (hev : Even n) : fiOddRep n = 0 := by
  unfold fiOddRep fiOddRepSet fiRepSet
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ab hab
  simp only [Finset.mem_filter] at hab
  rcases hab with ⟨⟨_, heq⟩, ⟨_, hodd⟩⟩
  rw [heq] at hodd
  exact (Nat.not_odd_iff_even.mpr hev) hodd

lemma fiScaledModel_nonneg {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 0 ≤ fiScaledModel x n :=
  mul_nonneg (fiModelScale_nonneg hx) (Nat.cast_nonneg _)

lemma fiScaledModel_eq_zero_of_even (x : ℝ) {n : ℕ} (hev : Even n) : fiScaledModel x n = 0 := by
  unfold fiScaledModel
  have h2 : 2 ∣ n := even_iff_two_dvd.mp hev
  rw [fiModelWeight_eq_zero_of_even h2, Nat.cast_zero, mul_zero]

lemma congSum_fiOddRep_eq_fiCongCount (x : ℝ) (d : ℕ) :
    congSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ d = fiCongCount x d := rfl

lemma congSum_fiScaledModel_eq {x : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    congSum (fiScaledModel x) ⌊x⌋₊ d =
      fiModelScale x * ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), (fiModelWeight (d * m) : ℝ) := by
  unfold congSum fiScaledModel
  rw [← Finset.mul_sum]
  congr 1
  refine (Finset.sum_nbij (fun m => d * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hle : d * m ≤ ⌊x⌋₊ := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hm.2
      rwa [mul_comm] at this
    exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right d m⟩
  · intro m1 _ m2 _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) heq
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hdn⟩
    refine ⟨n / d, ?_, Nat.mul_div_cancel' hdn⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega), Nat.div_le_div_right hnN⟩
  · intro _ _; rfl

/-- Unconditional Type I error bound for the scaled model sequence `fiScaledModel x` at every
odd squarefree divisor `d >= 1`, directly from `ComparisonSequence.abs_sum_fiModelWeight_dvd_sub_main_le`. -/
theorem abs_fiScaledModel_cong_sub_main_le {x : ℝ} (hx : 4 ≤ x) {d : ℕ}
    (hd : Squarefree d) (hodd : Odd d) :
    |congSum (fiScaledModel x) ⌊x⌋₊ d - fiLocalDensity d * fiMainScale x| ≤
      fiModelScale x *
        ((18 * (rho d : ℝ) * (d.divisors.card : ℝ)) * Real.sqrt ((⌊x⌋₊ : ℝ) / (d : ℝ)) *
          (Real.log (⌊x⌋₊ : ℝ) + 1) + 4 * (rho d : ℝ) * (d.divisors.card : ℝ)) := by
  have hx1 : 1 ≤ x := by linarith
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hY1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one x
    simp [h0] at this
    linarith)
  have hY_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hY1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmain_eq : fiModelScale x * (fiLocalDensity d * ((⌊x⌋₊ : ℝ) / Real.pi)) =
      fiLocalDensity d * fiMainScale x := by
    unfold fiModelScale
    field_simp [hY_pos.ne', hpi_pos.ne']
  rw [congSum_fiScaledModel_eq hd1, ← hmain_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (fiModelScale_nonneg hx1)]
  exact mul_le_mul_of_nonneg_left
    (abs_sum_fiModelWeight_dvd_sub_main_le hY1 hd1 hodd hd)
    (fiModelScale_nonneg hx1)

/-- Combined per-divisor Type I error envelope `E_I(x, d)` for `fiOddRep` plus `fiScaledModel`. -/
noncomputable def fiCombinedTypeIError (x : ℝ) (d : ℕ) : ℝ :=
  (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
    3 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * (Real.log x + 1) +
  fiModelScale x *
    ((18 * (rho d : ℝ) * (d.divisors.card : ℝ)) * Real.sqrt ((⌊x⌋₊ : ℝ) / (d : ℝ)) *
      (Real.log (⌊x⌋₊ : ℝ) + 1) + 4 * (rho d : ℝ) * (d.divisors.card : ℝ))

/-- Unconditional small-prime sieve comparison bound for `fiOddRep` vs `fiScaledModel` using
any upper/lower sieve weights `(lamU, lamL)` at `(z, D)`. -/
theorem fi_siftedSum_small_comparison_bound {x : ℝ} (hx : 4 ≤ x) {z D : ℕ}
    {lamU lamL : ℕ → ℝ}
    (hU : IsUpperSieveWeight z D lamU) (hL : IsLowerSieveWeight z D lamL) :
    letI := Classical.propDecidable
    let S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
    |siftedSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ z - siftedSum (fiScaledModel x) ⌊x⌋₊ z| ≤
      fiMainScale x * |∑ d ∈ S, (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ S, max |lamU d| |lamL d| * fiCombinedTypeIError x d := by
  classical
  have hx1 : 1 ≤ x := by linarith
  have hms_pos : 0 < fiMainScale x := fiMainScale_pos hx1
  set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
  have hcmp := siftedSum_comparison_bounds
    (a := fun n => (fiOddRep n : ℝ)) (b := fiScaledModel x)
    (g := fiLocalDensity) (lamU := lamU) (lamL := lamL) (N := ⌊x⌋₊) (z := z) (D := D)
    (X := fiMainScale x)
    (fun n => Nat.cast_nonneg _)
    (fun n hev => by rw [fiOddRep_eq_zero_of_even hev, Nat.cast_zero])
    (fiScaledModel_nonneg hx1)
    (fun n hev => fiScaledModel_eq_zero_of_even x hev)
    hU hL
  rw [abs_of_pos hms_pos] at hcmp
  refine hcmp.trans ?_
  gcongr with d hd
  simp only [Finset.mem_filter] at hd
  rcases hd.2 with ⟨hodd, hsqf, _⟩
  have h1 := abs_fiCongCount_sub_main_le hx hsqf hodd
  have h2 := abs_fiScaledModel_cong_sub_main_le hx hsqf hodd
  unfold fiCombinedTypeIError
  rw [congSum_fiOddRep_eq_fiCongCount]
  exact add_le_add h1 h2

/-! ### Section 4: Parity-Breaking Bilinear Assembly and Conditional Main Lower-Bound Theorems -/

/-- Exact 1-step asymptotic sieve discrepancy bound at `Z = Nat.sqrt ⌊x⌋₊ + 1`, combining
the unconditional Type I sieve comparison at `z0` with the parity-breaking Buchstab bilinear sum
`buchstabTerm (fiOddRep - fiScaledModel) ⌊x⌋₊ z0 (Nat.sqrt ⌊x⌋₊ + 1)`. -/
theorem fi_asymptotic_sieve_discrepancy {x : ℝ} (hx : 4 ≤ x) {z0 D : ℕ}
    (hz0 : 2 ≤ z0) (hz0_le : z0 ≤ Nat.sqrt ⌊x⌋₊ + 1)
    {lamU lamL : ℕ → ℝ}
    (hU : IsUpperSieveWeight z0 D lamU) (hL : IsLowerSieveWeight z0 D lamL) :
    letI := Classical.propDecidable
    let N := ⌊x⌋₊
    let S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d)
    |siftedSum (fun n => (fiOddRep n : ℝ)) N (Nat.sqrt N + 1) -
     siftedSum (fiScaledModel x) N (Nat.sqrt N + 1)| ≤
      fiMainScale x * |∑ d ∈ S, (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ S, max |lamU d| |lamL d| * fiCombinedTypeIError x d +
      |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiScaledModel x n) N z0 (Nat.sqrt N + 1)| := by
  classical
  set N := ⌊x⌋₊
  have hb := buchstab_identity (fun n => (fiOddRep n : ℝ) - fiScaledModel x n)
    N z0 (Nat.sqrt N + 1) hz0 hz0_le
  rw [siftedSum_sub, siftedSum_sub] at hb
  have hdiff : siftedSum (fun n => (fiOddRep n : ℝ)) N (Nat.sqrt N + 1) -
      siftedSum (fiScaledModel x) N (Nat.sqrt N + 1) =
      (siftedSum (fun n => (fiOddRep n : ℝ)) N z0 - siftedSum (fiScaledModel x) N z0) -
      buchstabTerm (fun n => (fiOddRep n : ℝ) - fiScaledModel x n) N z0 (Nat.sqrt N + 1) := by
    linarith
  dsimp only
  rw [hdiff]
  have htri := abs_sub
    (siftedSum (fun n => (fiOddRep n : ℝ)) N z0 - siftedSum (fiScaledModel x) N z0)
    (buchstabTerm (fun n => (fiOddRep n : ℝ) - fiScaledModel x n) N z0 (Nat.sqrt N + 1))
  have hsmall := fi_siftedSum_small_comparison_bound hx hU hL
  linarith

/-- Exact 2-step asymptotic sieve discrepancy bound splitting `[z0, Nat.sqrt N + 1)` at `u`,
separating the 1-prime Type I sum, 2-prime bilinear sum, and large-prime parity-breaking
bilinear sum. -/
theorem fi_asymptotic_sieve_two_step_discrepancy {x : ℝ} (hx : 4 ≤ x) {z0 u D : ℕ}
    (hz0 : 2 ≤ z0) (hz0u : z0 ≤ u) (hu_le : u ≤ Nat.sqrt ⌊x⌋₊ + 1)
    {lamU lamL : ℕ → ℝ}
    (hU : IsUpperSieveWeight z0 D lamU) (hL : IsLowerSieveWeight z0 D lamL) :
    letI := Classical.propDecidable
    let N := ⌊x⌋₊
    let w := fun n => (fiOddRep n : ℝ) - fiScaledModel x n
    let S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d)
    |siftedSum (fun n => (fiOddRep n : ℝ)) N (Nat.sqrt N + 1) -
     siftedSum (fiScaledModel x) N (Nat.sqrt N + 1)| ≤
      fiMainScale x * |∑ d ∈ S, (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ S, max |lamU d| |lamL d| * fiCombinedTypeIError x d +
      |∑ p ∈ (Finset.Icc z0 (u - 1)).filter Nat.Prime, siftedCongSum w N p z0| +
      |∑ p ∈ (Finset.Icc z0 (u - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc z0 (p - 1)).filter Nat.Prime, siftedCongSum w N (p * q) q| +
      |buchstabTerm w N u (Nat.sqrt N + 1)| := by
  classical
  set N := ⌊x⌋₊
  set w := fun n => (fiOddRep n : ℝ) - fiScaledModel x n
  have h2 := buchstab_two_step_identity w N z0 u (Nat.sqrt N + 1) hz0 hz0u hu_le
  rw [siftedSum_sub, siftedSum_sub] at h2
  dsimp only
  rw [h2]
  set A0 := siftedSum (fun n => (fiOddRep n : ℝ)) N z0 - siftedSum (fiScaledModel x) N z0
  set T1 := ∑ p ∈ (Finset.Icc z0 (u - 1)).filter Nat.Prime, siftedCongSum w N p z0
  set T2 := ∑ p ∈ (Finset.Icc z0 (u - 1)).filter Nat.Prime,
    ∑ q ∈ (Finset.Icc z0 (p - 1)).filter Nat.Prime, siftedCongSum w N (p * q) q
  set T3 := buchstabTerm w N u (Nat.sqrt N + 1)
  have htri1 := abs_sub (A0 - T1 + T2) T3
  have htri2 := abs_add_le (A0 - T1) T2
  have htri3 := abs_sub A0 T1
  have hsmall := fi_siftedSum_small_comparison_bound hx hU hL
  dsimp only at hsmall
  have hsmall' : |A0| ≤
      fiMainScale x * |∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d),
        (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d),
        max |lamU d| |lamL d| * fiCombinedTypeIError x d := by
    convert hsmall using 1
  have hgoal_tri : |A0 - T1 + T2 - T3| ≤ |A0| + |T1| + |T2| + |T3| := by
    linarith only [htri1, htri2, htri3]
  have hcomb : |A0 - T1 + T2 - T3| ≤
      fiMainScale x * |∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d),
        (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d),
        max |lamU d| |lamL d| * fiCombinedTypeIError x d +
      |T1| + |T2| + |T3| := by
    linarith only [hgoal_tri, hsmall']
  convert hcomb

/-- Conditional main prime-count lower-bound theorem for `fiOddRep` at cutoff `x >= 4`:
given explicit hypotheses on
1. the small-prime sieve comparison discrepancy (Type I + sieve gap <= `δ₁ * fiMainScale x / log x`),
2. the parity-breaking bilinear cancellation (`|buchstabTerm (fiOddRep - fiScaledModel)| <= δ₂ * fiMainScale x / log x`),
3. the model prime-count lower bound (`siftedSum fiModelWeight ⌊x⌋₊ (√⌊x⌋₊ + 1) >= c_M * (⌊x⌋₊ / log x)`),
we deduce the unconditional prime-count lower bound
`sum_{p <= x, p prime} fiOddRep p >= (c_M * pi - δ₁ - δ₂) * (fiMainScale x / log x)`. -/
theorem fi_conditional_prime_lower_bound {x : ℝ} (hx : 4 ≤ x) {z0 D : ℕ}
    (hz0 : 2 ≤ z0) (hz0_le : z0 ≤ Nat.sqrt ⌊x⌋₊ + 1)
    {lamU lamL : ℕ → ℝ}
    (hU : IsUpperSieveWeight z0 D lamU) (hL : IsLowerSieveWeight z0 D lamL)
    {δ₁ δ₂ c_M : ℝ}
    (h_small :
      letI := Classical.propDecidable
      let S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z0 d)
      fiMainScale x * |∑ d ∈ S, (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ S, max |lamU d| |lamL d| * fiCombinedTypeIError x d ≤
        δ₁ * (fiMainScale x / Real.log x))
    (h_typeII :
      |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiScaledModel x n) ⌊x⌋₊ z0 (Nat.sqrt ⌊x⌋₊ + 1)| ≤
        δ₂ * (fiMainScale x / Real.log x))
    (h_model :
      c_M * ((⌊x⌋₊ : ℝ) / Real.log x) ≤
        siftedSum (fun n => (fiModelWeight n : ℝ)) ⌊x⌋₊ (Nat.sqrt ⌊x⌋₊ + 1)) :
    (c_M * Real.pi - δ₁ - δ₂) * (fiMainScale x / Real.log x) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiOddRep p : ℝ) := by
  classical
  set N := ⌊x⌋₊
  have hx1 : 1 ≤ x := by linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one x
    simp [N, h0] at this
    linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdisc := fi_asymptotic_sieve_discrepancy hx hz0 hz0_le hU hL
  have hdisc_lo := (abs_le.mp hdisc).1
  -- Scale the model lower bound by fiModelScale x
  have hmodel_scaled :
      c_M * Real.pi * (fiMainScale x / Real.log x) ≤
        siftedSum (fiScaledModel x) N (Nat.sqrt N + 1) := by
    have hsmul : siftedSum (fiScaledModel x) N (Nat.sqrt N + 1) =
        fiModelScale x * siftedSum (fun n => (fiModelWeight n : ℝ)) N (Nat.sqrt N + 1) :=
      siftedSum_smul (fiModelScale x) (fun n => (fiModelWeight n : ℝ)) N (Nat.sqrt N + 1)
    rw [hsmul]
    have hmul := mul_le_mul_of_nonneg_left h_model (fiModelScale_nonneg hx1)
    have hid : fiModelScale x * (c_M * ((N : ℝ) / Real.log x)) =
        c_M * Real.pi * (fiMainScale x / Real.log x) := by
      unfold fiModelScale
      dsimp only [N] at hN_pos ⊢
      field_simp [hN_pos.ne', hlog_pos.ne']
    linarith
  -- Relate siftedSum fiOddRep N (sqrt N + 1) to full prime sum over [1, N]
  have hprime_ge : siftedSum (fun n => (fiOddRep n : ℝ)) N (Nat.sqrt N + 1) ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (fiOddRep p : ℝ) := by
    rw [siftedSum_sqrt_succ_eq_prime_sum (fun n => (fiOddRep n : ℝ)) N hN1,
      fiOddRep_one, Nat.cast_zero, zero_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2⟩
    · intro p _ _; exact Nat.cast_nonneg _
  have hstep : (c_M * Real.pi - δ₁ - δ₂) * (fiMainScale x / Real.log x) ≤
      siftedSum (fun n => (fiOddRep n : ℝ)) N (Nat.sqrt N + 1) := by
    nlinarith only [hdisc_lo, h_small, h_typeII, hmodel_scaled]
  exact le_trans hstep hprime_ge

/-- Conditional corollary: if the asymptotic sieve hypotheses yield a positive net constant
`c_net > 0` for all sufficiently large `x`, then `a^2 + b^4` takes infinitely many prime values
with `a, b >= 1`. -/
theorem fi_conditional_infinitely_many_primes
    (h_lb : ∃ c_net X₀ : ℝ, 0 < c_net ∧ 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        c_net * (fiMainScale x / Real.log x) ≤
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiOddRep p : ℝ)) :
    ∀ M : ℕ, ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ M ≤ a ^ 2 + b ^ 4 ∧ (a ^ 2 + b ^ 4).Prime := by
  rcases h_lb with ⟨c_net, X₀, hc_pos, hX₀, hbound⟩
  intro M
  -- Choose x large enough that the lower bound exceeds the finite contribution of p < M
  set S_small : ℝ := ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (fiOddRep p : ℝ)
  have hS_nn : 0 ≤ S_small := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  -- Since fiMainScale x / log x = ((4/pi^2)*fiIntegral) * x^(3/4) / log x -> infinity,
  -- use log x <= 4 * x^(1/4) so x^(3/4) / log x >= x^(1/2) / 4.
  set K : ℝ := (4 / Real.pi ^ 2) * fiIntegral
  have hK_pos : 0 < K := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hint : 0 < fiIntegral := fiIntegral_pos
    positivity
  set R : ℝ := max (max X₀ ((M : ℝ) + 1)) ((4 * (S_small + 1) / (c_net * K)) ^ 2 + 1)
  have hR4 : 4 ≤ R := le_trans hX₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hRX : X₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRM : (M : ℝ) + 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hlog_pos : 0 < Real.log R := Real.log_pos (by linarith)
  -- Elementary bound: log R <= 4 * R^(1/4)
  have hlog_le : Real.log R ≤ 4 * R ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (R ^ ((1 : ℝ) / 4)) ≤ R ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR_pos ((1 : ℝ) / 4))
      linarith
    rw [Real.log_rpow hR_pos] at h1
    linarith
  have hscale_gt : S_small < c_net * (fiMainScale R / Real.log R) := by
    have hms : fiMainScale R = K * R ^ ((3 : ℝ) / 4) := rfl
    have hdiv : R ^ ((1 : ℝ) / 2) / 4 ≤ R ^ ((3 : ℝ) / 4) / Real.log R := by
      rw [div_le_div_iff₀ (by norm_num) hlog_pos]
      have hpow : R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 4) = R ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hR_pos]; norm_num
      calc R ^ ((1 : ℝ) / 2) * Real.log R
          ≤ R ^ ((1 : ℝ) / 2) * (4 * R ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (le_of_lt hR_pos) _)
        _ = R ^ ((3 : ℝ) / 4) * 4 := by linarith
    have hsq : 4 * (S_small + 1) / (c_net * K) < R ^ ((1 : ℝ) / 2) := by
      have hbase_nn : 0 ≤ 4 * (S_small + 1) / (c_net * K) := by positivity
      have hR_gt : (4 * (S_small + 1) / (c_net * K)) ^ 2 < R := by
        have := le_max_right (max X₀ ((M : ℝ) + 1)) ((4 * (S_small + 1) / (c_net * K)) ^ 2 + 1)
        linarith
      rw [← Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt hbase_nn).mpr hR_gt
    have hck_pos : 0 < c_net * K := mul_pos hc_pos hK_pos
    have h1 : S_small + 1 < c_net * K * (R ^ ((1 : ℝ) / 2) / 4) := by
      have := mul_lt_mul_of_pos_left hsq hck_pos
      have hcancel : c_net * K * (4 * (S_small + 1) / (c_net * K)) = 4 * (S_small + 1) := by
        field_simp [hck_pos.ne']
      linarith
    have h2 : c_net * K * (R ^ ((1 : ℝ) / 2) / 4) ≤ c_net * (fiMainScale R / Real.log R) := by
      rw [hms]
      have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hck_pos)
      have heq : c_net * K * (R ^ ((3 : ℝ) / 4) / Real.log R) =
          c_net * (K * R ^ ((3 : ℝ) / 4) / Real.log R) := by ring
      linarith
    linarith
  have hsum_gt : S_small < ∑ p ∈ (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime, (fiOddRep p : ℝ) :=
    lt_of_lt_of_le hscale_gt (hbound R hRX)
  have hM_le_fl : M ≤ ⌊R⌋₊ := Nat.le_floor (by linarith)
  have hsub : (Finset.Icc 1 M).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hM_le_fl⟩, hp.2⟩
  have hdiff_pos : 0 < ∑ p ∈ ((Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime) \
      ((Finset.Icc 1 M).filter Nat.Prime), (fiOddRep p : ℝ) := by
    have hadd := Finset.sum_sdiff hsub (f := fun p => (fiOddRep p : ℝ))
    linarith
  have hex : ∃ p ∈ ((Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime) \
      ((Finset.Icc 1 M).filter Nat.Prime), (0 : ℝ) < (fiOddRep p : ℝ) := by
    by_contra hall
    push Not at hall
    have hle : ∑ p ∈ ((Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime) \
        ((Finset.Icc 1 M).filter Nat.Prime), (fiOddRep p : ℝ) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  rcases hex with ⟨p, hp_mem, hp_pos⟩
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp_mem
  have hp_prime : p.Prime := hp_mem.1.2
  have hp_ge_M : M ≤ p := by
    by_contra hlt
    push Not at hlt
    exact hp_mem.2 ⟨⟨hp_mem.1.1.1, le_of_lt hlt⟩, hp_prime⟩
  have hcard_pos : 0 < (fiOddRepSet p).card := by
    have : 0 < fiOddRep p := by exact_mod_cast hp_pos
    exact this
  rcases Finset.card_pos.mp hcard_pos with ⟨⟨a, b⟩, hab⟩
  unfold fiOddRepSet fiRepSet at hab
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
  rcases hab with ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, heq⟩, _⟩
  exact ⟨a, b, ha1, hb1, heq.symm ▸ hp_ge_M, heq.symm ▸ hp_prime⟩

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
