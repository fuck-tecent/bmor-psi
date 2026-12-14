import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EulerProductLchi3
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIOffDiagonal

/-!
# Module 7D: Smooth Comparison Type I Difference Cancellation, Abel Summation & Type II Bridge

Assembles the exact Type I main-term cancellation between the cubic sequence A(N) and the
smooth comparison sequence B^{sm}(X, Q), establishes the sharp smooth von Mangoldt bridge
to chebyshevPsi(X), proves discrete Abel summation by parts for log-weighted Type I sums,
and packages the master Type II bilinear dispersion bound in absolute-value form.

Sections:
1. Smooth comparison weight smoothCompWeight(Q, n), bound sum_{r | Q} |compPhi r| <= 5^omega(Q),
   and exact Type I main-term factorization matching typeIDensity(d) for all d | Q.
2. Normalization compScale(N, X, Q) and exact Type I difference cancellation (per-modulus and
   summed over d <= D with d | Q).
3. Sharp prime-power bridge for smoothCompVonMangoldtSum(X, Q):
     |smoothCompVonMangoldtSum(X, Q) - chebyshevPsi(X)| <= 4 * omega(Q) * log X.
4. Discrete Abel summation by parts and monotone-log Type I error bound (<= 2 * E * log X).
5. Square-root absolute-value wrapper for Module 5C's typeIISum_sq_le_master.
-/

namespace HeathBrown2001

open Finset ArithmeticFunction

/-! ## Section 1: Smooth Comparison Weight & Exact Type I Equidistribution -/

/-- Smooth comparison weight W^{sm}_Q(n) = sum_{r | Q, r | n} compPhi(r). -/
noncomputable def smoothCompWeight (Q n : ℕ) : ℝ :=
  ∑ r ∈ Q.divisors.filter (fun r => r ∣ n), compPhi r

/-- Type I sum of the smooth comparison sequence on [1, X] for modulus d. -/
noncomputable def smoothCompTypeISum (X Q d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), smoothCompWeight Q n

/-- Bound on the L^1 norm of compPhi over divisors of any squarefree Q:
      sum_{r | Q} |compPhi r| <= 5 ^ (#Q.primeFactors). -/
lemma sum_divisors_abs_compPhi_le {Q : ℕ} (hQ : Squarefree Q) :
    (∑ r ∈ Q.divisors, |compPhi r|) ≤ (5 : ℝ) ^ Q.primeFactors.card := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  induction Q using Nat.strongRecOn with
  | ind Q ih =>
    by_cases hQ1 : Q = 1
    · subst hQ1; simp [compPhi_one]
    · obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQ1
      obtain ⟨M, rfl⟩ := hpQ
      have hM0 : M ≠ 0 := fun h => hQ0 (by simp [h])
      have hM_sqf : Squarefree M := hQ.of_mul_right
      have hpndvdM : ¬ p ∣ M := by
        intro hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hQ p (mul_dvd_mul_left p hpm)))
      have hM_lt : M < p * M := by
        have hp2 := hp.two_le
        have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
        nlinarith
      have hdiv_split : (p * M).divisors = M.divisors ∪ M.divisors.image (fun t => p * t) := by
        ext r
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hr, _⟩
          by_cases hpr : p ∣ r
          · rcases hpr with ⟨t, rfl⟩
            right; exact ⟨t, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hr, hM0⟩, rfl⟩
          · left; exact ⟨(hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left hr, hM0⟩
        · rintro (⟨hr, _⟩ | ⟨t, ⟨ht, _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hr p, hQ0⟩
          · exact ⟨mul_dvd_mul_left p ht, hQ0⟩
      have hdiv_disj : Disjoint M.divisors (M.divisors.image (fun t => p * t)) := by
        rw [Finset.disjoint_left]
        intro r hrM hrImg
        rcases Finset.mem_image.mp hrImg with ⟨t, _, rfl⟩
        exact hpndvdM (dvd_trans (dvd_mul_right p t) (Nat.mem_divisors.mp hrM).1)
      have hpf : (p * M).primeFactors = insert p M.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hM0, hp.primeFactors]
        ext q; simp
      have hp_not_pf : p ∉ M.primeFactors := by
        simp [Nat.mem_primeFactors, hpndvdM]
      rw [hdiv_split, Finset.sum_union hdiv_disj,
        Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h),
        hpf, Finset.card_insert_of_notMem hp_not_pf, pow_succ']
      have hsum2 : ∑ t ∈ M.divisors, |compPhi (p * t)| =
          |compPhiPrime p| * ∑ t ∈ M.divisors, |compPhi t| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hcop_pt : Nat.Coprime p t :=
          hp.coprime_iff_not_dvd.mpr (fun h => hpndvdM (dvd_trans h (Nat.mem_divisors.mp ht).1))
        rw [compPhi_mul_of_coprime hcop_pt, compPhi_prime hp, abs_mul]
      rw [hsum2]
      have h1 : (∑ t ∈ M.divisors, |compPhi t|) + |compPhiPrime p| * ∑ t ∈ M.divisors, |compPhi t| =
          (1 + |compPhiPrime p|) * ∑ t ∈ M.divisors, |compPhi t| := by ring
      rw [h1]
      have h4 : 1 + |compPhiPrime p| ≤ 5 := by linarith [abs_compPhiPrime_le_four hp]
      exact mul_le_mul h4 (ih M hM_lt hM_sqf hM0)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

/-- Exact Type I swap identity for the smooth comparison sequence. -/
theorem smoothCompTypeISum_eq_sum_div (X Q d : ℕ) (hQ : 1 ≤ Q) (hd : 1 ≤ d) :
    smoothCompTypeISum X Q d =
      ∑ r ∈ Q.divisors, compPhi r * ((X / Nat.lcm d r : ℕ) : ℝ) := by
  unfold smoothCompTypeISum smoothCompWeight
  trans ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
      ∑ r ∈ Q.divisors, if r ∣ n then compPhi r else 0
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr).1 (by omega)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).filter (fun n => r ∣ n) =
      (Finset.Icc 1 X).filter (fun n => Nat.lcm d r ∣ n) := by
    ext n; simp only [Finset.mem_filter, Nat.lcm_dvd_iff]; tauto
  rw [hfilt, card_Icc_dvd X (Nat.lcm d r) (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)))]
  ring

/-- Explicit Type I equidistribution of the smooth comparison sequence for squarefree d | Q:
    its main term equals X * (prod_{p | Q} compEulerFactor p) * typeIDensity d identically! -/
theorem abs_smoothCompTypeISum_sub_main_le {X Q d : ℕ} (hQ : Squarefree Q) (hdQ : d ∣ Q) :
    |smoothCompTypeISum X Q d -
        (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d| ≤
      (5 : ℝ) ^ Q.primeFactors.card := by
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero hQ.ne_zero
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdQ hQ_pos
  have hmain : (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d =
      ((X : ℝ) / (d : ℝ)) *
        ∑ r ∈ Q.divisors, compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ)) := by
    have hfac := sum_divisors_compPhi_gcd_div_eq hQ hdQ
    calc (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d
        = (X : ℝ) * ((∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d) := by ring
      _ = (X : ℝ) * ((1 / (d : ℝ)) * ∑ r ∈ Q.divisors, compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ))) := by
          rw [← hfac]
      _ = ((X : ℝ) / (d : ℝ)) * ∑ r ∈ Q.divisors, compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ)) := by ring
  rw [hmain, smoothCompTypeISum_eq_sum_div X Q d hQ_pos hd_pos, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : |∑ r ∈ Q.divisors,
        (compPhi r * ((X / Nat.lcm d r : ℕ) : ℝ) -
         (X : ℝ) / (d : ℝ) * (compPhi r * ((Nat.gcd d r : ℝ) / (r : ℝ))))| ≤
      ∑ r ∈ Q.divisors, |compPhi r| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r hr => ?_))
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr).1 hQ_pos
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
      rw [abs_le]; constructor <;> linarith
    calc |compPhi r| * |((X / Nat.lcm d r : ℕ) : ℝ) - (X : ℝ) / ((Nat.lcm d r : ℕ) : ℝ)|
        ≤ |compPhi r| * 1 := mul_le_mul_of_nonneg_left hdiv_err (abs_nonneg _)
      _ = |compPhi r| := mul_one _
  exact le_trans h1 (sum_divisors_abs_compPhi_le hQ)

/-! ## Section 2: Normalization compScale & Exact Type I Difference Cancellation -/

/-- Exact comparison scale factor matching the Type I main terms of A(N) and B^{sm}(X, Q):
      compScale N X Q = coprimeLatticeDensity 1 * N^2 / (X * prod_{p | Q} compEulerFactor p). -/
noncomputable def compScale (N X Q : ℕ) : ℝ :=
  coprimeLatticeDensity 1 * (N : ℝ) ^ 2 /
    ((X : ℝ) * ∏ p ∈ Q.primeFactors, compEulerFactor p)

lemma compScale_nonneg (N X Q : ℕ) : 0 ≤ compScale N X Q := by
  unfold compScale
  have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
  have h2 : 0 ≤ ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_nonneg (fun p _ => (compEulerFactor_pos p).le)
  positivity

/-- Per-modulus Type I difference cancellation: for any N >= 1, X >= 1, squarefree Q, and d | Q,
    the main terms coprimeLatticeDensity 1 * typeIDensity d * N^2 cancel identically! -/
theorem abs_typeI_diff_le {N X Q d : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X)
    (hQ : Squarefree Q) (hdQ : d ∣ Q) :
    |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d| ≤
      3 * (rhoCubic d : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 2) +
        compScale N X Q * (5 : ℝ) ^ Q.primeFactors.card := by
  have hd : Squarefree d := hQ.squarefree_of_dvd hdQ
  have hA := abs_coprimeCubicDivSet_card_sub_le hN hd
  have hB := abs_smoothCompTypeISum_sub_main_le (X := X) hQ hdQ
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  have hmain_eq : compScale N X Q *
      ((X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d) =
      coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 := by
    unfold compScale
    have hden : (X : ℝ) * ∏ p ∈ Q.primeFactors, compEulerFactor p ≠ 0 := by positivity
    field_simp [hden]
  have hsplit : ((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d =
      (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2) -
      compScale N X Q * (smoothCompTypeISum X Q d -
        (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d) := by
    rw [mul_sub, hmain_eq]; ring
  rw [hsplit]
  have htri := abs_sub
    (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2)
    (compScale N X Q * (smoothCompTypeISum X Q d -
      (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d))
  rw [abs_mul, abs_of_nonneg (compScale_nonneg N X Q)] at htri
  have hB' := mul_le_mul_of_nonneg_left hB (compScale_nonneg N X Q)
  linarith

/-- Summed Type I difference cancellation over all moduli d in [1, D] dividing squarefree Q. -/
theorem sum_abs_typeI_diff_le {N X Q D : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (hD : 1 ≤ D)
    (hQ : Squarefree Q) :
    (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ Q),
        |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d|) ≤
      3 * (N : ℝ) * (D : ℝ) * (Real.log (N : ℝ) + 2) * (Real.log (D : ℝ) + 1) ^ 2 +
        (D : ℝ) * (compScale N X Q * (5 : ℝ) ^ Q.primeFactors.card) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  have hper : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ Q),
      |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d| ≤
        |((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| +
        compScale N X Q * (5 : ℝ) ^ Q.primeFactors.card := by
    intro d hd_mem
    have hdQ : d ∣ Q := (Finset.mem_filter.mp hd_mem).2
    have hB := abs_smoothCompTypeISum_sub_main_le (X := X) hQ hdQ
    have hmain_eq : compScale N X Q *
        ((X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d) =
        coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 := by
      unfold compScale
      have hden : (X : ℝ) * ∏ p ∈ Q.primeFactors, compEulerFactor p ≠ 0 := by positivity
      field_simp [hden]
    have hsplit : ((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d =
        (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2) -
        compScale N X Q * (smoothCompTypeISum X Q d -
          (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d) := by
      rw [mul_sub, hmain_eq]; ring
    rw [hsplit]
    have htri := abs_sub
      (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2)
      (compScale N X Q * (smoothCompTypeISum X Q d -
        (X : ℝ) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d))
    rw [abs_mul, abs_of_nonneg (compScale_nonneg N X Q)] at htri
    have hB' := mul_le_mul_of_nonneg_left hB (compScale_nonneg N X Q)
    linarith
  have h1 := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib] at h1
  have hsub : (Finset.Icc 1 D).filter (fun d => d ∣ Q) ⊆ (Finset.Icc 1 D).filter Squarefree := by
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hmem.1, hQ.squarefree_of_dvd hmem.2⟩
  have hA_sum : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ Q),
        |((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| ≤
      3 * (N : ℝ) * (D : ℝ) * (Real.log (N : ℝ) + 2) * (Real.log (D : ℝ) + 1) ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
      (sum_abs_typeI_error_le N D hN hD)
  have hB_sum : ∑ _d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ Q),
        (compScale N X Q * (5 : ℝ) ^ Q.primeFactors.card) ≤
      (D : ℝ) * (compScale N X Q * (5 : ℝ) ^ Q.primeFactors.card) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Icc 1 D).filter (fun d => d ∣ Q)).card : ℝ) ≤ (D : ℝ) := by
      have hle : ((Finset.Icc 1 D).filter (fun d => d ∣ Q)).card ≤ (Finset.Icc 1 D).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
      exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (compScale_nonneg N X Q) (by positivity))
  linarith

/-! ## Section 3: Sharp Prime-Power Bridge for smoothCompVonMangoldtSum -/

/-- Weighted von Mangoldt sum of the smooth comparison sequence. -/
noncomputable def smoothCompVonMangoldtSum (X Q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * smoothCompWeight Q n

/-- On any prime power p^k (k >= 1), smoothCompWeight Q (p^k) equals 1 + compPhiPrime p if p | Q,
    and 1 otherwise (for squarefree Q). -/
lemma smoothCompWeight_prime_pow {Q p k : ℕ} (hQ : Squarefree Q) (hp : p.Prime) (hk : 1 ≤ k) :
    smoothCompWeight Q (p ^ k) = if p ∣ Q then 1 + compPhiPrime p else 1 := by
  unfold smoothCompWeight
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have h1mem : 1 ∈ Q.divisors.filter (fun r => r ∣ p ^ k) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd Q, hQ0⟩, one_dvd _⟩
  by_cases hpQ : p ∣ Q
  · simp only [hpQ, ↓reduceIte]
    have hpmem : p ∈ Q.divisors.filter (fun r => r ∣ p ^ k) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpQ, hQ0⟩, dvd_pow_self p (by omega)⟩
    have hsub : ({1, p} : Finset ℕ) ⊆ Q.divisors.filter (fun r => r ∣ p ^ k) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact h1mem
      · exact hpmem
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hp.ne_one.symm, compPhi_one, compPhi_prime hp]
    · intro r hr hnot
      have hrmem := Finset.mem_filter.mp hr
      rcases (Nat.dvd_prime_pow hp).mp hrmem.2 with ⟨j, _, rfl⟩
      have hj0 : j ≠ 0 := fun h => hnot (by simp [h])
      have hj1 : j ≠ 1 := fun h => hnot (by simp [h])
      have hj2 : 2 ≤ j := by omega
      have hnsqf : ¬ Squarefree (p ^ j) := by
        intro hsq
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (by rw [← sq]; exact pow_dvd_pow p hj2)))
      exact compPhi_eq_zero_of_not_squarefree hnsqf
  · simp only [hpQ, ↓reduceIte]
    have hsub : ({1} : Finset ℕ) ⊆ Q.divisors.filter (fun r => r ∣ p ^ k) := by
      intro r hr; rw [Finset.mem_singleton.mp hr]; exact h1mem
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_singleton, compPhi_one]
    · intro r hr hnot
      have hrmem := Finset.mem_filter.mp hr
      rcases (Nat.dvd_prime_pow hp).mp hrmem.2 with ⟨j, _, rfl⟩
      have hj0 : j ≠ 0 := fun h => hnot (by simp [h])
      have hpr : p ∣ p ^ j := dvd_pow_self p hj0
      exact absurd (dvd_trans hpr (Nat.mem_divisors.mp hrmem.1).1) hpQ

/-- Sharp prime-power bridge for the smooth comparison sequence:
      |smoothCompVonMangoldtSum X Q - chebyshevPsi X| <= 4 * (#Q.primeFactors) * log X. -/
theorem abs_smoothCompVonMangoldtSum_sub_chebyshevPsi_le {X Q : ℕ} (hX : 1 ≤ X) (hQ : Squarefree Q) :
    |smoothCompVonMangoldtSum X Q - chebyshevPsi X| ≤
      4 * (Q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
  classical
  unfold smoothCompVonMangoldtSum chebyshevPsi
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 X,
      ArithmeticFunction.vonMangoldt n * smoothCompWeight Q n - ArithmeticFunction.vonMangoldt n =
        ArithmeticFunction.vonMangoldt n * (smoothCompWeight Q n - 1) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hterm]
  let S := (Finset.Icc 1 X).filter (fun n => ∃ p k, p.Prime ∧ p ∣ Q ∧ 1 ≤ k ∧ n = p ^ k)
  have hsum_S : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * (smoothCompWeight Q n - 1) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (smoothCompWeight Q n - 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
    by_cases hpp : IsPrimePow n
    · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
      have hpQ : ¬ p ∣ Q := fun hd => hnot (Finset.mem_filter.mpr ⟨hn, ⟨p, k, hp, hd, hk, rfl⟩⟩)
      rw [smoothCompWeight_prime_pow hQ hp hk]
      simp [hpQ]
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
  rw [hsum_S]
  have h1 : |∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (smoothCompWeight Q n - 1)| ≤
      ∑ n ∈ S, 4 * ArithmeticFunction.vonMangoldt n := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n hn => ?_))
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, k, hp, hpQ, hk, rfl⟩
    rw [smoothCompWeight_prime_pow hQ hp hk]
    simp only [hpQ, ↓reduceIte, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h4 := abs_compPhiPrime_le_four hp
    have := mul_le_mul_of_nonneg_left h4 (ArithmeticFunction.vonMangoldt_nonneg (n := p ^ k))
    linarith
  have hS_sub : S ⊆ Q.primeFactors.biUnion
      (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k)) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp hmem.1).2
    rcases hmem.2 with ⟨p, k, hp, hpQ, hk, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQ.ne_zero⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnX⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Q.primeFactors : Set ℕ)
      (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨k₂, hk₂, heq⟩
    have hp₁' : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hp₂' : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
    have hk₁_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
    have hdvd : p₁ ∣ p₂ ^ k₂ := by rw [heq]; exact dvd_pow_self p₁ (by omega)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp₁' hp₂').mp (hp₁'.dvd_of_dvd_pow hdvd))
  have h2 : ∑ n ∈ S, 4 * ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ Q.primeFactors,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k),
          4 * ArithmeticFunction.vonMangoldt n := by
    calc ∑ n ∈ S, 4 * ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ Q.primeFactors.biUnion
            (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k)),
            4 * ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            (fun _ _ _ => mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := Finset.sum_biUnion hdisj
  have hper_p : ∀ p ∈ Q.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k),
        4 * ArithmeticFunction.vonMangoldt n ≤ 4 * Real.log (X : ℝ) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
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
  have h3 : ∑ p ∈ Q.primeFactors,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun k => p ^ k),
          4 * ArithmeticFunction.vonMangoldt n ≤
      4 * (Q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
    calc _ ≤ ∑ _p ∈ Q.primeFactors, (4 * Real.log (X : ℝ)) := Finset.sum_le_sum hper_p
      _ = (Q.primeFactors.card : ℝ) * (4 * Real.log (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (Q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by ring
  exact le_trans h1 (le_trans h2 h3)

/-! ## Section 4: Discrete Abel Partial Summation & Monotone-Log Error Bound -/

/-- Discrete Abel summation by parts on [1, X]:
      sum_{n=1}^X a(n) * f(n) = A(X) * f(X) - sum_{m=1}^{X-1} A(m) * (f(m+1) - f(m)),
    where A(m) = sum_{n=1}^m a(n). -/
theorem abel_sum_Icc (X : ℕ) (hX : 1 ≤ X) (a f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 X, a n * f n) =
      (∑ n ∈ Finset.Icc 1 X, a n) * f X -
        ∑ m ∈ Finset.Icc 1 (X - 1), (∑ n ∈ Finset.Icc 1 m, a n) * (f (m + 1) - f m) := by
  induction X with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_k1 : k + 1 ∉ Finset.Icc 1 k := by simp
      have hIcc_sub : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_k : k ∉ Finset.Icc 1 (k - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc_succ, Finset.sum_insert hnot_k1, Finset.sum_insert hnot_k1,
        hIcc_sub, Finset.sum_insert hnot_k, ih hk1]
      ring

/-- Monotone-weight Abel bound: if f is nonneg and nondecreasing on [1, X], and
    |sum_{n=1}^m a(n)| <= E for all m in [1, X], then |sum_{n=1}^X a(n) * f(n)| <= 2 * E * f(X). -/
theorem abs_sum_mul_monotone_le {X : ℕ} (hX : 1 ≤ X) {a f : ℕ → ℝ} {E : ℝ}
    (hE : 0 ≤ E)
    (hA : ∀ m ∈ Finset.Icc 1 X, |∑ n ∈ Finset.Icc 1 m, a n| ≤ E)
    (hf_nn : 0 ≤ f 1)
    (hf_mono : ∀ m ∈ Finset.Icc 1 (X - 1), f m ≤ f (m + 1)) :
    |∑ n ∈ Finset.Icc 1 X, a n * f n| ≤ 2 * E * f X := by
  rw [abel_sum_Icc X hX a f]
  have hf_tele : ∑ m ∈ Finset.Icc 1 (X - 1), (f (m + 1) - f m) = f X - f 1 := by
    have haux : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 (k - 1), (f (m + 1) - f m) = f k - f 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ihj =>
        by_cases hj : j = 0
        · subst hj; simp
        · have hj1 : 1 ≤ j := by omega
          have hIcc : Finset.Icc 1 (j + 1 - 1) = insert j (Finset.Icc 1 (j - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : j ∉ Finset.Icc 1 (j - 1) := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ihj hj1]
          ring
    exact haux X hX
  have hfX_nn : 0 ≤ f X := by
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (X - 1), (f (m + 1) - f m) :=
      Finset.sum_nonneg (fun m hm => sub_nonneg.mpr (hf_mono m hm))
    linarith
  have hterm1 : |(∑ n ∈ Finset.Icc 1 X, a n) * f X| ≤ E * f X := by
    rw [abs_mul, abs_of_nonneg hfX_nn]
    exact mul_le_mul_of_nonneg_right (hA X (Finset.mem_Icc.mpr ⟨hX, le_rfl⟩)) hfX_nn
  have hterm2 : |∑ m ∈ Finset.Icc 1 (X - 1), (∑ n ∈ Finset.Icc 1 m, a n) * (f (m + 1) - f m)| ≤
      E * f X := by
    calc |∑ m ∈ Finset.Icc 1 (X - 1), (∑ n ∈ Finset.Icc 1 m, a n) * (f (m + 1) - f m)|
        ≤ ∑ m ∈ Finset.Icc 1 (X - 1), |(∑ n ∈ Finset.Icc 1 m, a n) * (f (m + 1) - f m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 (X - 1), E * (f (m + 1) - f m) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hdiff_nn : 0 ≤ f (m + 1) - f m := sub_nonneg.mpr (hf_mono m hm)
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          have hmX : m ∈ Finset.Icc 1 X := by
            have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
          exact mul_le_mul_of_nonneg_right (hA m hmX) hdiff_nn
      _ = E * ∑ m ∈ Finset.Icc 1 (X - 1), (f (m + 1) - f m) := (Finset.mul_sum _ _ _).symm
      _ = E * (f X - f 1) := by rw [hf_tele]
      _ ≤ E * f X := mul_le_mul_of_nonneg_left (by linarith) hE
  have htri := abs_sub ((∑ n ∈ Finset.Icc 1 X, a n) * f X)
    (∑ m ∈ Finset.Icc 1 (X - 1), (∑ n ∈ Finset.Icc 1 m, a n) * (f (m + 1) - f m))
  linarith

/-- Log-weighted Type I error bound for any arithmetic difference Delta on [1, X]:
    if |sum_{n <= m, d | n} Delta(n)| <= E for all m in [1, X], then
      |sum_{n <= X, d | n} Delta(n) * log(n / d)| <= 2 * E * log X. -/
theorem abs_sum_dvd_mul_log_div_le {X d : ℕ} (hX : 1 ≤ X) (hd : 1 ≤ d) {Δ : ℕ → ℝ} {E : ℝ}
    (hE : 0 ≤ E)
    (hA : ∀ m ∈ Finset.Icc 1 X,
      |∑ n ∈ (Finset.Icc 1 m).filter (fun n => d ∣ n), Δ n| ≤ E) :
    |∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), Δ n * Real.log ((n / d : ℕ) : ℝ)| ≤
      2 * E * Real.log (X : ℝ) := by
  let a : ℕ → ℝ := fun n => if d ∣ n then Δ n else 0
  let f : ℕ → ℝ := fun n => Real.log ((max 1 (n / d) : ℕ) : ℝ)
  have hsum_eq : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), Δ n * Real.log ((n / d : ℕ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, a n * f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    by_cases hdn : d ∣ n
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
      simp only [a, f, hdn, ↓reduceIte, max_eq_right hnd1]
    · simp [a, hdn]
  rw [hsum_eq]
  have hA' : ∀ m ∈ Finset.Icc 1 X, |∑ n ∈ Finset.Icc 1 m, a n| ≤ E := by
    intro m hm
    have heq : ∑ n ∈ Finset.Icc 1 m, a n = ∑ n ∈ (Finset.Icc 1 m).filter (fun n => d ∣ n), Δ n := by
      rw [Finset.sum_filter]
    rw [heq]
    exact hA m hm
  have hf_nn : 0 ≤ f 1 := by
    dsimp [f]
    exact Real.log_nonneg (by exact_mod_cast le_max_left 1 (1 / d))
  have hf_mono : ∀ m ∈ Finset.Icc 1 (X - 1), f m ≤ f (m + 1) := by
    intro m _
    dsimp [f]
    refine Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))) ?_
    exact_mod_cast max_le_max_left 1 (Nat.div_le_div_right (Nat.le_succ m))
  have hbound := abs_sum_mul_monotone_le hX hE hA' hf_nn hf_mono
  have hfX_le : f X ≤ Real.log (X : ℝ) := by
    dsimp [f]
    refine Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))) ?_
    exact_mod_cast max_le hX (Nat.div_le_self X d)
  have hmul := mul_le_mul_of_nonneg_left hfX_le (by positivity : 0 ≤ 2 * E)
  linarith

/-! ## Section 5: Square-Root Type II Bilinear Wrapper (Module 5C Bridge) -/

/-- Square-root absolute-value form of Module 5C's master Type II bilinear dispersion bound. -/
theorem abs_typeIISum_le_sqrt_master {B G : ℕ} (hB : 1 ≤ B) (hG : 1 ≤ G)
    {Bset Gset : Finset CubicInt}
    (hBset : ∀ β ∈ Bset, toVec3 β ∈ box3 B)
    (hGset : ∀ γ ∈ Gset, toVec3 γ ∈ box3 G)
    (hprim : ∀ γ ∈ Gset, t2Gcd3 (revVec γ) = 1)
    {Mb : ℝ} (hMb : 0 ≤ Mb) (a b : CubicInt → ℝ) (hb : ∀ γ ∈ Gset, |b γ| ≤ Mb) :
    |typeIISum Bset Gset a b| ≤
      Real.sqrt ((∑ β ∈ Bset, (a β) ^ 2) * Mb ^ 2 *
        (2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
         (Gset.card : ℝ) ^ 2 +
         3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
         5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2)) := by
  have hsq := typeIISum_sq_le_master hB hG hBset hGset hprim hMb a b hb
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

end HeathBrown2001
