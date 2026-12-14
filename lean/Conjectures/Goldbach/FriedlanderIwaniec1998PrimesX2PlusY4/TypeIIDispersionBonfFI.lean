import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicSplitFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionDiagFI

/-!
# Type II Dispersion: Pre-Cauchy-Schwarz Clean Reduction & Bonferroni Sieve (FI 1998)

Performs the clean `L¹` pre-Cauchy-Schwarz reductions before applying the radial and Bonferroni
positivity majorants to the layer-`k` Type II dispersion sum:

1. **`αClean r α`**: truncates `α` to `ω(d) ≤ r = 2 * ⌈100 * log (log x)⌉₊` while preserving
   `PrimeFactoredCoeff Y D₀ D₁ (αClean r α)` verbatim.
2. **Bonferroni upper-bound sieve `bonfWeight P₀ r w`**:
   - Nonnegative for EVERY `w : GaussianInt` when `Even r` (`bonfWeight_nonneg`),
   - Equals `1` for every primitive `w` (`bonfWeight_eq_one_of_prim`),
   - Bounded pointwise by `(Int.gcd w.re w.im).divisors.card` (`bonfWeight_le_divisors`),
   - Every subset `S ∈ bonfSubsets P₀ r` has product `∏ p ∈ S, p ≤ P₀ ^ r ≪ x^(δ/1000)`.
3. **`L¹` prime-factor count tail (`ω(d) > r`)** and **`L¹` large common prime tail (`p > P₀`)**:
   both bounded in `L¹` by `(1/32) * x^(3/4) / (log x)^20` before Cauchy-Schwarz in `w`.
4. **`bilinear_diff_clean_dispersion_reduction`**: reduces the Type II bilinear difference
   `|∑ d ∑ m α(d) β(m) (fiOddRep (d*m) - fiCompWeight (d*m))|` to `x^(3/4) / (log x)^20`
   provided the clean, radially-and-Bonferroni-weighted layer-`k` dispersion sum on
   `gDiskPrimary (M₀ / 2) (2 * M₁)` with `Int.gcd w.re w.im ≤ gCut M₀ D₁` is
   `≤ (D₁ * √x) / (576 * (log x)^42)` for every `k ≤ twoAdicCutoffK x`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Clean Cutoffs, `αClean`, and `PrimeFactoredCoeff` Preservation -/

/-- Prime cutoff `P₀ = ⌊(log x)^100⌋₊` for clean coprimality truncation. -/
noncomputable def P0Clean (x : ℝ) : ℕ := ⌊((Real.log x) ^ 10) ^ 10⌋₊

/-- Even Bonferroni prime-count cutoff `r = 2 * ⌈100 * log (log x)⌉₊`. -/
noncomputable def rBonf (x : ℝ) : ℕ := 2 * ⌈100 * Real.log (Real.log x)⌉₊

/-- Greatest-common-divisor cutoff `G_cut = ⌊√(M₀ / D₁)⌋₊` for the outer `w` weight. -/
noncomputable def gCut (M₀ D₁ : ℕ) : ℕ := ⌊Real.sqrt ((M₀ : ℝ) / (D₁ : ℝ))⌋₊

lemma rBonf_even (x : ℝ) : Even (rBonf x) :=
  ⟨⌈100 * Real.log (Real.log x)⌉₊, by unfold rBonf; ring⟩

/-- Truncation of `α` to integers `d` with at most `r` distinct prime factors. -/
def αClean (r : ℕ) (α : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d.primeFactors.card ≤ r then α d else 0

lemma αClean_bound (r : ℕ) {α : ℕ → ℝ} (hα : ∀ d, |α d| ≤ 1) (d : ℕ) :
    |αClean r α d| ≤ 1 := by
  unfold αClean
  split_ifs
  · exact hα d
  · simp

lemma αClean_sub_eq (r : ℕ) (α : ℕ → ℝ) (d : ℕ) :
    α d - αClean r α d = if r < d.primeFactors.card then α d else 0 := by
  unfold αClean
  by_cases h : d.primeFactors.card ≤ r
  · rw [if_pos h, if_neg (by omega), sub_self]
  · rw [if_neg h, if_pos (by omega), sub_zero]

/-- `αClean r α` preserves `PrimeFactoredCoeff Y D₀ D₁` verbatim because every prime factor
`p = d / d₀ ≥ L d₀` strictly exceeds all prime factors of `d₀`, so `ω(d) = ω(d₀) + 1`. -/
def primeFactoredCoeff_αClean {Y D₀ D₁ r : ℕ} {α : ℕ → ℝ}
    (hα : PrimeFactoredCoeff Y D₀ D₁ α) :
    PrimeFactoredCoeff Y D₀ D₁ (αClean r α) :=
  { supp := fun d hd => by
      apply hα.supp d
      intro h0
      apply hd
      unfold αClean
      rw [h0]
      split_ifs <;> rfl
    bound := αClean_bound r hα.bound
    base := hα.base.filter (fun d₀ => d₀.primeFactors.card + 1 ≤ r)
    base_spec := fun d₀ hd₀ => hα.base_spec d₀ (Finset.mem_filter.mp hd₀).1
    c := hα.c
    c_bound := fun d₀ hd₀ => hα.c_bound d₀ (Finset.mem_filter.mp hd₀).1
    L := hα.L
    R := hα.R
    L_gt_Y := fun d₀ hd₀ => hα.L_gt_Y d₀ (Finset.mem_filter.mp hd₀).1
    L_gt_fac := fun d₀ hd₀ => hα.L_gt_fac d₀ (Finset.mem_filter.mp hd₀).1
    R_le := fun d₀ hd₀ => hα.R_le d₀ (Finset.mem_filter.mp hd₀).1
    eq_sum := fun d => by
      have hcard_eq : ∀ d₀ ∈ hα.base,
          d₀ ∣ d → (d / d₀).Prime → hα.L d₀ ≤ d / d₀ →
          d.primeFactors.card = d₀.primeFactors.card + 1 := by
        intro d₀ hd₀ hdvd hp hL
        have hd₀_pos : 0 < d₀ := (hα.base_spec d₀ hd₀).1
        have hd_eq : d = d₀ * (d / d₀) := (Nat.mul_div_cancel' hdvd).symm
        have hpf : d.primeFactors = d₀.primeFactors ∪ (d / d₀).primeFactors := by
          conv_lhs => rw [hd_eq]
          exact Nat.primeFactors_mul hd₀_pos.ne' hp.ne_zero
        rw [hpf, hp.primeFactors]
        have hnotmem : d / d₀ ∉ d₀.primeFactors := by
          intro hm
          have hlt := hα.L_gt_fac d₀ hd₀ (d / d₀) hm
          omega
        rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnotmem]
      unfold αClean
      rw [hα.eq_sum d, Finset.sum_filter]
      by_cases hle : d.primeFactors.card ≤ r
      · rw [if_pos hle]
        refine Finset.sum_congr rfl (fun d₀ hd₀ => ?_)
        by_cases hcond : d₀ ∣ d ∧ (d / d₀).Prime ∧ hα.L d₀ ≤ d / d₀ ∧ d / d₀ ≤ hα.R d₀
        · have hc := hcard_eq d₀ hd₀ hcond.1 hcond.2.1 hcond.2.2.1
          rw [if_pos hcond, if_pos (by omega)]
        · rw [if_neg hcond, mul_zero]
          split_ifs <;> ring
      · rw [if_neg hle]
        symm
        refine Finset.sum_eq_zero (fun d₀ hd₀ => ?_)
        by_cases hcond : d₀ ∣ d ∧ (d / d₀).Prime ∧ hα.L d₀ ≤ d / d₀ ∧ d / d₀ ≤ hα.R d₀
        · have hc := hcard_eq d₀ hd₀ hcond.1 hcond.2.1 hcond.2.2.1
          rw [if_neg (by omega)]
        · rw [if_neg hcond, mul_zero]
          split_ifs <;> rfl }

/-! ### Section 2: Elementary Divisor & `ω(d) > r` Tail Bounds -/

/-- `2 ^ d.primeFactors.card ≤ d.divisors.card` for every `d ≥ 1`. -/
lemma two_pow_omega_le_divisors {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d.primeFactors.card ≤ d.divisors.card := by
  have hd0 : d ≠ 0 := by omega
  have hmaps : ∀ S ∈ d.primeFactors.powerset, (∏ p ∈ S, p) ∈ d.divisors := by
    intro S hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    have hsub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
    exact Finset.prod_primes_dvd d
      (fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (↑d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have heq' : ∏ p ∈ S₁, p = ∏ p ∈ S₂, p := heq
    have hsub₁ : S₁ ⊆ d.primeFactors := Finset.mem_powerset.mp hS₁
    have hsub₂ : S₂ ⊆ d.primeFactors := Finset.mem_powerset.mp hS₂
    ext p
    constructor
    · intro hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hsub₁ hp)
      have hdvd : p ∣ ∏ q ∈ S₂, q := by rw [← heq']; exact Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hsub₂ hq)
      have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
      rwa [this]
    · intro hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hsub₂ hp)
      have hdvd : p ∣ ∏ q ∈ S₁, q := by rw [heq']; exact Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hsub₁ hq)
      have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
      rwa [this]
  calc 2 ^ d.primeFactors.card = d.primeFactors.powerset.card := (Finset.card_powerset _).symm
    _ = (d.primeFactors.powerset.image (fun S => ∏ p ∈ S, p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ d.divisors.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

/-- Elementary harmonic sum bound `∑_{k=1}^N 1/k ≤ log N + 1` for `1 ≤ N`. -/
lemma harmonic_sum_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hnp1_pos.ne']; ring
      have h2 := Real.log_le_sub_one_of_pos (div_pos hn_pos hnp1_pos)
      rw [Real.log_div hn_pos.ne' hnp1_pos.ne'] at h2
      linarith
    linarith

/-- Elementary second moment of the divisor function:
`∑_{d=1}^N τ(d)^2 ≤ N * (log N + 1)^3` for every `N ≥ 1`. -/
theorem sum_divisors_sq_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ^ 2 ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := by
  set I := Finset.Icc 1 N
  have hpt : ∀ d ∈ I, (d.divisors.card : ℝ) ^ 2 ≤
      ∑ t ∈ (I ×ˢ I) ×ˢ I, if t.1.1 * t.1.2 * t.2 ∣ d then (1 : ℝ) else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hcard : d.divisors.card ^ 2 ≤
        (((I ×ˢ I) ×ˢ I).filter (fun t => t.1.1 * t.1.2 * t.2 ∣ d)).card := by
      rw [sq, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun ab : ℕ × ℕ => ((Nat.gcd ab.1 ab.2, ab.1 / Nat.gcd ab.1 ab.2), ab.2 / Nat.gcd ab.1 ab.2))
        ?_ ?_
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        have ha_dvd : ab.1 ∣ d := Nat.dvd_of_mem_divisors ha
        have hb_dvd : ab.2 ∣ d := Nat.dvd_of_mem_divisors hb
        have ha_pos : 1 ≤ ab.1 := Nat.pos_of_dvd_of_pos ha_dvd hd1
        have hb_pos : 1 ≤ ab.2 := Nat.pos_of_dvd_of_pos hb_dvd hd1
        set g := Nat.gcd ab.1 ab.2
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left ab.2 ha_pos
        have hg_dvd_a : g ∣ ab.1 := Nat.gcd_dvd_left ab.1 ab.2
        have hg_dvd_b : g ∣ ab.2 := Nat.gcd_dvd_right ab.1 ab.2
        have ha'_pos : 1 ≤ ab.1 / g := Nat.div_pos (Nat.le_of_dvd ha_pos hg_dvd_a) hg_pos
        have hb'_pos : 1 ≤ ab.2 / g := Nat.div_pos (Nat.le_of_dvd hb_pos hg_dvd_b) hg_pos
        have ha_le : ab.1 ≤ N := (Nat.le_of_dvd hd1 ha_dvd).trans hdN
        have hb_le : ab.2 ≤ N := (Nat.le_of_dvd hd1 hb_dvd).trans hdN
        have hg_le : g ≤ N := (Nat.le_of_dvd ha_pos hg_dvd_a).trans ha_le
        have ha'_le : ab.1 / g ≤ N := (Nat.div_le_self ab.1 g).trans ha_le
        have hb'_le : ab.2 / g ≤ N := (Nat.div_le_self ab.2 g).trans hb_le
        have hlcm_eq : g * (ab.1 / g) * (ab.2 / g) = Nat.lcm ab.1 ab.2 := by
          have h1 : g * (ab.1 / g) = ab.1 := Nat.mul_div_cancel' hg_dvd_a
          have h2 : g * (ab.2 / g) = ab.2 := Nat.mul_div_cancel' hg_dvd_b
          have h3 : Nat.gcd ab.1 ab.2 * Nat.lcm ab.1 ab.2 = ab.1 * ab.2 := Nat.gcd_mul_lcm ab.1 ab.2
          have h4 : g * (g * (ab.1 / g) * (ab.2 / g)) = g * Nat.lcm ab.1 ab.2 := by
            calc g * (g * (ab.1 / g) * (ab.2 / g))
                = (g * (ab.1 / g)) * (g * (ab.2 / g)) := by ring
              _ = ab.1 * ab.2 := by rw [h1, h2]
              _ = g * Nat.lcm ab.1 ab.2 := h3.symm
          exact Nat.eq_of_mul_eq_mul_left hg_pos h4
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, Finset.mem_Icc.mpr ⟨ha'_pos, ha'_le⟩⟩,
          Finset.mem_Icc.mpr ⟨hb'_pos, hb'_le⟩⟩, ?_⟩
        rw [hlcm_eq]
        exact Nat.lcm_dvd ha_dvd hb_dvd
      · intro ab₁ hab₁ ab₂ hab₂ heq
        have hg_eq : Nat.gcd ab₁.1 ab₁.2 = Nat.gcd ab₂.1 ab₂.2 := congrArg (fun x => x.1.1) heq
        have ha'_eq : ab₁.1 / Nat.gcd ab₁.1 ab₁.2 = ab₂.1 / Nat.gcd ab₂.1 ab₂.2 :=
          congrArg (fun x => x.1.2) heq
        have hb'_eq : ab₁.2 / Nat.gcd ab₁.1 ab₁.2 = ab₂.2 / Nat.gcd ab₂.1 ab₂.2 :=
          congrArg (fun x => x.2) heq
        ext
        · calc ab₁.1 = Nat.gcd ab₁.1 ab₁.2 * (ab₁.1 / Nat.gcd ab₁.1 ab₁.2) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            _ = Nat.gcd ab₂.1 ab₂.2 * (ab₂.1 / Nat.gcd ab₂.1 ab₂.2) := by
                rw [ha'_eq, hg_eq]
            _ = ab₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        · calc ab₁.2 = Nat.gcd ab₁.1 ab₁.2 * (ab₁.2 / Nat.gcd ab₁.1 ab₁.2) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
            _ = Nat.gcd ab₂.1 ab₂.2 * (ab₂.2 / Nat.gcd ab₂.1 ab₂.2) := by
                rw [hb'_eq, hg_eq]
            _ = ab₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hsum_eq : ((((I ×ˢ I) ×ˢ I).filter (fun t => t.1.1 * t.1.2 * t.2 ∣ d)).card : ℝ) =
        ∑ t ∈ (I ×ˢ I) ×ˢ I, if t.1.1 * t.1.2 * t.2 ∣ d then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hsum_eq]
    exact_mod_cast hcard
  have hmult : ∀ m : ℕ, 1 ≤ m →
      (∑ d ∈ I, if m ∣ d then (1 : ℝ) else 0) ≤ (N : ℝ) / (m : ℝ) := by
    intro m hm
    have hcard : (I.filter (fun d => m ∣ d)).card ≤ N / m := by
      have hsub : (I.filter (fun d => m ∣ d)).image (fun d => d / m) ⊆ Finset.Icc 1 (N / m) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        rcases Finset.mem_filter.mp hd with ⟨hdI, hdvd⟩
        rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdN⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hdvd) hm, Nat.div_le_div_right hdN⟩
      have hinj : Set.InjOn (fun d => d / m) (↑(I.filter (fun d => m ∣ d)) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        have heq' : d₁ / m = d₂ / m := heq
        calc d₁ = m * (d₁ / m) := (Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2).symm
          _ = m * (d₂ / m) := by rw [heq']
          _ = d₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2
      calc (I.filter (fun d => m ∣ d)).card
          = ((I.filter (fun d => m ∣ d)).image (fun d => d / m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (N / m)).card := Finset.card_le_card hsub
        _ = N / m := by simp
    have hsum_eq : (∑ d ∈ I, if m ∣ d then (1 : ℝ) else 0) = ((I.filter (fun d => m ∣ d)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have hleR : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hm)]
      exact_mod_cast Nat.div_mul_le_self N m
    exact (by exact_mod_cast hcard : _ ≤ ((N / m : ℕ) : ℝ)).trans hleR
  have hH := harmonic_sum_Icc_le hN
  have hH_nn : 0 ≤ ∑ k ∈ I, (1 : ℝ) / (k : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ∑ d ∈ I, (d.divisors.card : ℝ) ^ 2
      ≤ ∑ d ∈ I, ∑ t ∈ (I ×ˢ I) ×ˢ I, if t.1.1 * t.1.2 * t.2 ∣ d then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ t ∈ (I ×ˢ I) ×ˢ I, ∑ d ∈ I, if t.1.1 * t.1.2 * t.2 ∣ d then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ t ∈ (I ×ˢ I) ×ˢ I, (N : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have h1 : 1 ≤ t.1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1).1
        have h2 : 1 ≤ t.1.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).2).1
        have h3 : 1 ≤ t.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp ht).2).1
        exact hmult (t.1.1 * t.1.2 * t.2) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    _ = (N : ℝ) * (∑ k ∈ I, (1 : ℝ) / (k : ℝ)) ^ 3 := by
        rw [Finset.sum_product, Finset.sum_product]
        have hrew : ∀ g a b : ℕ, (N : ℝ) / ((g * a * b : ℕ) : ℝ) =
            ((N : ℝ) * ((1 : ℝ) / (g : ℝ)) * ((1 : ℝ) / (a : ℝ))) * ((1 : ℝ) / (b : ℝ)) := by
          intro g a b; push_cast; ring
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
        have h2 : ∑ i ∈ I, ∑ i_1 ∈ I, (N : ℝ) * (1 / (i : ℝ)) * (1 / (i_1 : ℝ)) =
            (N : ℝ) * (∑ i ∈ I, (1 : ℝ) / (i : ℝ)) * (∑ i_1 ∈ I, (1 : ℝ) / (i_1 : ℝ)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [h2]; ring
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH_nn hH 3) (Nat.cast_nonneg N)

/-- Markov tail bound for `∑_{d ≤ N, ω(d) > r} τ(d)` via `2^ω(d) ≤ τ(d)`. -/
theorem sum_divisors_bad_omega_le {N r : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => r < d.primeFactors.card), (d.divisors.card : ℝ) ≤
      ((N : ℝ) * (Real.log (N : ℝ) + 1) ^ 3) / (2 ^ r : ℝ) := by
  have h2pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  rw [le_div_iff₀ h2pos, Finset.sum_mul]
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => r < d.primeFactors.card),
          (d.divisors.card : ℝ) * (2 ^ r : ℝ)
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => r < d.primeFactors.card),
          (d.divisors.card : ℝ) ^ 2 := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        rcases Finset.mem_filter.mp hd with ⟨hdI, hr⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
        have h2le : (2 ^ r : ℝ) ≤ (d.divisors.card : ℝ) := by
          have h1 : 2 ^ r ≤ 2 ^ d.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hr.le
          exact_mod_cast h1.trans (two_pow_omega_le_divisors hd1)
        rw [sq]
        exact mul_le_mul_of_nonneg_left h2le (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := sum_divisors_sq_Icc_le hN

/-- Elementary reciprocal-squares tail bound: for `1 ≤ P ≤ N`,
`∑_{n ∈ Icc (P + 1) N} 1 / n^2 ≤ 1 / P`. -/
lemma sum_inv_sq_tail_le {P N : ℕ} (hP : 1 ≤ P) :
    ∑ n ∈ Finset.Icc (P + 1) N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (P : ℝ) := by
  by_cases hlt : N < P + 1
  · have hemp : Finset.Icc (P + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push_neg at hlt
    have htele : ∀ n ∈ Finset.Icc (P + 1) N,
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hnm1' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hnm1'.ne' hnp.ne', one_mul, mul_one,
          show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hnm1' hnp) (by nlinarith)
    have hsum_tele : ∀ M : ℕ, P + 1 ≤ M →
        ∑ n ∈ Finset.Icc (P + 1) M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          1 / (P : ℝ) - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsp : Finset.Icc (P + 1) (m + 1) = insert (m + 1) (Finset.Icc (P + 1) m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ n ∈ Finset.Icc (P + 1) N, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc (P + 1) N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum htele
      _ = 1 / (P : ℝ) - 1 / (N : ℝ) := hsum_tele N hlt
      _ ≤ 1 / (P : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith

/-! ### Section 3: Bonferroni Upper-Bound Sieve Weight `bonfWeight` -/

/-- Odd primes up to `P₀`. -/
def oddPrimesLe (P₀ : ℕ) : Finset ℕ := (Finset.Icc 3 P₀).filter Nat.Prime

/-- All subsets of `oddPrimesLe P₀` of cardinality at most `r`. -/
def bonfSubsets (P₀ r : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (r + 1)).biUnion (fun j => (oddPrimesLe P₀).powersetCard j)

/-- Bonferroni upper-bound sieve weight on `w : GaussianInt` for odd primes `≤ P₀`
and cardinality cutoff `r`. -/
def bonfWeight (P₀ r : ℕ) (w : GaussianInt) : ℝ :=
  ∑ S ∈ bonfSubsets P₀ r,
    if (∀ p ∈ S, (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im) then (-1 : ℝ) ^ S.card else 0

/-- Exact alternating binomial truncated sum identity:
`∑_{j=0}^r (-1)^j C(m + 1, j) = (-1)^r C(m, r)`. -/
lemma alt_sum_choose_succ (m r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ((Nat.choose (m + 1) j : ℕ) : ℝ) =
      (-1 : ℝ) ^ r * ((Nat.choose m r : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

lemma bonfWeight_eq_alt_sum (P₀ r : ℕ) (w : GaussianInt) :
    let T := (oddPrimesLe P₀).filter (fun p : ℕ => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
    bonfWeight P₀ r w =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ((Nat.choose T.card j : ℕ) : ℝ) := by
  intro T
  unfold bonfWeight bonfSubsets
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (r + 1)) : Set ℕ)
      (fun j => (oddPrimesLe P₀).powersetCard j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hfilt : ((oddPrimesLe P₀).powersetCard j).filter
      (fun S : Finset ℕ => ∀ p ∈ S, (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im) = T.powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hdvd⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hdvd p hp⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hcard⟩,
             fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
  rw [← Finset.sum_filter, hfilt]
  have hcongr : ∀ S ∈ T.powersetCard j, (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ j := fun S hS => by
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- **Bonferroni Positivity**: for every even `r` and every `w : GaussianInt`,
`0 ≤ bonfWeight P₀ r w`. -/
theorem bonfWeight_nonneg {P₀ r : ℕ} (hr : Even r) (w : GaussianInt) :
    0 ≤ bonfWeight P₀ r w := by
  rw [bonfWeight_eq_alt_sum]
  set T := (oddPrimesLe P₀).filter (fun p : ℕ => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]
    have hsum : ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have hch : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
        rw [hch]; simp
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h
    rw [hsum]; norm_num
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, alt_sum_choose_succ m r]
    rcases hr with ⟨t, rfl⟩
    have hm1 : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hm1, one_mul]
    exact Nat.cast_nonneg _

private lemma nat_dvd_natAbs_of_int {p : ℕ} {a : ℤ} (h : (p : ℤ) ∣ a) : p ∣ a.natAbs :=
  Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)

/-- For every primitive `w : GaussianInt`, `bonfWeight P₀ r w = 1`. -/
theorem bonfWeight_eq_one_of_prim (P₀ r : ℕ) {w : GaussianInt} (hprim : IsPrimitive w) :
    bonfWeight P₀ r w = 1 := by
  rw [bonfWeight_eq_alt_sum]
  set T := (oddPrimesLe P₀).filter (fun p : ℕ => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
  have hT0 : T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hre, him⟩
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hpP).2
    have hgcd : p ∣ Int.gcd w.re w.im := Nat.dvd_gcd (nat_dvd_natAbs_of_int hre) (nat_dvd_natAbs_of_int him)
    rw [hprim] at hgcd
    exact hpp.not_dvd_one hgcd
  rw [hT0, Finset.card_empty]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    have hch : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
    rw [hch]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h

/-- Pointwise upper bound `bonfWeight P₀ r w ≤ (Int.gcd w.re w.im).divisors.card` for `w ≠ 0`. -/
theorem bonfWeight_le_divisors {P₀ r : ℕ} (hr : Even r) {w : GaussianInt} (hw : w ≠ 0) :
    bonfWeight P₀ r w ≤ ((Int.gcd w.re w.im).divisors.card : ℝ) := by
  set g := Int.gcd w.re w.im
  have hg_pos : 1 ≤ g := by
    have hg0 : g ≠ 0 := by
      intro h0
      have hre0 : w.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
      have him0 : w.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h0)
      exact hw (by ext <;> assumption)
    omega
  rw [bonfWeight_eq_alt_sum]
  set T := (oddPrimesLe P₀).filter (fun p : ℕ => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
  have hT_sub : T ⊆ g.primeFactors := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hre, him⟩
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hpP).2
    exact Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_gcd (nat_dvd_natAbs_of_int hre) (nat_dvd_natAbs_of_int him), by omega⟩
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]
    have hsum : ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have hch : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
        rw [hch]; simp
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h
    rw [hsum]
    have h1 : 1 ≤ g.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact_mod_cast h1
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hm_le : m ≤ g.primeFactors.card := by
      have hcle : T.card ≤ g.primeFactors.card := Finset.card_le_card hT_sub
      omega
    rw [hm, alt_sum_choose_succ m r]
    rcases hr with ⟨t, rfl⟩
    have hm1 : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hm1, one_mul]
    have hch_le : Nat.choose m (t + t) ≤ 2 ^ g.primeFactors.card := by
      have h1 : Nat.choose m (t + t) ≤ 2 ^ m := Nat.choose_le_two_pow m (t + t)
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) hm_le)
    exact_mod_cast hch_le.trans (two_pow_omega_le_divisors hg_pos)

/-- Every `S ∈ bonfSubsets P₀ r` has product `∏ p ∈ S, p ≤ P₀ ^ r` (for `1 ≤ P₀`). -/
lemma prod_le_of_mem_bonfSubsets {P₀ r : ℕ} (hP₀ : 1 ≤ P₀) {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r) :
    ∏ p ∈ S, p ≤ P₀ ^ r := by
  rcases Finset.mem_biUnion.mp hS with ⟨j, hj, hSp⟩
  rcases Finset.mem_powersetCard.mp hSp with ⟨hsub, hcard⟩
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc ∏ p ∈ S, p
      ≤ ∏ _p ∈ S, P₀ := Finset.prod_le_prod'
          (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2)
    _ = P₀ ^ S.card := by rw [Finset.prod_const]
    _ = P₀ ^ j := by rw [hcard]
    _ ≤ P₀ ^ r := Nat.pow_le_pow_right hP₀ hj_le

/-- Cardinality of `bonfSubsets P₀ r` is at most `(r + 1) * P₀ ^ r` (for `1 ≤ P₀`). -/
lemma card_bonfSubsets_le {P₀ r : ℕ} (hP₀ : 1 ≤ P₀) :
    (bonfSubsets P₀ r).card ≤ (r + 1) * P₀ ^ r := by
  unfold bonfSubsets
  have hcardP : (oddPrimesLe P₀).card ≤ P₀ := by
    calc (oddPrimesLe P₀).card ≤ (Finset.Icc 3 P₀).card := Finset.card_filter_le _ _
      _ ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card (fun p hp => Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hp).1; omega, (Finset.mem_Icc.mp hp).2⟩)
      _ = P₀ := by simp
  calc ((Finset.range (r + 1)).biUnion (fun j => (oddPrimesLe P₀).powersetCard j)).card
      ≤ ∑ j ∈ Finset.range (r + 1), ((oddPrimesLe P₀).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), Nat.choose (oddPrimesLe P₀).card j := by
        apply Finset.sum_congr rfl; intro j _; exact Finset.card_powersetCard _ _
    _ ≤ ∑ _j ∈ Finset.range (r + 1), P₀ ^ r := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch : Nat.choose (oddPrimesLe P₀).card j ≤ (oddPrimesLe P₀).card ^ j := by
          have h1 : (Nat.choose (oddPrimesLe P₀).card j : ℝ) ≤
              ((oddPrimesLe P₀).card : ℝ) ^ j / (Nat.factorial j : ℝ) :=
            Nat.choose_le_pow_div j (oddPrimesLe P₀).card
          have h2 : ((oddPrimesLe P₀).card : ℝ) ^ j / (Nat.factorial j : ℝ) ≤
              ((oddPrimesLe P₀).card : ℝ) ^ j :=
            div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)
          exact_mod_cast h1.trans h2
        calc Nat.choose (oddPrimesLe P₀).card j
            ≤ (oddPrimesLe P₀).card ^ j := hch
          _ ≤ P₀ ^ j := Nat.pow_le_pow_left hcardP j
          _ ≤ P₀ ^ r := Nat.pow_le_pow_right hP₀ hj_le
    _ = (r + 1) * P₀ ^ r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Section 4: Clean Layer-`k` Predicates and Inner Sums -/

/-- `P₀`-clean 2-adic layer `k` predicate for `fiOddInnerSumK`: drops primitivity at primes `> P₀`
and drops `IsPrimitive w` (which is handled outside by `bonfWeight`). -/
def IsFIPairKClean (P₀ k : ℕ) (δ_ang : ℝ) (w z : GaussianInt) : Prop :=
  1 ≤ (w * z).re ∧
  δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ) ∧
  (∃ b₀ : ℕ, Odd b₀ ∧ (w * z).im = (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ P₀ → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im))

/-- `P₀`-clean 2-adic layer `k` predicate for `fiSmoothInnerSumK`. -/
def IsCompPairKClean (P₀ k : ℕ) (δ_ang : ℝ) (w z : GaussianInt) : Prop :=
  1 ≤ (w * z).re ∧
  1 ≤ (w * z).im ∧
  δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ) ∧
  (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ P₀ → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im))

/-- Clean inner sum for `fiOddRep` at layer `k`. -/
noncomputable def fiOddInnerSumKClean (P₀ k : ℕ) (δ_ang : ℝ) (D₀ D₁ : ℕ)
    (α : ℕ → ℝ) (w : GaussianInt) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsFIPairKClean P₀ k δ_ang w z), α z.norm.toNat

/-- Clean inner sum for `fiCompWeight` at layer `k`. -/
noncomputable def fiSmoothInnerSumKClean (P₀ k : ℕ) (δ_ang : ℝ) (D₀ D₁ : ℕ)
    (α : ℕ → ℝ) (w : GaussianInt) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPairKClean P₀ k δ_ang w z),
    α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)

/-- Primary Gaussian integers in the annulus `[M_lo, M_hi]` WITHOUT `IsPrimitive w`. -/
noncomputable def gDiskPrimary (M_lo M_hi : ℕ) : Finset GaussianInt :=
  (gDisk M_hi).filter (fun w => IsPrimary w ∧ (M_lo : ℤ) ≤ w.norm ∧ w.norm ≤ (M_hi : ℤ))

lemma mem_gDiskPrimary_iff {M_lo M_hi : ℕ} {w : GaussianInt} :
    w ∈ gDiskPrimary M_lo M_hi ↔ IsPrimary w ∧ (M_lo : ℤ) ≤ w.norm ∧ w.norm ≤ (M_hi : ℤ) := by
  unfold gDiskPrimary
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_gDisk_of_norm_le h.2.2, h⟩⟩

lemma gBoxPrimary_subset_gDiskPrimary {M₀ M₁ : ℕ} :
    gBoxPrimary M₀ M₁ ⊆ gDiskPrimary (M₀ / 2) (2 * M₁) := by
  intro w hw
  rcases mem_gBoxPrimary_iff.mp hw with ⟨hprim_w, _, _, hlo, hhi⟩
  rw [mem_gDiskPrimary_iff]
  exact ⟨hprim_w, le_trans (by exact_mod_cast Nat.div_le_self M₀ 2) hlo,
    le_trans hhi (by exact_mod_cast (by omega : M₁ ≤ 2 * M₁))⟩

private lemma isPrimitive_mul_iff_no_common_prime {w z : GaussianInt}
    (hw_prim : IsPrimitive w) (hw_odd : Odd w.norm) (hz_prim : IsPrimitive z) (hz_odd : Odd z.norm) :
    IsPrimitive (w * z) ↔
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im) := by
  constructor
  · intro hpwz p hp ⟨hdn, hdim⟩
    have hdiv := (prime_dvd_gmul_iff hp w z).mpr (Or.inr ⟨hdn, hdim⟩)
    have hgcd : p ∣ Int.gcd (w * z).re (w * z).im :=
      Nat.dvd_gcd (nat_dvd_natAbs_of_int hdiv.1) (nat_dvd_natAbs_of_int hdiv.2)
    rw [hpwz] at hgcd
    exact hp.not_dvd_one hgcd
  · intro hall
    by_contra hne
    have hgcd_gt : 1 < Int.gcd (w * z).re (w * z).im := by
      have hpos : 0 < Int.gcd (w * z).re (w * z).im := by
        have hne0 : w * z ≠ 0 := by
          intro h0
          have hnorm0 : (w * z).norm = 0 := by rw [h0]; simp
          rw [Zsqrtd.norm_mul] at hnorm0
          rcases mul_eq_zero.mp hnorm0 with h1 | h2
          · rcases hw_odd with ⟨r, hr⟩; omega
          · rcases hz_odd with ⟨r, hr⟩; omega
        by_contra h0
        have hg0 : Int.gcd (w * z).re (w * z).im = 0 := by omega
        have hre0 : (w * z).re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0)
        have him0 : (w * z).im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)
        exact hne0 (by ext <;> assumption)
      unfold IsPrimitive at hne; omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd (w * z).re (w * z).im ≠ 1)
    have hre : (p : ℤ) ∣ (w * z).re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _)))
    have him : (p : ℤ) ∣ (w * z).im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _)))
    rcases (prime_dvd_gmul_iff hp w z).mp ⟨hre, him⟩ with ⟨hw1, hw2⟩ | ⟨hdn, hdim⟩
    · have hg : p ∣ Int.gcd w.re w.im := Nat.dvd_gcd (nat_dvd_natAbs_of_int hw1) (nat_dvd_natAbs_of_int hw2)
      rw [hw_prim] at hg; exact hp.not_dvd_one hg
    · exact hall p hp ⟨hdn, hdim⟩

lemma isFIPairK_iff_clean_and_no_large_prime {P₀ k : ℕ} {δ_ang : ℝ} {w z : GaussianInt}
    (hw_prim : IsPrimitive w) (hw_odd : Odd w.norm) (hz_prim : IsPrimitive z) (hz_odd : Odd z.norm) :
    IsFIPairK k δ_ang w z ↔
      IsFIPairKClean P₀ k δ_ang w z ∧
      (∀ p : ℕ, p.Prime → P₀ < p → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im)) := by
  have hprim_iff := isPrimitive_mul_iff_no_common_prime hw_prim hw_odd hz_prim hz_odd
  have h2_ndvd : ¬ ((2 : ℤ) ∣ z.norm) := by rintro ⟨t, ht⟩; rcases hz_odd with ⟨r, hr⟩; omega
  have hodd_wz : Odd (w * z).norm := by rw [Zsqrtd.norm_mul]; exact hw_odd.mul hz_odd
  constructor
  · intro h
    have hcomp := isCompPair_of_isFIPair h.1
    have hall := hprim_iff.mp hcomp.1
    rcases h with ⟨hfi, hang, b₀, hb₀, him⟩
    exact ⟨⟨hfi.1, hang, ⟨b₀, hb₀, him⟩, fun p hp _ _ => hall p hp⟩, fun p hp _ => hall p hp⟩
  · rintro ⟨⟨hre1, hang, ⟨b₀, hb₀, him⟩, hle⟩, hgt⟩
    have hpwz : IsPrimitive (w * z) := by
      rw [hprim_iff]
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2; rintro ⟨h2, _⟩; exact h2_ndvd h2
      · by_cases hple : p ≤ P₀
        · exact hle p hp hp2 hple
        · exact hgt p hp (by omega)
    set b : ℕ := 2 ^ k * b₀
    have hb1 : 1 ≤ b := Nat.mul_pos (by positivity) hb₀.pos
    have him_b : (w * z).im = (b : ℤ) ^ 2 := by
      rw [him]; dsimp only [b]; push_cast
      have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
      rw [h4]; ring
    have hcop_b : Nat.Coprime (w * z).re.toNat b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg_dvd : Nat.gcd (w * z).re.toNat b ∣ Int.gcd (w * z).re (w * z).im := by
        have hre_abs : (w * z).re.natAbs = (w * z).re.toNat := by omega
        have him_abs : (w * z).im.natAbs = b ^ 2 := by rw [him_b]; exact_mod_cast Int.natAbs_natCast (b ^ 2)
        change Nat.gcd (w * z).re.toNat b ∣ Nat.gcd (w * z).re.natAbs (w * z).im.natAbs
        rw [hre_abs, him_abs]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self b (by norm_num)))
      rw [hpwz] at hg_dvd
      exact Nat.eq_one_of_dvd_one hg_dvd
    exact ⟨⟨hre1, ⟨b, hb1, him_b, hcop_b⟩, hodd_wz⟩, hang, ⟨b₀, hb₀, him⟩⟩

lemma isCompPairK_iff_clean_and_no_large_prime {P₀ k : ℕ} {δ_ang : ℝ} {w z : GaussianInt}
    (hw_prim : IsPrimitive w) (hw_odd : Odd w.norm) (hz_prim : IsPrimitive z) (hz_odd : Odd z.norm) :
    IsCompPairK k δ_ang w z ↔
      IsCompPairKClean P₀ k δ_ang w z ∧
      (∀ p : ℕ, p.Prime → P₀ < p → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im)) := by
  have hprim_iff := isPrimitive_mul_iff_no_common_prime hw_prim hw_odd hz_prim hz_odd
  have h2_ndvd : ¬ ((2 : ℤ) ∣ z.norm) := by rintro ⟨t, ht⟩; rcases hz_odd with ⟨r, hr⟩; omega
  have hodd_wz : Odd (w * z).norm := by rw [Zsqrtd.norm_mul]; exact hw_odd.mul hz_odd
  constructor
  · rintro ⟨⟨hpwz, hre1, him1, _⟩, hang, hmod⟩
    have hall := hprim_iff.mp hpwz
    exact ⟨⟨hre1, him1, hang, hmod, fun p hp _ _ => hall p hp⟩, fun p hp _ => hall p hp⟩
  · rintro ⟨⟨hre1, him1, hang, hmod, hle⟩, hgt⟩
    have hpwz : IsPrimitive (w * z) := by
      rw [hprim_iff]
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2; rintro ⟨h2, _⟩; exact h2_ndvd h2
      · by_cases hple : p ≤ P₀
        · exact hle p hp hp2 hple
        · exact hgt p hp (by omega)
    exact ⟨⟨hpwz, hre1, him1, hodd_wz⟩, hang, hmod⟩

/-! ### Section 5: Gaussian Prime Factorization Count for `p > P₀` -/

/-- If `p` is an odd prime, `w` and `z` are primitive of odd norm, and `p ∣ z.norm` and `p ∣ (w * z).im`,
then there exists a primary `π : GaussianInt` of norm `p` such that `π ∣ z` and `star π ∣ w`. -/
lemma exists_primary_factor_of_common_prime {p : ℕ} (hp : p.Prime)
    {w z : GaussianInt} (hw_prim : IsPrimitive w) (hw_odd : Odd w.norm)
    (hz_prim : IsPrimitive z) (hz_odd : Odd z.norm)
    (hdn : (p : ℤ) ∣ z.norm) (hdim : (p : ℤ) ∣ (w * z).im) :
    ∃ π : GaussianInt, IsPrimary π ∧ π.norm = (p : ℤ) ∧ π ∣ z ∧ star π ∣ w := by
  obtain ⟨π, ⟨hπ_prim, hπ_dvd_z, hπ_norm⟩, _⟩ :=
    exists_unique_primary_dvd_of_dvd_norm hz_prim hz_odd hp.one_le hdn
  have hdiv_wz := (prime_dvd_gmul_iff hp w z).mpr (Or.inr ⟨hdn, hdim⟩)
  have hp_dvd_wz : (p : GaussianInt) ∣ w * z := by
    rcases hdiv_wz.1 with ⟨a, ha⟩
    rcases hdiv_wz.2 with ⟨b, hb⟩
    refine ⟨⟨a, b⟩, ?_⟩
    have hpre : (p : GaussianInt).re = (p : ℤ) := rfl
    have hpim : (p : GaussianInt).im = 0 := rfl
    ext
    · rw [gmul_re (p : GaussianInt) ⟨a, b⟩, hpre, hpim]; linarith
    · rw [gmul_im (p : GaussianInt) ⟨a, b⟩, hpre, hpim]; linarith
  have hπ_star : π * star π = (p : GaussianInt) := by
    rw [mul_star_eq_norm, hπ_norm]; rfl
  rcases hπ_dvd_z with ⟨z', hz'⟩
  have hstar_dvd_wz' : star π ∣ w * z' := by
    rw [← hπ_star, hz'] at hp_dvd_wz
    rcases hp_dvd_wz with ⟨q, hq⟩
    have hπ0 : π ≠ 0 := by
      intro h0; rw [h0] at hπ_norm; simp at hπ_norm; exact hp.ne_zero (by exact_mod_cast hπ_norm.symm)
    have hmul : π * (w * z') = π * (star π * q) := by
      calc π * (w * z') = w * (π * z') := by ring
        _ = π * star π * q := hq
        _ = π * (star π * q) := by ring
    exact ⟨q, mul_left_cancel₀ hπ0 hmul⟩
  -- Show `IsRelPrime (star π) z'` so `star π ∣ w`!
  have hrel : IsRelPrime (star π) z' := by
    intro u hu1 hu2
    have hstar_u_dvd_z : star u ∣ z := by
      have h1 : star u ∣ star (star π) := gstar_dvd hu1
      rw [star_star] at h1
      exact dvd_trans h1 ⟨z', hz'⟩
    have hu_dvd_z : u ∣ z := dvd_trans hu2 ⟨π, by rw [hz']; ring⟩
    have hu_dvd_star_z : u ∣ star z := by
      have := gstar_dvd hstar_u_dvd_z
      rwa [star_star] at this
    exact isRelPrime_star_of_primitive_odd hz_prim hz_odd hu_dvd_z hu_dvd_star_z
  exact ⟨π, hπ_prim, hπ_norm, ⟨z', hz'⟩, hrel.dvd_of_dvd_mul_right hstar_dvd_wz'⟩

/-- Every prime `p` has at most `2` primary Gaussian integers of norm `p`. -/
lemma card_primary_of_norm_prime_le_two {p : ℕ} (hp : p.Prime) :
    ((gDisk p).filter (fun π => IsPrimary π ∧ π.norm = (p : ℤ))).card ≤ 2 := by
  set S := (gDisk p).filter (fun π => IsPrimary π ∧ π.norm = (p : ℤ))
  by_cases hne : S.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    rcases Finset.mem_filter.mp hπ₀ with ⟨_, hπ₀_prim, hπ₀_norm⟩
    have hsub : S ⊆ ({π₀, star π₀} : Finset GaussianInt) := by
      intro π hπ
      rcases Finset.mem_filter.mp hπ with ⟨_, hπ_prim, hπ_norm⟩
      have hπ_dvd_p : π ∣ (p : GaussianInt) := ⟨star π, by rw [mul_star_eq_norm, hπ_norm]; rfl⟩
      have hp_eq : (p : GaussianInt) = π₀ * star π₀ := by rw [mul_star_eq_norm, hπ₀_norm]; rfl
      rw [hp_eq] at hπ_dvd_p
      -- `π` is irreducible (prime norm `p`!), hence prime in the Euclidean domain `GaussianInt`.
      have hπ_irr : Irreducible π := by
        refine ⟨?_, ?_⟩
        · intro hu
          rcases isUnit_iff_dvd_one.mp hu with ⟨v, hv⟩
          have hn := congrArg Zsqrtd.norm hv
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_one, hπ_norm] at hn
          have h1 : (p : ℤ) ∣ 1 := ⟨v.norm, hn⟩
          have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
          exact hp.not_dvd_one hp1
        · intro a b hab
          have hn := congrArg Zsqrtd.norm hab
          rw [Zsqrtd.norm_mul, hπ_norm] at hn
          have ha_nn : 0 ≤ a.norm := gnorm_nonneg a
          have hb_nn : 0 ≤ b.norm := gnorm_nonneg b
          have hnat : p = a.norm.toNat * b.norm.toNat := by
            have : (p : ℤ) = (a.norm.toNat : ℤ) * (b.norm.toNat : ℤ) := by
              rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]; exact hn
            exact_mod_cast this
          rcases hp.eq_one_or_self_of_dvd a.norm.toNat ⟨b.norm.toNat, hnat⟩ with ha1 | hap
          · left
            have han1 : a.norm = 1 := by omega
            exact isUnit_iff_dvd_one.mpr ⟨star a, by rw [mul_star_eq_norm, han1]; rfl⟩
          · right
            have hb1 : b.norm.toNat = 1 := by
              rw [hap] at hnat
              exact (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)).symm
            have hbn1 : b.norm = 1 := by omega
            exact isUnit_iff_dvd_one.mpr ⟨star b, by rw [mul_star_eq_norm, hbn1]; rfl⟩
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      rcases hπ_prime.dvd_or_dvd hπ_dvd_p with h1 | h2
      · rcases h1 with ⟨u, hu⟩
        have hun : u.norm = 1 := by
          have hn := congrArg Zsqrtd.norm hu
          rw [Zsqrtd.norm_mul, hπ₀_norm, hπ_norm] at hn
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          exact mul_left_cancel₀ hp0 (by linarith)
        have hu_unit : IsUnit u := isUnit_iff_dvd_one.mpr ⟨star u, by rw [mul_star_eq_norm, hun]; rfl⟩
        rcases hu_unit with ⟨u', rfl⟩
        have heq : π = π₀ := eq_of_associated_primary hπ_prim hπ₀_prim ⟨u', hu.symm⟩
        simp [heq]
      · rcases h2 with ⟨u, hu⟩
        have hun : u.norm = 1 := by
          have hn := congrArg Zsqrtd.norm hu
          rw [Zsqrtd.norm_mul, norm_star_eq, hπ₀_norm, hπ_norm] at hn
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          exact mul_left_cancel₀ hp0 (by linarith)
        have hu_unit : IsUnit u := isUnit_iff_dvd_one.mpr ⟨star u, by rw [mul_star_eq_norm, hun]; rfl⟩
        rcases hu_unit with ⟨u', rfl⟩
        have heq : π = star π₀ := eq_of_associated_primary hπ_prim (isPrimary_star hπ₀_prim) ⟨u', hu.symm⟩
        simp [heq]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Counting bound for smooth pairs `(w, z)` divisible by a fixed odd prime `p`:
`#{(w, z) ∈ gBoxPrimary M₀ M₁ × gBoxAll D₀ D₁ : p ∣ z.norm ∧ p ∣ (w * z).im} ≤ 162 * M₁ * D₁ / p^2`. -/
theorem card_common_prime_pairs_smooth_le {p M₀ M₁ D₀ D₁ : ℕ} (hp : p.Prime)
    (hpM : p ≤ M₁) (hpD : p ≤ D₁) :
    ((((gBoxPrimary M₀ M₁) ×ˢ (gBoxAll D₀ D₁)).filter
      (fun wz => (p : ℤ) ∣ wz.2.norm ∧ (p : ℤ) ∣ (wz.1 * wz.2).im)).card : ℝ) ≤
      162 * (M₁ : ℝ) * (D₁ : ℝ) / ((p : ℝ) ^ 2) := by
  set PSet := (gDisk p).filter (fun π => IsPrimary π ∧ π.norm = (p : ℤ))
  set Good := ((gBoxPrimary M₀ M₁) ×ˢ (gBoxAll D₀ D₁)).filter
    (fun wz => (p : ℤ) ∣ wz.2.norm ∧ (p : ℤ) ∣ (wz.1 * wz.2).im)
  have hsub : Good ⊆ PSet.biUnion (fun π =>
      ((gDisk (M₁ / p)) ×ˢ (gDisk (D₁ / p))).image (fun q => (star π * q.1, π * q.2))) := by
    intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hprod, hdn, hdim⟩
    rcases Finset.mem_product.mp hprod with ⟨hw, hz⟩
    rcases mem_gBoxPrimary_iff.mp hw with ⟨_, hw_prim, hw_odd, _, hw_hi⟩
    rcases mem_gBoxAll_iff.mp hz with ⟨hz_prim, hz_odd, _, hz_hi⟩
    obtain ⟨π, hπ_prim, hπ_norm, ⟨z', hz'⟩, ⟨w', hw'⟩⟩ :=
      exists_primary_factor_of_common_prime hp hw_prim hw_odd hz_prim hz_odd hdn hdim
    rw [Finset.mem_biUnion]
    refine ⟨π, Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le (le_of_eq hπ_norm), hπ_prim, hπ_norm⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(w', z'), Finset.mem_product.mpr ⟨?_, ?_⟩, Prod.ext hw'.symm hz'.symm⟩
    · apply mem_gDisk_of_norm_le
      have hn : wz.1.norm = (p : ℤ) * w'.norm := by rw [hw', Zsqrtd.norm_mul, norm_star_eq, hπ_norm]
      have hw'_nn : 0 ≤ w'.norm := gnorm_nonneg w'
      have hnat : p * w'.norm.toNat ≤ M₁ := by
        have : ((p * w'.norm.toNat : ℕ) : ℤ) ≤ (M₁ : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hw'_nn, ← hn]; exact hw_hi
        exact_mod_cast this
      have hdiv : w'.norm.toNat ≤ M₁ / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      have : (w'.norm.toNat : ℤ) ≤ ((M₁ / p : ℕ) : ℤ) := by exact_mod_cast hdiv
      rwa [Int.toNat_of_nonneg hw'_nn] at this
    · apply mem_gDisk_of_norm_le
      have hn : wz.2.norm = (p : ℤ) * z'.norm := by rw [hz', Zsqrtd.norm_mul, hπ_norm]
      have hz'_nn : 0 ≤ z'.norm := gnorm_nonneg z'
      have hnat : p * z'.norm.toNat ≤ D₁ := by
        have : ((p * z'.norm.toNat : ℕ) : ℤ) ≤ (D₁ : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hz'_nn, ← hn]; exact hz_hi
        exact_mod_cast this
      have hdiv : z'.norm.toNat ≤ D₁ / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      have : (z'.norm.toNat : ℤ) ≤ ((D₁ / p : ℕ) : ℤ) := by exact_mod_cast hdiv
      rwa [Int.toNat_of_nonneg hz'_nn] at this
  have hcard_nat : Good.card ≤ 2 * (9 * (M₁ / p)) * (9 * (D₁ / p)) := by
    have hMdiv : 1 ≤ M₁ / p := Nat.div_pos hpM hp.pos
    have hDdiv : 1 ≤ D₁ / p := Nat.div_pos hpD hp.pos
    calc Good.card
        ≤ (PSet.biUnion (fun π => ((gDisk (M₁ / p)) ×ˢ (gDisk (D₁ / p))).image
            (fun q => (star π * q.1, π * q.2)))).card := Finset.card_le_card hsub
      _ ≤ ∑ π ∈ PSet, (((gDisk (M₁ / p)) ×ˢ (gDisk (D₁ / p))).image
            (fun q => (star π * q.1, π * q.2))).card := Finset.card_biUnion_le
      _ ≤ ∑ _π ∈ PSet, ((9 * (M₁ / p)) * (9 * (D₁ / p))) := by
          refine Finset.sum_le_sum (fun π _ => ?_)
          calc (((gDisk (M₁ / p)) ×ˢ (gDisk (D₁ / p))).image _).card
              ≤ ((gDisk (M₁ / p)) ×ˢ (gDisk (D₁ / p))).card := Finset.card_image_le
            _ = (gDisk (M₁ / p)).card * (gDisk (D₁ / p)).card := Finset.card_product _ _
            _ ≤ (9 * (M₁ / p)) * (9 * (D₁ / p)) :=
                Nat.mul_le_mul (card_gDisk_le (M₁ / p) hMdiv) (card_gDisk_le (D₁ / p) hDdiv)
      _ = PSet.card * ((9 * (M₁ / p)) * (9 * (D₁ / p))) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * ((9 * (M₁ / p)) * (9 * (D₁ / p))) := Nat.mul_le_mul_right _ (card_primary_of_norm_prime_le_two hp)
      _ = 2 * (9 * (M₁ / p)) * (9 * (D₁ / p)) := by ring
  have hMdivR : ((M₁ / p : ℕ) : ℝ) ≤ (M₁ : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp.pos)]
    exact_mod_cast Nat.div_mul_le_self M₁ p
  have hDdivR : ((D₁ / p : ℕ) : ℝ) ≤ (D₁ : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp.pos)]
    exact_mod_cast Nat.div_mul_le_self D₁ p
  calc (Good.card : ℝ)
      ≤ (2 * (9 * ((M₁ / p : ℕ) : ℝ)) * (9 * ((D₁ / p : ℕ) : ℝ))) := by exact_mod_cast hcard_nat
    _ ≤ 2 * (9 * ((M₁ : ℝ) / (p : ℝ))) * (9 * ((D₁ : ℝ) / (p : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMdivR (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left hDdivR (by norm_num)) (by positivity) (by positivity)
    _ = 162 * (M₁ : ℝ) * (D₁ : ℝ) / ((p : ℝ) ^ 2) := by ring

/-- Counting bound for `IsFIPairKClean` pairs `(w, z)` divisible by a fixed odd prime `p`:
`#{(w, z) ∈ gBoxPrimary M₀ M₁ × gBoxAll D₀ D₁ : IsFIPairKClean 0 k δ_ang w z ∧ p ∣ z.norm ∧ p ∣ (w * z).im}
 ≤ 180 * (D₁ / p) * ((M₁ * D₁)^(1/4) / p) * (√(M₁ / D₀) + 1) ≤ 360 * (M₁ * D₁)^(3/4) / p^2` (when `D₀ ≤ M₁`). -/
theorem card_common_prime_pairs_odd_le {p k M₀ M₁ D₀ D₁ : ℕ} {δ_ang : ℝ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁M₁ : D₀ ≤ M₁)
    (hpM : p ≤ M₁) (hpD : p ≤ D₁) :
    ((((gBoxPrimary M₀ M₁) ×ˢ (gBoxAll D₀ D₁)).filter
      (fun wz => IsFIPairKClean 0 k δ_ang wz.1 wz.2 ∧
        (p : ℤ) ∣ wz.2.norm ∧ (p : ℤ) ∣ (wz.1 * wz.2).im)).card : ℝ) ≤
      360 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2) := by
  set PSet := (gDisk p).filter (fun π => IsPrimary π ∧ π.norm = (p : ℤ))
  set Good := ((gBoxPrimary M₀ M₁) ×ˢ (gBoxAll D₀ D₁)).filter
    (fun wz => IsFIPairKClean 0 k δ_ang wz.1 wz.2 ∧
      (p : ℤ) ∣ wz.2.norm ∧ (p : ℤ) ∣ (wz.1 * wz.2).im)
  set B' : ℕ := ⌊((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / (p : ℝ)⌋₊
  -- For each `π ∈ PSet`, every `(w, z) ∈ Good` with `π ∣ z` and `star π ∣ w` satisfies:
  -- `z = π z'` (`z' ∈ gDisk (D₁/p)` primitive, `z'.norm ≥ D₀/p`), `w = star π w'` (`w' ∈ gDisk (M₁/p)`),
  -- `(w * z).im = p * (w' * z').im = 4^k b₀²` ⇒ `p ∣ b₀` (`b₀ = p b'`, `1 ≤ b' ≤ B'`),
  -- and `(w' * z').im = 4^k * p * (b')²` ⇒ `(z' * star (star w')).im`? Just `(star z' * star w').im = -4^k p (b')²`!
  have hB'_bound : ∀ w z : GaussianInt, w ∈ gBoxPrimary M₀ M₁ → z ∈ gBoxAll D₀ D₁ →
      ∀ b₀ : ℕ, Odd b₀ → (w * z).im = (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2 → (p : ℤ) ∣ (w * z).im →
      p ∣ b₀ ∧ 1 ≤ b₀ / p ∧ b₀ / p ≤ B' := by
    intro w z hw hz b₀ hb₀ him hdim
    have hp_dvd_b0 : p ∣ b₀ := by
      have h1 : (p : ℤ) ∣ (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2 := him ▸ hdim
      have hnat : p ∣ 4 ^ k * b₀ ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using h1)
      rcases hp.dvd_mul.mp hnat with h4 | hb2
      · have h2 : p ∣ 4 := hp.dvd_of_dvd_pow h4
        have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h2)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this) hp_odd
      · exact hp.dvd_of_dvd_pow hb2
    have hb'_pos : 1 ≤ b₀ / p := Nat.div_pos (Nat.le_of_dvd hb₀.pos hp_dvd_b0) hp.pos
    have hb0_sq_le : ((b₀ : ℝ) ^ 2) ≤ Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      have him_le : ((w * z).im : ℝ) ≤ Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
        have hw_hi : (w.norm : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (mem_gBoxPrimary_iff.mp hw).2.2.2.2
        have hz_hi : (z.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast (mem_gBoxAll_iff.mp hz).2.2.2
        have him2 : (((w * z).im : ℝ)) ^ 2 ≤ ((w * z).norm : ℝ) := by
          have : (w * z).im ^ 2 ≤ (w * z).norm := by rw [gnorm_eq]; nlinarith [sq_nonneg (w * z).re]
          exact_mod_cast this
        have hnorm_le : ((w * z).norm : ℝ) ≤ (M₁ : ℝ) * (D₁ : ℝ) := by
          rw [Zsqrtd.norm_mul]; push_cast
          exact mul_le_mul hw_hi hz_hi (by exact_mod_cast gnorm_nonneg z) (Nat.cast_nonneg M₁)
        exact Real.le_sqrt_of_sq_le (him2.trans hnorm_le)
      have h4k_ge1 : (1 : ℝ) ≤ (4 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
      have himR : ((w * z).im : ℝ) = (4 ^ k : ℝ) * (b₀ : ℝ) ^ 2 := by exact_mod_cast him
      nlinarith [sq_nonneg (b₀ : ℝ)]
    have hb0_le : (b₀ : ℝ) ≤ ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.sqrt_le_sqrt hb0_sq_le
      rw [Real.sqrt_sq (Nat.cast_nonneg b₀), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity)] at h1
      have hq : ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = 1 / 4 := by norm_num
      rwa [hq] at h1
    have hb'_le : b₀ / p ≤ B' := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by exact_mod_cast hp.pos)]
      have heq : ((b₀ / p : ℕ) : ℝ) * (p : ℝ) = (b₀ : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hp_dvd_b0
      linarith
    exact ⟨hp_dvd_b0, hb'_pos, hb'_le⟩
  -- For fixed `π ∈ PSet`, `z' ∈ gDisk (D₁/p)` (with `IsPrimitive z'` and `D₀ ≤ p * z'.norm`), and `b' ∈ Icc 1 B'`,
  -- count `w' ∈ gDisk (M₁/p)` with `(w' * z').im = 4^k * p * (b')²` via `card_line_solutions_in_gDisk_le`!
  have hline_bd : ∀ z' : GaussianInt, IsPrimitive z' → (D₀ : ℤ) ≤ (p : ℤ) * z'.norm →
      ∀ c : ℤ,
      (((gDisk (M₁ / p)).filter (fun w' => (w' * z').im = c)).card : ℝ) ≤
        6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 := by
    intro z' hz'_prim hz'_lo c
    have hz'_pos : 0 < z'.norm := by
      have : (0 : ℤ) < (p : ℤ) * z'.norm := lt_of_lt_of_le (by exact_mod_cast hD₀) hz'_lo
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      nlinarith
    have hz'_ne0 : z' ≠ 0 := by intro h0; rw [h0] at hz'_pos; simp at hz'_pos
    have hbij : ((gDisk (M₁ / p)).filter (fun w' => (w' * z').im = c)).card =
        ((gDisk (M₁ / p)).filter (fun w' => (star z' * star w').im = -c)).card := by
      refine Finset.card_bij (fun w' _ => w') ?_ (fun _ _ _ _ h => h) ?_
      · intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hd, him⟩
        refine Finset.mem_filter.mpr ⟨hd, ?_⟩
        rw [gmul_im] at him ⊢
        change z'.re * (-w'.im) + (-z'.im) * w'.re = -c
        linarith
      · intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hd, him⟩
        refine ⟨w', Finset.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩
        rw [gmul_im] at him ⊢
        change z'.re * (-w'.im) + (-z'.im) * w'.re = -c at him
        linarith
    rw [hbij]
    have hMdiv : 1 ≤ M₁ / p := Nat.div_pos hpM hp.pos
    have hsz_ne0 : star z' ≠ 0 := by
      intro h0; exact hz'_ne0 (by have := congrArg star h0; simpa using this)
    have hcl := (card_line_solutions_in_gDisk_le hsz_ne0 (-c) hMdiv).2
    have hgcd1 : (Int.gcd (star z').re (star z').im : ℝ) = 1 := by
      change (Int.gcd z'.re (-z'.im) : ℝ) = 1
      rw [Int.gcd_neg]; exact_mod_cast hz'_prim
    rw [hgcd1, mul_one, norm_star_eq] at hcl
    have hrat : Real.sqrt ((M₁ / p : ℕ) : ℝ) / Real.sqrt (z'.norm : ℝ) ≤
        Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      have hMp : ((M₁ / p : ℕ) : ℝ) ≤ (M₁ : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hp.pos)]
        exact_mod_cast Nat.div_mul_le_self M₁ p
      have hzn_ge : (D₀ : ℝ) / (p : ℝ) ≤ (z'.norm : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hp.pos)]
        have : (D₀ : ℝ) ≤ (p : ℝ) * (z'.norm : ℝ) := by exact_mod_cast hz'_lo
        linarith
      rw [← Real.sqrt_div (Nat.cast_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
      have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have h1 : ((M₁ / p : ℕ) : ℝ) / (z'.norm : ℝ) ≤ ((M₁ : ℝ) / (p : ℝ)) / ((D₀ : ℝ) / (p : ℝ)) :=
        div_le_div₀ (by positivity) hMp (div_pos hD0p hpp) hzn_ge
      have h2 : ((M₁ : ℝ) / (p : ℝ)) / ((D₀ : ℝ) / (p : ℝ)) = (M₁ : ℝ) / (D₀ : ℝ) := by
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp [hpR]
      linarith
    have hmul6 : 6 * Real.sqrt ((M₁ / p : ℕ) : ℝ) / Real.sqrt (z'.norm : ℝ) ≤
        6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
    linarith [hcl, hmul6]
  -- Cover `Good` by `(π, z', b', w')` and sum!
  set ZGood := (gDisk (D₁ / p)).filter (fun z' => IsPrimitive z' ∧ (D₀ : ℤ) ≤ (p : ℤ) * z'.norm)
  have hcov : Good ⊆ PSet.biUnion (fun π => ZGood.biUnion (fun z' =>
      (Finset.Icc 1 B').biUnion (fun b' =>
        ((gDisk (M₁ / p)).filter (fun w' => (w' * z').im = (4 ^ k : ℤ) * (p : ℤ) * (b' : ℤ) ^ 2)).image
          (fun w' => (star π * w', π * z'))))) := by
    intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hprod, ⟨_, _, ⟨b₀, hb₀, him⟩, _⟩, hdn, hdim⟩
    rcases Finset.mem_product.mp hprod with ⟨hw, hz⟩
    rcases mem_gBoxPrimary_iff.mp hw with ⟨_, hw_prim, hw_odd, _, hw_hi⟩
    rcases mem_gBoxAll_iff.mp hz with ⟨hz_prim, hz_odd, hz_lo, hz_hi⟩
    obtain ⟨π, hπ_prim, hπ_norm, ⟨z', hz'⟩, ⟨w', hw'⟩⟩ :=
      exists_primary_factor_of_common_prime hp hw_prim hw_odd hz_prim hz_odd hdn hdim
    obtain ⟨hp_dvd_b0, hb'_pos, hb'_le⟩ := hB'_bound wz.1 wz.2 hw hz b₀ hb₀ him hdim
    have hz'_prim : IsPrimitive z' := by
      unfold IsPrimitive
      by_contra hne1
      have hg0 : Int.gcd z'.re z'.im ≠ 0 := by
        intro h0
        have hr0 : z'.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
        have hi0 : z'.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h0)
        have hz'0 : z' = 0 := by ext <;> assumption
        rw [hz'0, mul_zero] at hz'
        rw [hz'] at hz_odd; simp at hz_odd
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hre : (q : ℤ) ∣ z'.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hqdvd (Nat.gcd_dvd_left _ _)))
      have him' : (q : ℤ) ∣ z'.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hqdvd (Nat.gcd_dvd_right _ _)))
      have hqz_re : (q : ℤ) ∣ wz.2.re := by rw [hz', gmul_re]; exact dvd_sub (dvd_mul_of_dvd_right hre _) (dvd_mul_of_dvd_right him' _)
      have hqz_im : (q : ℤ) ∣ wz.2.im := by rw [hz', gmul_im]; exact dvd_add (dvd_mul_of_dvd_right him' _) (dvd_mul_of_dvd_right hre _)
      have hqg : q ∣ Int.gcd wz.2.re wz.2.im := Nat.dvd_gcd (nat_dvd_natAbs_of_int hqz_re) (nat_dvd_natAbs_of_int hqz_im)
      rw [hz_prim] at hqg; exact hq.not_dvd_one hqg
    have hz'_norm : wz.2.norm = (p : ℤ) * z'.norm := by rw [hz', Zsqrtd.norm_mul, hπ_norm]
    have hw'_norm : wz.1.norm = (p : ℤ) * w'.norm := by rw [hw', Zsqrtd.norm_mul, norm_star_eq, hπ_norm]
    have hz'_disk : z' ∈ gDisk (D₁ / p) := by
      apply mem_gDisk_of_norm_le
      have hz'_nn : 0 ≤ z'.norm := gnorm_nonneg z'
      have hnat : p * z'.norm.toNat ≤ D₁ := by
        have : ((p * z'.norm.toNat : ℕ) : ℤ) ≤ (D₁ : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hz'_nn, ← hz'_norm]; exact hz_hi
        exact_mod_cast this
      have hdiv : z'.norm.toNat ≤ D₁ / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      have : (z'.norm.toNat : ℤ) ≤ ((D₁ / p : ℕ) : ℤ) := by exact_mod_cast hdiv
      rwa [Int.toNat_of_nonneg hz'_nn] at this
    have hw'_disk : w' ∈ gDisk (M₁ / p) := by
      apply mem_gDisk_of_norm_le
      have hw'_nn : 0 ≤ w'.norm := gnorm_nonneg w'
      have hnat : p * w'.norm.toNat ≤ M₁ := by
        have : ((p * w'.norm.toNat : ℕ) : ℤ) ≤ (M₁ : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hw'_nn, ← hw'_norm]; exact hw_hi
        exact_mod_cast this
      have hdiv : w'.norm.toNat ≤ M₁ / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      have : (w'.norm.toNat : ℤ) ≤ ((M₁ / p : ℕ) : ℤ) := by exact_mod_cast hdiv
      rwa [Int.toNat_of_nonneg hw'_nn] at this
    have hw'z'_im : (w' * z').im = (4 ^ k : ℤ) * (p : ℤ) * ((b₀ / p : ℕ) : ℤ) ^ 2 := by
      have hmul_eq : wz.1 * wz.2 = (p : GaussianInt) * (w' * z') := by
        calc wz.1 * wz.2 = (star π * w') * (π * z') := by rw [hw', hz']
          _ = (π * star π) * (w' * z') := by ring
          _ = (p : GaussianInt) * (w' * z') := by rw [mul_star_eq_norm, hπ_norm]; rfl
      have him_mul : (wz.1 * wz.2).im = (p : ℤ) * (w' * z').im := by
        rw [hmul_eq, gmul_im]; change (p : ℤ) * (w' * z').im + 0 * (w' * z').re = _; ring
      have hb0_eq : (b₀ : ℤ) = (p : ℤ) * ((b₀ / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hp_dvd_b0).symm
      rw [him_mul, hb0_eq] at him
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact mul_left_cancel₀ hp0 (by linarith [show (4 ^ k : ℤ) * ((p : ℤ) * ((b₀ / p : ℕ) : ℤ)) ^ 2 =
        (p : ℤ) * ((4 ^ k : ℤ) * (p : ℤ) * ((b₀ / p : ℕ) : ℤ) ^ 2) by ring])
    rw [Finset.mem_biUnion]
    refine ⟨π, Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le (le_of_eq hπ_norm), hπ_prim, hπ_norm⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨z', Finset.mem_filter.mpr ⟨hz'_disk, hz'_prim, hz'_norm ▸ hz_lo⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨b₀ / p, Finset.mem_Icc.mpr ⟨hb'_pos, hb'_le⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨w', Finset.mem_filter.mpr ⟨hw'_disk, hw'z'_im⟩, Prod.ext hw'.symm hz'.symm⟩
  have hcard_R : (Good.card : ℝ) ≤
      (PSet.card : ℝ) * ((ZGood.card : ℝ) * ((B' : ℝ) * (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1))) := by
    have h1 : (Good.card : ℝ) ≤
        ∑ π ∈ PSet, ∑ z' ∈ ZGood, ∑ b' ∈ Finset.Icc 1 B',
          (((gDisk (M₁ / p)).filter (fun w' => (w' * z').im = (4 ^ k : ℤ) * (p : ℤ) * (b' : ℤ) ^ 2)).card : ℝ) := by
      have hnat : Good.card ≤
          ∑ π ∈ PSet, ∑ z' ∈ ZGood, ∑ b' ∈ Finset.Icc 1 B',
            ((gDisk (M₁ / p)).filter (fun w' => (w' * z').im = (4 ^ k : ℤ) * (p : ℤ) * (b' : ℤ) ^ 2)).card := by
        calc Good.card
            ≤ (PSet.biUnion _).card := Finset.card_le_card hcov
          _ ≤ ∑ π ∈ PSet, (ZGood.biUnion _).card := Finset.card_biUnion_le
          _ ≤ ∑ π ∈ PSet, ∑ z' ∈ ZGood, ((Finset.Icc 1 B').biUnion _).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
          _ ≤ ∑ π ∈ PSet, ∑ z' ∈ ZGood, ∑ b' ∈ Finset.Icc 1 B',
                (((gDisk (M₁ / p)).filter _).image _).card :=
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
          _ ≤ ∑ π ∈ PSet, ∑ z' ∈ ZGood, ∑ b' ∈ Finset.Icc 1 B',
                ((gDisk (M₁ / p)).filter _).card :=
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
                Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
      exact_mod_cast hnat
    refine h1.trans ?_
    calc ∑ π ∈ PSet, ∑ z' ∈ ZGood, ∑ b' ∈ Finset.Icc 1 B',
            (((gDisk (M₁ / p)).filter (fun w' => (w' * z').im = (4 ^ k : ℤ) * (p : ℤ) * (b' : ℤ) ^ 2)).card : ℝ)
        ≤ ∑ _π ∈ PSet, ∑ _z' ∈ ZGood, ∑ _b' ∈ Finset.Icc 1 B',
            (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
          refine Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun z' hz' => Finset.sum_le_sum (fun b' _ => ?_)))
          rcases Finset.mem_filter.mp hz' with ⟨_, hz'_prim, hz'_lo⟩
          exact hline_bd z' hz'_prim hz'_lo _
      _ = (PSet.card : ℝ) * ((ZGood.card : ℝ) * ((B' : ℝ) * (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hP_le : (PSet.card : ℝ) ≤ 2 := by exact_mod_cast card_primary_of_norm_prime_le_two hp
  have hZ_le : (ZGood.card : ℝ) ≤ 9 * (D₁ : ℝ) / (p : ℝ) := by
    have hDdiv : 1 ≤ D₁ / p := Nat.div_pos hpD hp.pos
    have h1 : ZGood.card ≤ 9 * (D₁ / p) := (Finset.card_filter_le _ _).trans (card_gDisk_le (D₁ / p) hDdiv)
    have h2 : ((D₁ / p : ℕ) : ℝ) ≤ (D₁ : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp.pos)]
      exact_mod_cast Nat.div_mul_le_self D₁ p
    calc (ZGood.card : ℝ) ≤ 9 * ((D₁ / p : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ 9 * ((D₁ : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 9 * (D₁ : ℝ) / (p : ℝ) := by ring
  have hB'_le : (B' : ℝ) ≤ ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / (p : ℝ) :=
    Nat.floor_le (by positivity)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
    rw [Real.one_le_sqrt, one_le_div (by exact_mod_cast hD₀)]
    exact_mod_cast hD₁M₁
  have hline_le : 6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 ≤ 7 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by linarith
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD₀ hD₁M₁)
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD₀ hD₀₁)
  have hpow_id : (D₁ : ℝ) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) =
      ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) := by
    rw [Real.sqrt_div hM1_pos.le, Real.sqrt_div hD1_pos.le]
    have h1 : (D₁ : ℝ) * Real.sqrt (M₁ : ℝ) = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * Real.sqrt (D₁ : ℝ) := by
      rw [Real.sqrt_mul hM1_pos.le]; ring_nf; rw [Real.sq_sqrt hD1_pos.le]; ring
    have h2 : Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) =
        ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (mul_pos hM1_pos hD1_pos)]
      congr 1; norm_num
    calc (D₁ : ℝ) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ))
        = ((D₁ : ℝ) * Real.sqrt (M₁ : ℝ)) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / Real.sqrt (D₀ : ℝ) := by ring
      _ = (Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
            (Real.sqrt (D₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by rw [h1]; ring
      _ = ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * (Real.sqrt (D₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by rw [h2]
  calc (Good.card : ℝ)
      ≤ (PSet.card : ℝ) * ((ZGood.card : ℝ) * ((B' : ℝ) * (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1))) := hcard_R
    _ ≤ 2 * ((9 * (D₁ : ℝ) / (p : ℝ)) * ((((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / (p : ℝ)) *
          (7 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))))) :=
        mul_le_mul hP_le
          (mul_le_mul hZ_le
            (mul_le_mul hB'_le hline_le (by positivity) (by positivity))
            (by positivity) (by positivity))
          (by positivity) (by norm_num)
    _ = 126 * ((D₁ : ℝ) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) /
          ((p : ℝ) ^ 2) := by ring
    _ = 126 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ))) / ((p : ℝ) ^ 2) := by
        rw [hpow_id]
    _ ≤ 360 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2) := by
        have hnn : 0 ≤ ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2) := by
          positivity
        have hrew : 126 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ))) / ((p : ℝ) ^ 2) =
            126 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2)) := by ring
        have hrew2 : 360 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2) =
            360 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2)) := by ring
        rw [hrew, hrew2]; linarith


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
