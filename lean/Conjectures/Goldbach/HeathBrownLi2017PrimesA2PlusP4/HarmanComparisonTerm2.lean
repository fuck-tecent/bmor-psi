import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTypeII
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonMult
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SelbergStripBound
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.FundamentalLemmaAsymptotic

/-!
# Harman Comparison Term 2: Prime Range `[z₂, sqrt X]`

This module bounds Term 2 in the 2-step Buchstab-Harman decomposition:
`sum_{p in [z₂, sqrt X]} sum_{m in roughSet (X / p) p} (f_A(p * m) - f_B(p * m))`
where `z₂ = floor(X^(2505/10000))`.

1. **Selberg strip `[z_strip, sqrt X]`** (`z_strip = floor(X^(1/2 - δ))`):
   Since `f_B >= 0`, `f_A - f_B <= f_A`, and `SelbergStripBound.strip_upper_bound` bounds the
   strip sum of `f_A` by `C_strip * δ * (boxMainTerm X / log X)`.
2. **Main Type II range `[z₂, z_strip - 1]`**:
   Since `z₂^4 > X`, every `m in roughSet (X / p) p` for `p >= z₂` is either `1` (where both
   `f_A(p)` and `f_B(p)` vanish), a single prime `q >= p`, or a product `q * r` of two primes
   `p <= q <= r`. Partitioning primes into `O(log X)` dyadic blocks `[z₂ * 2^i, z₂ * 2^(i+1) - 1]`,
   using 2-fold and 3-fold symmetry on same-block variables together with
   `harman_typeII_dyadic_bound` and `sum_box_sq_prime_dvd_le`, bounds the main range by
   `O(X^(3/4) / (log X)^3) <= δ * (boxMainTerm X / log X)`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

section DyadicPrimeBlocks

/-- Signed comparison difference `f_A(n) - f_B(n)` at scale `(X, z₀, H)`. -/
noncomputable def harmanDiff (X z₀ H n : ℕ) : ℝ :=
  (boxPrimeCount X n : ℝ) - boxRoughSeqPiecewise X z₀ H n

lemma abs_harmanDiff_le_add (X z₀ H n : ℕ) :
    |harmanDiff X z₀ H n| ≤ (boxPrimeCount X n : ℝ) + boxRoughSeqPiecewise X z₀ H n := by
  unfold harmanDiff
  have hA : (0 : ℝ) ≤ (boxPrimeCount X n : ℝ) := Nat.cast_nonneg _
  have hB : 0 ≤ boxRoughSeqPiecewise X z₀ H n := boxRoughSeqPiecewise_nonneg X z₀ H n
  exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg hA, abs_of_nonneg hB])

lemma abs_harmanDiff_le_two_boxP2 {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H) :
    |harmanDiff X z₀ H n| ≤ 2 * (boxP2 X : ℝ) := by
  have h1 := abs_harmanDiff_le_add X z₀ H n
  have hA : (boxPrimeCount X n : ℝ) ≤ (boxP2 X : ℝ) := by
    exact_mod_cast boxPrimeCount_le_boxP2 X n
  have hB : boxRoughSeqPiecewise X z₀ H n ≤ (boxP2 X : ℝ) :=
    boxRoughSeqPiecewise_le_boxP2 hX hz hH
  linarith

lemma harmanDiff_eq_zero_of_lt_boxP1_pow4 {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hn : n < (boxP1 X) ^ 4) :
    harmanDiff X z₀ H n = 0 := by
  unfold harmanDiff
  rw [harman_boxPrimeCount_eq_zero_of_lt_boxP1_pow4 hn,
      harman_boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4 hX hn]
  simp

lemma harmanDiff_eq_zero_of_gt_X {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hn : X < n) :
    harmanDiff X z₀ H n = 0 := by
  unfold harmanDiff
  rw [boxPrimeCount_eq_zero_of_gt_X hn,
      boxRoughSeqPiecewise_eq_zero_of_gt_X hX hH hn]
  simp

/-- `i`-th dyadic block of primes in `[z₂, upper]`: primes in
    `[z₂ * 2^i, min (z₂ * 2^(i+1) - 1) upper]`. -/
noncomputable def primeDyadicBlock (z₂ upper i : ℕ) : Finset ℕ :=
  (Finset.Icc (z₂ * 2 ^ i) (min (z₂ * 2 ^ (i + 1) - 1) upper)).filter Nat.Prime

lemma mem_primeDyadicBlock_iff {z₂ upper i q : ℕ} :
    q ∈ primeDyadicBlock z₂ upper i ↔
      z₂ * 2 ^ i ≤ q ∧ q ≤ min (z₂ * 2 ^ (i + 1) - 1) upper ∧ Nat.Prime q := by
  unfold primeDyadicBlock
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma primeDyadicBlock_pairwiseDisjoint (z₂ upper : ℕ) (hz₂ : 1 ≤ z₂) :
    Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 upper + 1)) : Set ℕ)
      (primeDyadicBlock z₂ upper) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro q hqi hqj
  rw [mem_primeDyadicBlock_iff] at hqi hqj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : z₂ * 2 ^ (i + 1) ≤ z₂ * 2 ^ j := Nat.mul_le_mul_left z₂ hpow
    have hq_le : q ≤ z₂ * 2 ^ (i + 1) - 1 := le_trans hqi.2.1 (min_le_left _ _)
    have hpos : 1 ≤ z₂ * 2 ^ (i + 1) := Nat.mul_pos hz₂ (by positivity)
    omega
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : z₂ * 2 ^ (j + 1) ≤ z₂ * 2 ^ i := Nat.mul_le_mul_left z₂ hpow
    have hq_le : q ≤ z₂ * 2 ^ (j + 1) - 1 := le_trans hqj.2.1 (min_le_left _ _)
    have hpos : 1 ≤ z₂ * 2 ^ (j + 1) := Nat.mul_pos hz₂ (by positivity)
    omega

lemma biUnion_primeDyadicBlock_eq {z₂ upper : ℕ} (hz₂ : 1 ≤ z₂) :
    (Finset.range (Nat.log 2 upper + 1)).biUnion (primeDyadicBlock z₂ upper) =
      (Finset.Icc z₂ upper).filter Nat.Prime := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_primeDyadicBlock_iff,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨i, _, hlo, hhi, hq⟩
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
    exact ⟨⟨le_trans (by nlinarith : z₂ ≤ z₂ * 2 ^ i) hlo,
      le_trans hhi (min_le_right _ _)⟩, hq⟩
  · rintro ⟨⟨hq_lo, hq_hi⟩, hq⟩
    set d := q / z₂
    have hd_pos : 1 ≤ d := (Nat.le_div_iff_mul_le hz₂).mpr (by omega)
    have hd_le : d ≤ upper := le_trans (Nat.div_le_self q z₂) hq_hi
    set i := Nat.log 2 d
    have hi_lt : i < Nat.log 2 upper + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right hd_le)
    have h2i_le : 2 ^ i ≤ d := Nat.pow_log_le_self 2 (by omega)
    have hd_lt : d < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
    have hlo : z₂ * 2 ^ i ≤ q := by
      have := (Nat.le_div_iff_mul_le hz₂).mp h2i_le
      linarith
    have hlt_hi : q < z₂ * 2 ^ (i + 1) := by
      have := (Nat.div_lt_iff_lt_mul hz₂).mp hd_lt
      linarith
    exact ⟨i, hi_lt, hlo, le_min (by omega) hq_hi, hq⟩

/-- Every prime in `primeDyadicBlock z₂ upper i` lies in `Icc M (2 * M)` for `M = z₂ * 2^i`. -/
lemma primeDyadicBlock_subset_Icc (z₂ upper i : ℕ) :
    primeDyadicBlock z₂ upper i ⊆ Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i)) := by
  intro q hq
  rcases mem_primeDyadicBlock_iff.mp hq with ⟨hlo, hhi, _⟩
  have h1 : q ≤ z₂ * 2 ^ (i + 1) - 1 := le_trans hhi (min_le_left _ _)
  have h2 : z₂ * 2 ^ (i + 1) = 2 * (z₂ * 2 ^ i) := by ring
  exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩

end DyadicPrimeBlocks

section RoughSetClassification

/-- Unique factorization of a product of two primes ordered by `q₁ <= r₁` and `q₂ <= r₂`. -/
lemma ordered_prime_mul_inj {q₁ r₁ q₂ r₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hr₁ : Nat.Prime r₁) (h1 : q₁ ≤ r₁)
    (hq₂ : Nat.Prime q₂) (hr₂ : Nat.Prime r₂) (h2 : q₂ ≤ r₂)
    (heq : q₁ * r₁ = q₂ * r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hd1 : q₁ ∣ q₂ * r₂ := ⟨r₁, heq.symm⟩
  have hd2 : q₂ ∣ q₁ * r₁ := ⟨r₂, heq⟩
  have hq_eq : q₁ = q₂ := by
    rcases hq₁.dvd_mul.mp hd1 with h12 | h1r
    · exact ((hq₂.dvd_iff_eq hq₁.ne_one).mp h12).symm
    · have hq1_eq_r2 : q₁ = r₂ := ((hr₂.dvd_iff_eq hq₁.ne_one).mp h1r).symm
      rcases hq₂.dvd_mul.mp hd2 with h21 | h2r
      · exact (hq₁.dvd_iff_eq hq₂.ne_one).mp h21
      · have hq2_eq_r1 : q₂ = r₁ := ((hr₁.dvd_iff_eq hq₂.ne_one).mp h2r).symm
        omega
  subst hq_eq
  exact ⟨rfl, mul_left_cancel₀ hq₁.ne_zero heq⟩

/-- When `p >= z₂` and `X < z₂^4`, every `m in roughSet (X / p) p` is either `1`, a prime
    `q in [p, X / p]`, or a product `q * r` of primes `p <= q <= r` with `q * r <= X / p`. -/
lemma roughSet_trichotomy_of_pow4_gt {X z₂ p m : ℕ}
    (_hz₂ : 2 ≤ z₂) (hpow4 : X < z₂ ^ 4) (hpz : z₂ ≤ p)
    (hm : m ∈ roughSet (X / p) p) :
    m = 1 ∨
    (m ∈ (Finset.Icc p (X / p)).filter Nat.Prime) ∨
    (∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ p ≤ q ∧ q ≤ r ∧ q * r ≤ X / p ∧ m = q * r) := by
  rcases mem_roughSet_iff.mp hm with ⟨hmIcc, hrough⟩
  rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hm_le⟩
  by_cases hm_eq1 : m = 1
  · exact Or.inl hm_eq1
  · right
    set q := m.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hm_eq1
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hp_le_q : p ≤ q := by
      by_contra hlt
      exact hrough q hq_prime (by omega) hq_dvd
    by_cases hmq : m = q
    · left
      rw [hmq] at hm_le ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_le_q, hm_le⟩, hq_prime⟩
    · right
      set r := m / q
      have hqr : q * r = m := Nat.mul_div_cancel' hq_dvd
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by rw [hr0, mul_zero] at hqr; omega)
      have hr_ne1 : r ≠ 1 := fun hr1 => by rw [hr1, mul_one] at hqr; exact hmq hqr.symm
      have hr_gt1 : 1 < r := by omega
      set r' := r.minFac
      have hr'_prime : Nat.Prime r' := Nat.minFac_prime hr_ne1
      have hr'_dvd : r' ∣ r := Nat.minFac_dvd r
      have hq_le_r' : q ≤ r' := Nat.minFac_le_of_dvd hr'_prime.two_le (dvd_trans hr'_dvd ⟨q, by linarith⟩)
      have hr_eq_r' : r = r' := by
        by_contra hne
        set s := r / r'
        have hrs : r' * s = r := Nat.mul_div_cancel' hr'_dvd
        have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun hs0 => by rw [hs0, mul_zero] at hrs; omega)
        have hs_ne1 : s ≠ 1 := fun hs1 => by rw [hs1, mul_one] at hrs; exact hne hrs.symm
        have hs_gt1 : 1 < s := by omega
        set s' := s.minFac
        have hs'_prime : Nat.Prime s' := Nat.minFac_prime hs_ne1
        have hs'_dvd : s' ∣ s := Nat.minFac_dvd s
        have hr'_le_s' : r' ≤ s' :=
          Nat.minFac_le_of_dvd hs'_prime.two_le (dvd_trans hs'_dvd ⟨r', by linarith⟩)
        have hs'_le_s : s' ≤ s := Nat.le_of_dvd hs_pos hs'_dvd
        have hz_p : z₂ ≤ p := hpz
        have hz_q : z₂ ≤ q := le_trans hpz hp_le_q
        have hz_r' : z₂ ≤ r' := le_trans hz_q hq_le_r'
        have hz_s : z₂ ≤ s := le_trans (le_trans hz_r' hr'_le_s') hs'_le_s
        have hmul4 : z₂ ^ 4 ≤ p * (q * (r' * s)) := by
          have h1 : z₂ * z₂ ≤ r' * s := Nat.mul_le_mul hz_r' hz_s
          have h2 : z₂ * (z₂ * z₂) ≤ q * (r' * s) := Nat.mul_le_mul hz_q h1
          have h3 : z₂ * (z₂ * (z₂ * z₂)) ≤ p * (q * (r' * s)) := Nat.mul_le_mul hz_p h2
          have h4 : z₂ ^ 4 = z₂ * (z₂ * (z₂ * z₂)) := by ring
          linarith
        have hpm_le_X : p * m ≤ X := by
          have := Nat.mul_le_of_le_div p m X hm_le
          linarith
        rw [hrs, hqr] at hmul4
        omega
      refine ⟨q, r, hq_prime, hr_eq_r' ▸ hr'_prime, hp_le_q, hr_eq_r' ▸ hq_le_r', ?_, hqr.symm⟩
      rwa [hqr]

/-- Exact sum decomposition of `sum_{m in roughSet (X/p) p} f(p * m)` into `m = 1`, prime `q`,
    and ordered semiprime `(q, r)` when `p >= z₂`, `X < z₂^4`, and `f p = 0`. -/
lemma sum_roughSet_eq_prime_add_semiprime {X z₂ p : ℕ} (f : ℕ → ℝ)
    (hz₂ : 2 ≤ z₂) (hpow4 : X < z₂ ^ 4) (hpz : z₂ ≤ p) (hpX : p ≤ X) (hfp : f p = 0) :
    ∑ m ∈ roughSet (X / p) p, f (p * m) =
      (∑ q ∈ (Finset.Icc p (X / p)).filter Nat.Prime, f (p * q)) +
      (∑ qr ∈ (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
          ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
            (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
        f (p * (qr.1 * qr.2))) := by
  set S1 := (Finset.Icc p (X / p)).filter Nat.Prime
  set Pairs := (S1 ×ˢ S1).filter (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p)
  set S2 := Pairs.image (fun qr => qr.1 * qr.2)
  have hp2 : 2 ≤ p := le_trans hz₂ hpz
  have h1_mem : 1 ∈ roughSet (X / p) p := by
    rw [mem_roughSet_iff]
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hpX (by omega)⟩,
      fun q hq _ hd => hq.not_dvd_one hd⟩
  have hS1_sub : S1 ⊆ roughSet (X / p) p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hq_prime⟩
    rcases Finset.mem_Icc.mp hqIcc with ⟨hpq, hq_le⟩
    rw [mem_roughSet_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨hq_prime.pos, hq_le⟩, fun r hr hrp hrd => ?_⟩
    have := (hq_prime.dvd_iff_eq hr.ne_one).mp hrd
    omega
  have hS2_sub : S2 ⊆ roughSet (X / p) p := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨q, r⟩, hqr_mem, rfl⟩
    rcases Finset.mem_filter.mp hqr_mem with ⟨hprod, hqr_le, hmul_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hq_mem, hr_mem⟩
    rcases Finset.mem_filter.mp hq_mem with ⟨hqIcc, hq_prime⟩
    rcases Finset.mem_filter.mp hr_mem with ⟨hrIcc, hr_prime⟩
    have hpq : p ≤ q := (Finset.mem_Icc.mp hqIcc).1
    have hpr : p ≤ r := (Finset.mem_Icc.mp hrIcc).1
    rw [mem_roughSet_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq_prime.pos hr_prime.pos, hmul_le⟩,
      fun t ht htp htd => ?_⟩
    rcases ht.dvd_mul.mp htd with h1 | h2
    · have := (hq_prime.dvd_iff_eq ht.ne_one).mp h1; omega
    · have := (hr_prime.dvd_iff_eq ht.ne_one).mp h2; omega
  have hdisj_1_S1 : Disjoint ({1} : Finset ℕ) S1 := by
    rw [Finset.disjoint_singleton_left]
    intro h1S1
    exact (Finset.mem_filter.mp h1S1).2.ne_one rfl
  have hdisj_1_S2 : Disjoint ({1} : Finset ℕ) S2 := by
    rw [Finset.disjoint_singleton_left]
    intro h1S2
    rcases Finset.mem_image.mp h1S2 with ⟨⟨q, r⟩, hqr_mem, heq⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hqr_mem).1 with ⟨hq_mem, hr_mem⟩
    have hq2 := (Finset.mem_filter.mp hq_mem).2.two_le
    have hr2 := (Finset.mem_filter.mp hr_mem).2.two_le
    nlinarith
  have hdisj_S1_S2 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hm_prime : Nat.Prime m := (Finset.mem_filter.mp hm1).2
    rcases Finset.mem_image.mp hm2 with ⟨⟨q, r⟩, hqr_mem, heq⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hqr_mem).1 with ⟨hq_mem, hr_mem⟩
    have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq_mem).2
    have hr_prime : Nat.Prime r := (Finset.mem_filter.mp hr_mem).2
    have hqd : q ∣ m := ⟨r, heq.symm⟩
    have hqm : m = q := (hm_prime.dvd_iff_eq hq_prime.ne_one).mp hqd
    rw [← hqm] at heq
    have hr1 : r = 1 := mul_left_cancel₀ hm_prime.ne_zero (by linarith : m * r = m * 1)
    exact hr_prime.ne_one hr1
  have hunion : roughSet (X / p) p = ({1} ∪ S1) ∪ S2 := by
    ext m
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hm
      rcases roughSet_trichotomy_of_pow4_gt hz₂ hpow4 hpz hm with rfl | hm1 | ⟨q, r, hqp, hrp, hpq, hqr, hmul, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hm1)
      · right
        rw [Finset.mem_image]
        have hq_le : q ≤ X / p := le_trans (by nlinarith [hrp.pos] : q ≤ q * r) hmul
        have hr_le : r ≤ X / p := le_trans (by nlinarith [hqp.pos] : r ≤ q * r) hmul
        exact ⟨(q, r), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpq, hq_le⟩, hqp⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hpq hqr, hr_le⟩, hrp⟩⟩,
           hqr, hmul⟩, rfl⟩
    · rintro ((rfl | hm1) | hm2)
      · exact h1_mem
      · exact hS1_sub hm1
      · exact hS2_sub hm2
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_1_S2, hdisj_S1_S2⟩),
      Finset.sum_union hdisj_1_S1, Finset.sum_singleton, mul_one, hfp, zero_add]
  congr 1
  rw [Finset.sum_image]
  intro x hx y hy hxy
  rcases Finset.mem_filter.mp hx with ⟨hx_prod, hx_le, _⟩
  rcases Finset.mem_filter.mp hy with ⟨hy_prod, hy_le, _⟩
  rcases Finset.mem_product.mp hx_prod with ⟨hx1, hx2⟩
  rcases Finset.mem_product.mp hy_prod with ⟨hy1, hy2⟩
  have h := ordered_prime_mul_inj
    (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2 hx_le
    (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2 hy_le hxy
  exact Prod.ext h.1 h.2

end RoughSetClassification

section BilinearBlockAdapter

/-- Direct adapter wrapping a single dyadic Type II estimate for `A ⊆ Icc M (2*M)` of primes
    and any target set `R : Finset ℕ` (`β = 1_R`). -/
lemma dyadic_prime_block_typeII_le {X z₀ H M : ℕ} {E : ℝ}
    (hM_pos : 1 ≤ M)
    (hdyad : ∀ (α β : ℕ → ℝ),
      (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
      (∀ n ∈ Finset.Icc 2 X,
        ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
          100 * (Nat.log 2 X + 1) ^ 2) →
      (∀ n ∈ Finset.Icc 2 X,
        ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
          400 * (Nat.log 2 X + 1) ^ 2) →
      |∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * harmanDiff X z₀ H (m * r) else 0| ≤ E)
    (A R : Finset ℕ) (hA_sub : A ⊆ Finset.Icc M (2 * M))
    (hA_prime : ∀ p ∈ A, Nat.Prime p) (hR_pos : ∀ r ∈ R, 2 ≤ r) :
    |∑ p ∈ A, ∑ r ∈ R, if p * r ≤ X then harmanDiff X z₀ H (p * r) else 0| ≤ E := by
  set α : ℕ → ℝ := fun m => if m ∈ A then 1 else 0
  set β : ℕ → ℝ := fun r => if r ∈ R then 1 else 0
  have hα_le : ∀ m, |α m| ≤ 1 := by
    intro m; simp only [α]; split_ifs <;> norm_num
  have hβ_le : ∀ r, |β r| ≤ 1 := by
    intro r; simp only [β]; split_ifs <;> norm_num
  have hα_prime : ∀ m, α m ≠ 0 → Nat.Prime m := by
    intro m hm
    simp only [α, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hm
    exact hA_prime m hm
  have hbound := hdyad α β hα_le hβ_le
    (prime_support_div_mult_bound hα_prime)
    (prime_support_gauss_mult_bound hα_prime)
  suffices heq :
      (∑ p ∈ A, ∑ r ∈ R, if p * r ≤ X then harmanDiff X z₀ H (p * r) else 0) =
      (∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * harmanDiff X z₀ H (m * r) else 0) by
    rwa [heq]
  have router :
      (∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * harmanDiff X z₀ H (m * r) else 0) =
      ∑ p ∈ A, ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ p * r ∧ p * r ≤ X then β r * harmanDiff X z₀ H (p * r) else 0 := by
    rw [← Finset.sum_subset hA_sub]
    · apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro r _
      simp [α, hp]
    · intro m _ hm_not
      apply Finset.sum_eq_zero
      intro r _
      simp [α, hm_not]
  rw [router]
  apply Finset.sum_congr rfl
  intro p hp
  have hp2 : 2 ≤ p := (hA_prime p hp).two_le
  have hpM : M ≤ p := (Finset.mem_Icc.mp (hA_sub hp)).1
  set R' := R.filter (fun r => p * r ≤ X)
  have hR'_sub_Icc : R' ⊆ Finset.Icc 1 (X / M) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrR, hpr_le⟩
    have hr2 : 2 ≤ r := hR_pos r hrR
    have hMr_le : M * r ≤ X := le_trans (Nat.mul_le_mul_right r hpM) hpr_le
    exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)⟩
  have hlhs : (∑ r ∈ R, if p * r ≤ X then harmanDiff X z₀ H (p * r) else 0) =
      ∑ r ∈ R', harmanDiff X z₀ H (p * r) := by
    rw [← Finset.sum_filter]
  have hrhs : (∑ r ∈ Finset.Icc 1 (X / M),
      if 2 ≤ p * r ∧ p * r ≤ X then β r * harmanDiff X z₀ H (p * r) else 0) =
      ∑ r ∈ R', harmanDiff X z₀ H (p * r) := by
    rw [← Finset.sum_subset hR'_sub_Icc]
    · apply Finset.sum_congr rfl
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hpr_le⟩
      have h2pr : 2 ≤ p * r := by
        have hr2 := hR_pos r hrR
        nlinarith
      simp [β, hrR, hpr_le, h2pr]
    · intro r _ hr_not
      by_cases hrR : r ∈ R
      · have hnot_le : ¬ p * r ≤ X := fun h => hr_not (Finset.mem_filter.mpr ⟨hrR, h⟩)
        simp [hnot_le]
      · simp [β, hrR]
  rw [hlhs, hrhs]

/-- Helper wrapping `dyadic_prime_block_typeII_le` over an injective product set `Pairs`. -/
lemma dyadic_prime_block_pairImage_le {X z₀ H M : ℕ} {E : ℝ}
    (hM_pos : 1 ≤ M)
    (hdyad : ∀ (α β : ℕ → ℝ),
      (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
      (∀ n ∈ Finset.Icc 2 X,
        ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
          100 * (Nat.log 2 X + 1) ^ 2) →
      (∀ n ∈ Finset.Icc 2 X,
        ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
          400 * (Nat.log 2 X + 1) ^ 2) →
      |∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * harmanDiff X z₀ H (m * r) else 0| ≤ E)
    (A : Finset ℕ) (Pairs : Finset (ℕ × ℕ))
    (hA_sub : A ⊆ Finset.Icc M (2 * M))
    (hA_prime : ∀ p ∈ A, Nat.Prime p)
    (hPairs_prime : ∀ qr ∈ Pairs, Nat.Prime qr.1 ∧ Nat.Prime qr.2 ∧ qr.1 ≤ qr.2) :
    |∑ p ∈ A, ∑ qr ∈ Pairs,
      if p * (qr.1 * qr.2) ≤ X then harmanDiff X z₀ H (p * (qr.1 * qr.2)) else 0| ≤ E := by
  set R := Pairs.image (fun qr => qr.1 * qr.2)
  have hinj : Set.InjOn (fun qr : ℕ × ℕ => qr.1 * qr.2) (Pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    rcases hPairs_prime x hx with ⟨hx1, hx2, hxle⟩
    rcases hPairs_prime y hy with ⟨hy1, hy2, hyle⟩
    have h := ordered_prime_mul_inj hx1 hx2 hxle hy1 hy2 hyle hxy
    exact Prod.ext h.1 h.2
  have hR_pos : ∀ m ∈ R, 2 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨qr, hqr, rfl⟩
    rcases hPairs_prime qr hqr with ⟨hq1, hq2, _⟩
    have := hq1.two_le
    have := hq2.two_le
    nlinarith
  have heq :
      (∑ p ∈ A, ∑ qr ∈ Pairs,
        if p * (qr.1 * qr.2) ≤ X then harmanDiff X z₀ H (p * (qr.1 * qr.2)) else 0) =
      (∑ p ∈ A, ∑ m ∈ R, if p * m ≤ X then harmanDiff X z₀ H (p * m) else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    exact (Finset.sum_image
      (f := fun m => if p * m ≤ X then harmanDiff X z₀ H (p * m) else 0) hinj).symm
  rw [heq]
  exact dyadic_prime_block_typeII_le hM_pos hdyad A R hA_sub hA_prime hR_pos

/-- Square-divisor diagonal bound for any `p`-indexed sum of `harmanDiff(p * (p * t))`. -/
lemma sum_sq_prime_diag_le {X z₀ H : ℕ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (A : Finset ℕ) (T : ℕ → Finset ℕ)
    (hA_prime : ∀ p ∈ A, Nat.Prime p ∧ boxP2 X < p ∧ 2 * boxK X < p ^ 2)
    (hT_pos : ∀ p ∈ A, ∀ t ∈ T p, 1 ≤ t) :
    |∑ p ∈ A, ∑ t ∈ T p,
      if p * (p * t) ≤ X then harmanDiff X z₀ H (p * (p * t)) else 0| ≤
    2 * (A.card : ℝ) * (boxP2 X : ℝ) := by
  calc |∑ p ∈ A, ∑ t ∈ T p,
          if p * (p * t) ≤ X then harmanDiff X z₀ H (p * (p * t)) else 0|
      ≤ ∑ p ∈ A, |∑ t ∈ T p,
          if p * (p * t) ≤ X then harmanDiff X z₀ H (p * (p * t)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ A, 2 * (boxP2 X : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rcases hA_prime p hp with ⟨hpp, hp_gt_P2, hp_sq_gt⟩
        set T' := (T p).filter (fun t => p * (p * t) ≤ X)
        have hrew :
            (∑ t ∈ T p, if p * (p * t) ≤ X then harmanDiff X z₀ H (p * (p * t)) else 0) =
            ∑ t ∈ T', harmanDiff X z₀ H (p * (p * t)) := by
          rw [← Finset.sum_filter]
        rw [hrew]
        have hinj : Set.InjOn (fun t : ℕ => p * (p * t)) (T' : Set ℕ) := by
          intro t₁ _ t₂ _ heq
          exact mul_left_cancel₀ hpp.ne_zero (mul_left_cancel₀ hpp.ne_zero heq)
        have hsub : T'.image (fun t => p * (p * t)) ⊆
            (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
          rcases Finset.mem_filter.mp ht with ⟨htT, hle⟩
          have ht1 : 1 ≤ t := hT_pos p hp t htT
          have hp2 : 2 ≤ p := hpp.two_le
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩, ⟨t, by ring⟩⟩
        calc |∑ t ∈ T', harmanDiff X z₀ H (p * (p * t))|
            ≤ ∑ t ∈ T', |harmanDiff X z₀ H (p * (p * t))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ n ∈ T'.image (fun t => p * (p * t)), |harmanDiff X z₀ H n| :=
              (Finset.sum_image (f := fun n => |harmanDiff X z₀ H n|) hinj).symm
          _ ≤ ∑ n ∈ T'.image (fun t => p * (p * t)),
                ((boxPrimeCount X n : ℝ) + boxRoughSeqPiecewise X z₀ H n) :=
              Finset.sum_le_sum (fun n _ => abs_harmanDiff_le_add X z₀ H n)
          _ ≤ ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n),
                ((boxPrimeCount X n : ℝ) + boxRoughSeqPiecewise X z₀ H n) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
                have hB := boxRoughSeqPiecewise_nonneg X z₀ H n
                positivity)
          _ ≤ 2 * (boxP2 X : ℝ) := sum_box_sq_prime_dvd_le hX hz hH hpp hp_gt_P2 hp_sq_gt
    _ = 2 * (A.card : ℝ) * (boxP2 X : ℝ) := by simp; ring

/-- Symmetry identity on a finite set `A` for symmetric `F p q = F q p`:
    `2 * sum_{p in A} sum_{q in A, p <= q} F p q = sum_{p in A} sum_{q in A} F p q + sum_{p in A} F p p`. -/
lemma two_mul_sum_ordered_pairs_eq {A : Finset ℕ} (F : ℕ → ℕ → ℝ)
    (hsym : ∀ p q, F p q = F q p) :
    2 * (∑ p ∈ A, ∑ q ∈ A.filter (fun q => p ≤ q), F p q) =
      (∑ p ∈ A, ∑ q ∈ A, F p q) + (∑ p ∈ A, F p p) := by
  have hsplit_all :
      (∑ p ∈ A, ∑ q ∈ A, F p q) =
        (∑ p ∈ A, ∑ q ∈ A.filter (fun q => p < q), F p q) +
        (∑ p ∈ A, ∑ q ∈ A.filter (fun q => q < p), F p q) +
        (∑ p ∈ A, F p p) := by
    have hper : ∀ p ∈ A,
        ∑ q ∈ A, F p q =
          (∑ q ∈ A.filter (fun q => p < q), F p q) +
          (∑ q ∈ A.filter (fun q => q < p), F p q) + F p p := by
      intro p hp
      have hd1 : Disjoint (A.filter (fun q => p < q)) (A.filter (fun q => q < p)) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hd2 : Disjoint ((A.filter (fun q => p < q)) ∪ (A.filter (fun q => q < p))) {p} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        omega
      have hu : A = ((A.filter (fun q => p < q)) ∪ (A.filter (fun q => q < p))) ∪ {p} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hq
          rcases lt_trichotomy p q with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hq, hlt⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hq, hgt⟩)
        · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | rfl) <;> assumption
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap :
      (∑ p ∈ A, ∑ q ∈ A.filter (fun q => q < p), F p q) =
      (∑ p ∈ A, ∑ q ∈ A.filter (fun q => p < q), F p q) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [hsym q p]
  have hsplit_le :
      (∑ p ∈ A, ∑ q ∈ A.filter (fun q => p ≤ q), F p q) =
      (∑ p ∈ A, ∑ q ∈ A.filter (fun q => p < q), F p q) + (∑ p ∈ A, F p p) := by
    have hper : ∀ p ∈ A,
        ∑ q ∈ A.filter (fun q => p ≤ q), F p q =
          (∑ q ∈ A.filter (fun q => p < q), F p q) + F p p := by
      intro p hp
      have hd : Disjoint (A.filter (fun q => p < q)) {p} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
      have hu : A.filter (fun q => p ≤ q) = (A.filter (fun q => p < q)) ∪ {p} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, hpq⟩
          rcases lt_or_eq_of_le hpq with hlt | rfl
          · exact Or.inl ⟨hq, hlt⟩
          · exact Or.inr rfl
        · rintro (⟨hq, hlt⟩ | rfl)
          · exact ⟨hq, hlt.le⟩
          · exact ⟨hp, le_rfl⟩
      rw [hu, Finset.sum_union hd, Finset.sum_singleton]
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib]
  linarith

/-- Three-fold symmetry on a finite set `A` for fully symmetric `G p q r`:
    `sum_{p in A} sum_{(q, r) in A x A, q < r} G p q r` equals `3` times the strictly ordered
    sum `p < q < r` plus the two boundary diagonals `p = q < r` and `q < r = p`. -/
lemma three_mul_sum_strict_triples_eq {A : Finset ℕ} (G : ℕ → ℕ → ℕ → ℝ)
    (hsym12 : ∀ p q r, G p q r = G q p r)
    (hsym23 : ∀ p q r, G p q r = G p r q) :
    (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => qr.1 < qr.2), G p qr.1 qr.2) =
      3 * (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => p < qr.1 ∧ qr.1 < qr.2), G p qr.1 qr.2) +
      (∑ p ∈ A, ∑ r ∈ A.filter (fun r => p < r), G p p r) +
      (∑ p ∈ A, ∑ q ∈ A.filter (fun q => q < p), G p q p) := by
  set T_strict := ∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => p < qr.1 ∧ qr.1 < qr.2), G p qr.1 qr.2
  have hlhs :
      (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => qr.1 < qr.2), G p qr.1 qr.2) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r then G p q r else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_filter, Finset.sum_product]
  have hstrict :
      T_strict = ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p < q ∧ q < r then G p q r else 0 := by
    dsimp [T_strict]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_filter, Finset.sum_product]
  have hmid :
      (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < p ∧ p < r then G p q r else 0) = T_strict := by
    rw [hstrict, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro r _
    rw [hsym12 p q r]
  have hlast :
      (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r ∧ r < p then G p q r else 0) = T_strict := by
    rw [hstrict]
    calc (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r ∧ r < p then G p q r else 0)
        = ∑ q ∈ A, ∑ p ∈ A, ∑ r ∈ A, if q < r ∧ r < p then G p q r else 0 := Finset.sum_comm
      _ = ∑ q ∈ A, ∑ r ∈ A, ∑ p ∈ A, if q < r ∧ r < p then G p q r else 0 := by
          apply Finset.sum_congr rfl; intro q _; exact Finset.sum_comm
      _ = ∑ q ∈ A, ∑ r ∈ A, ∑ p ∈ A, if q < r ∧ r < p then G q r p else 0 := by
          apply Finset.sum_congr rfl; intro q _
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro p _
          have h1 : G p q r = G q p r := hsym12 p q r
          have h2 : G q p r = G q r p := hsym23 q p r
          rw [h1, h2]
  have hd1 :
      (∑ p ∈ A, ∑ r ∈ A.filter (fun r => p < r), G p p r) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p = q ∧ q < r then G p q r else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_filter]
    symm
    rw [Finset.sum_eq_single p]
    · apply Finset.sum_congr rfl; intro r _; simp
    · intro q _ hqp; apply Finset.sum_eq_zero; intro r _; simp [Ne.symm hqp]
    · intro hp_not; exact absurd hp hp_not
  have hd2 :
      (∑ p ∈ A, ∑ q ∈ A.filter (fun q => q < p), G p q p) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r ∧ p = r then G p q r else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_filter]
    symm
    rw [Finset.sum_comm, Finset.sum_eq_single p]
    · apply Finset.sum_congr rfl; intro q _; simp
    · intro r _ hrp; apply Finset.sum_eq_zero; intro q _; simp [Ne.symm hrp]
    · intro hp_not; exact absurd hp hp_not
  have hpointwise : ∀ p q r : ℕ,
      (if q < r then G p q r else 0) =
        (if p < q ∧ q < r then G p q r else 0) +
        (if q < p ∧ p < r then G p q r else 0) +
        (if q < r ∧ r < p then G p q r else 0) +
        (if p = q ∧ q < r then G p q r else 0) +
        (if q < r ∧ p = r then G p q r else 0) := by
    intro p q r
    have it_t : ∀ (P : Prop) [Decidable P] (a : ℝ), P → (if P then a else 0) = a := by
      intro P _ a hP; split_ifs; rfl
    have it_f : ∀ (P : Prop) [Decidable P] (a : ℝ), ¬ P → (if P then a else 0) = 0 := by
      intro P _ a _; split_ifs; rfl
    by_cases hqr : q < r
    · rw [it_t _ _ hqr]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · rw [it_t (p < q ∧ q < r) _ ⟨hpq, hqr⟩, it_f (q < p ∧ p < r) _ (by omega),
            it_f (q < r ∧ r < p) _ (by omega), it_f (p = q ∧ q < r) _ (by omega),
            it_f (q < r ∧ p = r) _ (by omega)]; ring
      · rw [it_f (p < p ∧ p < r) _ (by omega), it_f (p < r ∧ r < p) _ (by omega),
            it_t (p = p ∧ p < r) _ ⟨rfl, hqr⟩, it_f (p < r ∧ p = r) _ (by omega)]; ring
      · rcases lt_trichotomy p r with hpr | rfl | hrp
        · rw [it_f (p < q ∧ q < r) _ (by omega), it_t (q < p ∧ p < r) _ ⟨hqp, hpr⟩,
              it_f (q < r ∧ r < p) _ (by omega), it_f (p = q ∧ q < r) _ (by omega),
              it_f (q < r ∧ p = r) _ (by omega)]; ring
        · rw [it_f (p < q ∧ q < p) _ (by omega), it_f (q < p ∧ p < p) _ (by omega),
              it_f (p = q ∧ q < p) _ (by omega), it_t (q < p ∧ p = p) _ ⟨hqr, rfl⟩]; ring
        · rw [it_f (p < q ∧ q < r) _ (by omega), it_f (q < p ∧ p < r) _ (by omega),
              it_t (q < r ∧ r < p) _ ⟨hqr, hrp⟩, it_f (p = q ∧ q < r) _ (by omega),
              it_f (q < r ∧ p = r) _ (by omega)]; ring
    · rw [it_f (q < r) _ hqr, it_f (p < q ∧ q < r) _ (by omega),
          it_f (q < p ∧ p < r) _ (by omega), it_f (q < r ∧ r < p) _ (by omega),
          it_f (p = q ∧ q < r) _ (by omega), it_f (q < r ∧ p = r) _ (by omega)]; ring
  have hsum5 :
      (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r then G p q r else 0) =
        (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p < q ∧ q < r then G p q r else 0) +
        (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < p ∧ p < r then G p q r else 0) +
        (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r ∧ r < p then G p q r else 0) +
        (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p = q ∧ q < r then G p q r else 0) +
        (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if q < r ∧ p = r then G p q r else 0) := by
    simp_rw [hpointwise, Finset.sum_add_distrib]
  rw [hlhs, hsum5, ← hstrict, hmid, hlast, ← hd1, ← hd2]
  ring

/-- Decomposition of non-strict triples `p <= q <= r` in `A` into strict triples `p < q < r`
    and the three square-divisor diagonals. -/
lemma sum_le_triples_eq_strict_add_diag {A : Finset ℕ} (G : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2), G p qr.1 qr.2) =
      (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => p < qr.1 ∧ qr.1 < qr.2), G p qr.1 qr.2) +
      (∑ p ∈ A, ∑ r ∈ A.filter (fun r => p < r), G p p r) +
      (∑ q ∈ A, ∑ p ∈ A.filter (fun p => p < q), G p q q) +
      (∑ p ∈ A, G p p p) := by
  have hlhs :
      (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2), G p qr.1 qr.2) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p ≤ q ∧ q ≤ r then G p q r else 0 := by
    apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter, Finset.sum_product]
  have hs :
      (∑ p ∈ A, ∑ qr ∈ (A ×ˢ A).filter (fun qr => p < qr.1 ∧ qr.1 < qr.2), G p qr.1 qr.2) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p < q ∧ q < r then G p q r else 0 := by
    apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter, Finset.sum_product]
  have hd1 :
      (∑ p ∈ A, ∑ r ∈ A.filter (fun r => p < r), G p p r) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p = q ∧ q < r then G p q r else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_filter]; symm; rw [Finset.sum_eq_single p]
    · apply Finset.sum_congr rfl; intro r _; simp
    · intro q _ hqp; apply Finset.sum_eq_zero; intro r _; simp [Ne.symm hqp]
    · intro hp_not; exact absurd hp hp_not
  have hd2 :
      (∑ q ∈ A, ∑ p ∈ A.filter (fun p => p < q), G p q q) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p < q ∧ q = r then G p q r else 0 := by
    calc (∑ q ∈ A, ∑ p ∈ A.filter (fun p => p < q), G p q q)
        = ∑ q ∈ A, ∑ p ∈ A, if p < q then G p q q else 0 := by
          apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_filter]
      _ = ∑ p ∈ A, ∑ q ∈ A, if p < q then G p q q else 0 := Finset.sum_comm
      _ = ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p < q ∧ q = r then G p q r else 0 := by
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q hq
          symm; rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hrq; simp [Ne.symm hrq]
          · intro hq_not; exact absurd hq hq_not
  have hd3 :
      (∑ p ∈ A, G p p p) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, if p = q ∧ q = r then G p q r else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    symm; rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Ne.symm hrp]
      · intro hp_not; exact absurd hp hp_not
    · intro q _ hqp; apply Finset.sum_eq_zero; intro r _; simp [Ne.symm hqp]
    · intro hp_not; exact absurd hp hp_not
  have hpt : ∀ p q r : ℕ,
      (if p ≤ q ∧ q ≤ r then G p q r else 0) =
        (if p < q ∧ q < r then G p q r else 0) +
        (if p = q ∧ q < r then G p q r else 0) +
        (if p < q ∧ q = r then G p q r else 0) +
        (if p = q ∧ q = r then G p q r else 0) := by
    intro p q r
    have it_t : ∀ (P : Prop) [Decidable P] (a : ℝ), P → (if P then a else 0) = a := by
      intro P _ a hP; split_ifs; rfl
    have it_f : ∀ (P : Prop) [Decidable P] (a : ℝ), ¬ P → (if P then a else 0) = 0 := by
      intro P _ a _; split_ifs; rfl
    by_cases h0 : p ≤ q ∧ q ≤ r
    · rw [it_t (p ≤ q ∧ q ≤ r) _ h0]
      rcases h0 with ⟨hpq, hqr⟩
      rcases lt_or_eq_of_le hpq with hpq_lt | rfl <;>
        rcases lt_or_eq_of_le hqr with hqr_lt | rfl
      · rw [it_t (p < q ∧ q < r) _ ⟨hpq_lt, hqr_lt⟩, it_f (p = q ∧ q < r) _ (by omega),
            it_f (p < q ∧ q = r) _ (by omega), it_f (p = q ∧ q = r) _ (by omega)]; ring
      · rw [it_f (p < q ∧ q < q) _ (by omega), it_f (p = q ∧ q < q) _ (by omega),
            it_t (p < q ∧ q = q) _ ⟨hpq_lt, rfl⟩, it_f (p = q ∧ q = q) _ (by omega)]; ring
      · rw [it_f (p < p ∧ p < r) _ (by omega), it_t (p = p ∧ p < r) _ ⟨rfl, hqr_lt⟩,
            it_f (p < p ∧ p = r) _ (by omega), it_f (p = p ∧ p = r) _ (by omega)]; ring
      · rw [it_f (p < p ∧ p < p) _ (by omega), it_f (p = p ∧ p < p) _ (by omega),
            it_f (p < p ∧ p = p) _ (by omega), it_t (p = p ∧ p = p) _ ⟨rfl, rfl⟩]; ring
    · rw [it_f (p ≤ q ∧ q ≤ r) _ h0, it_f (p < q ∧ q < r) _ (by omega),
          it_f (p = q ∧ q < r) _ (by omega), it_f (p < q ∧ q = r) _ (by omega),
          it_f (p = q ∧ q = r) _ (by omega)]; ring
  rw [hlhs, hs, hd1, hd2, hd3]
  simp_rw [hpt, Finset.sum_add_distrib]

end BilinearBlockAdapter

section Term2MainBlockBounds

/-- Pair contribution (`m = q` prime) for a single dyadic pair `(i, j)` of blocks:
    bounded by `2 * E + 2 * A_i.card * boxP2 X`. -/
lemma term2_pair_block_bound {X z₀ H z₂ z_strip i j : ℕ} {E : ℝ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hz₂ : 2 ≤ z₂) (hz_strip_le_X : z_strip ≤ X) (hE_nn : 0 ≤ E)
    (hdyad : (primeDyadicBlock z₂ (z_strip - 1) i).Nonempty →
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
        (∀ n ∈ Finset.Icc 2 X,
          ((Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i))).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
            100 * (Nat.log 2 X + 1) ^ 2) →
        (∀ n ∈ Finset.Icc 2 X,
          ((primaryPrimitiveSet (z₂ * 2 ^ i)).filter
            (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
            400 * (Nat.log 2 X + 1) ^ 2) →
        |∑ m ∈ Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i)),
          ∑ r ∈ Finset.Icc 1 (X / (z₂ * 2 ^ i)),
            if 2 ≤ m * r ∧ m * r ≤ X then
              α m * β r * harmanDiff X z₀ H (m * r)
            else 0| ≤ E) :
    |∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
      ∑ q ∈ (primeDyadicBlock z₂ X j).filter (fun q => p ≤ q ∧ q ≤ X / p),
        harmanDiff X z₀ H (p * q)| ≤
      2 * E + 2 * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ) * (boxP2 X : ℝ) := by
  set A_i := primeDyadicBlock z₂ (z_strip - 1) i
  set B_j := primeDyadicBlock z₂ X j
  have hP2_nn : (0 : ℝ) ≤ (boxP2 X : ℝ) := Nat.cast_nonneg _
  rcases A_i.eq_empty_or_nonempty with hA_empty | hA_ne
  · simp [hA_empty]; positivity
  have hM_pos : 1 ≤ z₂ * 2 ^ i := Nat.mul_pos (by omega) (by positivity)
  have hA_sub := primeDyadicBlock_subset_Icc z₂ (z_strip - 1) i
  have hA_prime : ∀ p ∈ A_i, Nat.Prime p := fun p hp => (mem_primeDyadicBlock_iff.mp hp).2.2
  have hB_pos : ∀ q ∈ B_j, 2 ≤ q := fun q hq => (mem_primeDyadicBlock_iff.mp hq).2.2.two_le
  have hA_card_nn : (0 : ℝ) ≤ (A_i.card : ℝ) := Nat.cast_nonneg _
  have hiff_le : ∀ p ∈ A_i, ∀ q : ℕ, (q ≤ X / p ↔ p * q ≤ X) := by
    intro p hp q
    rw [Nat.le_div_iff_mul_le (hA_prime p hp).pos, mul_comm]
  have hrew :
      (∑ p ∈ A_i, ∑ q ∈ B_j.filter (fun q => p ≤ q ∧ q ≤ X / p), harmanDiff X z₀ H (p * q)) =
      (∑ p ∈ A_i, ∑ q ∈ B_j.filter (fun q => p ≤ q),
        if p * q ≤ X then harmanDiff X z₀ H (p * q) else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    have hq_iff := hiff_le p hp q
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hrew]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hzero :
        (∑ p ∈ A_i, ∑ q ∈ B_j.filter (fun q => p ≤ q),
          if p * q ≤ X then harmanDiff X z₀ H (p * q) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      apply Finset.sum_eq_zero; intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqB, hpq⟩
      have hp_lo := (mem_primeDyadicBlock_iff.mp hp).1
      have hq_hi := le_trans (mem_primeDyadicBlock_iff.mp hqB).2.1 (min_le_left _ _)
      have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : z₂ * 2 ^ (j + 1) ≤ z₂ * 2 ^ i := Nat.mul_le_mul_left z₂ hpow
      have hpos : 1 ≤ z₂ * 2 ^ (j + 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    rw [hzero, abs_zero]; positivity
  · have hA_sub_B : A_i ⊆ B_j := by
      intro q hq
      rcases mem_primeDyadicBlock_iff.mp hq with ⟨hlo, hhi, hqp⟩
      rw [mem_primeDyadicBlock_iff]
      have h1 : q ≤ z_strip - 1 := le_trans hhi (min_le_right _ _)
      exact ⟨hlo, le_min (le_trans hhi (min_le_left _ _)) (by omega), hqp⟩
    set C := B_j \ A_i
    have hC_gt : ∀ p ∈ A_i, ∀ q ∈ C, p ≤ q := by
      intro p hp q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqB, hq_notA⟩
      rcases mem_primeDyadicBlock_iff.mp hqB with ⟨hq_lo, hq_hi, hqp⟩
      by_cases hqz : q ≤ z_strip - 1
      · exfalso; apply hq_notA
        rw [mem_primeDyadicBlock_iff]
        exact ⟨hq_lo, le_min (le_trans hq_hi (min_le_left _ _)) hqz, hqp⟩
      · have hp_hi := le_trans (mem_primeDyadicBlock_iff.mp hp).2.1 (min_le_right _ _)
        omega
    have hpart : ∀ p ∈ A_i,
        B_j.filter (fun q => p ≤ q) = (A_i.filter (fun q => p ≤ q)) ∪ C := by
      intro p hp
      ext q
      simp only [C, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hqB, hpq⟩
        by_cases hqA : q ∈ A_i
        · exact Or.inl ⟨hqA, hpq⟩
        · exact Or.inr ⟨hqB, hqA⟩
      · rintro (⟨hqA, hpq⟩ | ⟨hqB, hqnotA⟩)
        · exact ⟨hA_sub_B hqA, hpq⟩
        · exact ⟨hqB, hC_gt p hp q (Finset.mem_sdiff.mpr ⟨hqB, hqnotA⟩)⟩
    have hdisj : ∀ p ∈ A_i, Disjoint (A_i.filter (fun q => p ≤ q)) C := by
      intro p _
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h1).1
    set F : ℕ → ℕ → ℝ := fun p q => if p * q ≤ X then harmanDiff X z₀ H (p * q) else 0
    have hsplit :
        (∑ p ∈ A_i, ∑ q ∈ B_j.filter (fun q => p ≤ q), F p q) =
        (∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q) +
        (∑ p ∈ A_i, ∑ q ∈ C, F p q) := by
      have h1 : ∀ p ∈ A_i,
          ∑ q ∈ B_j.filter (fun q => p ≤ q), F p q =
          (∑ q ∈ A_i.filter (fun q => p ≤ q), F p q) + (∑ q ∈ C, F p q) := by
        intro p hp
        rw [hpart p hp, Finset.sum_union (hdisj p hp)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    change |∑ p ∈ A_i, ∑ q ∈ B_j.filter (fun q => p ≤ q), F p q| ≤ _
    rw [hsplit]
    have hC_pos : ∀ q ∈ C, 2 ≤ q := fun q hq => hB_pos q (Finset.mem_sdiff.mp hq).1
    have hC_bd : |∑ p ∈ A_i, ∑ q ∈ C, F p q| ≤ E :=
      dyadic_prime_block_typeII_le hM_pos (hdyad hA_ne) A_i C hA_sub hA_prime hC_pos
    have hA_pos : ∀ p ∈ A_i, 2 ≤ p := fun p hp => (hA_prime p hp).two_le
    have hA_full : |∑ p ∈ A_i, ∑ q ∈ A_i, F p q| ≤ E :=
      dyadic_prime_block_typeII_le hM_pos (hdyad hA_ne) A_i A_i hA_sub hA_prime hA_pos
    have hA_diag : |∑ p ∈ A_i, F p p| ≤ 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
      calc |∑ p ∈ A_i, F p p|
          ≤ ∑ p ∈ A_i, |F p p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ A_i, 2 * (boxP2 X : ℝ) := by
            apply Finset.sum_le_sum
            intro p _; dsimp [F]; split_ifs
            · exact abs_harmanDiff_le_two_boxP2 hX hz hH
            · rw [abs_zero]; positivity
        _ = 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by simp; ring
    have hsym_eq := two_mul_sum_ordered_pairs_eq (A := A_i) F
      (fun p q => by dsimp [F]; rw [mul_comm p q])
    have hA_ord :
        |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q| ≤
        E + (A_i.card : ℝ) * (boxP2 X : ℝ) := by
      have h2 : 2 * |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q| ≤
          |∑ p ∈ A_i, ∑ q ∈ A_i, F p q| + |∑ p ∈ A_i, F p p| := by
        calc 2 * |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q|
            = |2 * ∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ = |(∑ p ∈ A_i, ∑ q ∈ A_i, F p q) + (∑ p ∈ A_i, F p p)| := by rw [hsym_eq]
          _ ≤ |∑ p ∈ A_i, ∑ q ∈ A_i, F p q| + |∑ p ∈ A_i, F p p| := abs_add_le _ _
      linarith
    calc |(∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q) +
            (∑ p ∈ A_i, ∑ q ∈ C, F p q)|
        ≤ |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F p q| +
          |∑ p ∈ A_i, ∑ q ∈ C, F p q| := abs_add_le _ _
      _ ≤ 2 * E + 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
          nlinarith only [hA_ord, hC_bd, hA_card_nn, hP2_nn]
  · have hfilter_eq : ∀ p ∈ A_i, B_j.filter (fun q => p ≤ q) = B_j := by
      intro p hp
      rw [Finset.filter_eq_self]
      intro q hq
      have hp_hi := le_trans (mem_primeDyadicBlock_iff.mp hp).2.1 (min_le_left _ _)
      have hq_lo := (mem_primeDyadicBlock_iff.mp hq).1
      have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : z₂ * 2 ^ (i + 1) ≤ z₂ * 2 ^ j := Nat.mul_le_mul_left z₂ hpow
      have hpos : 1 ≤ z₂ * 2 ^ (i + 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hsimp :
        (∑ p ∈ A_i, ∑ q ∈ B_j.filter (fun q => p ≤ q),
          if p * q ≤ X then harmanDiff X z₀ H (p * q) else 0) =
        (∑ p ∈ A_i, ∑ q ∈ B_j,
          if p * q ≤ X then harmanDiff X z₀ H (p * q) else 0) := by
      apply Finset.sum_congr rfl; intro p hp; rw [hfilter_eq p hp]
    rw [hsimp]
    have h1 := dyadic_prime_block_typeII_le hM_pos (hdyad hA_ne) A_i B_j hA_sub hA_prime hB_pos
    nlinarith only [h1, hE_nn, hA_card_nn, hP2_nn]

/-- Triple contribution (`m = q * r` with primes `p <= q <= r`) for a single dyadic triple
    `(i, j, l)` of blocks: bounded by `2 * E + 8 * A_i.card * boxP2 X`. -/
lemma term2_triple_block_bound {X z₀ H z₂ z_strip i j l : ℕ} {E : ℝ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hz₂ : 2 ≤ z₂) (hz₂_gt_P2 : boxP2 X < z₂) (hz₂_sq_gt_K : 2 * boxK X < z₂ ^ 2)
    (hz_strip_le_X : z_strip ≤ X) (hz_strip_cube : X < (z_strip / 2) ^ 3) (hE_nn : 0 ≤ E)
    (hdyad : (primeDyadicBlock z₂ (z_strip - 1) i).Nonempty →
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
        (∀ n ∈ Finset.Icc 2 X,
          ((Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i))).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
            100 * (Nat.log 2 X + 1) ^ 2) →
        (∀ n ∈ Finset.Icc 2 X,
          ((primaryPrimitiveSet (z₂ * 2 ^ i)).filter
            (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
            400 * (Nat.log 2 X + 1) ^ 2) →
        |∑ m ∈ Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i)),
          ∑ r ∈ Finset.Icc 1 (X / (z₂ * 2 ^ i)),
            if 2 ≤ m * r ∧ m * r ≤ X then
              α m * β r * harmanDiff X z₀ H (m * r)
            else 0| ≤ E) :
    |∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
      ∑ qr ∈ ((primeDyadicBlock z₂ X j) ×ˢ (primeDyadicBlock z₂ X l)).filter
          (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
        harmanDiff X z₀ H (p * (qr.1 * qr.2))| ≤
      2 * E + 8 * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ) * (boxP2 X : ℝ) := by
  set A_i := primeDyadicBlock z₂ (z_strip - 1) i
  set B_j := primeDyadicBlock z₂ X j
  set B_l := primeDyadicBlock z₂ X l
  have hP2_nn : (0 : ℝ) ≤ (boxP2 X : ℝ) := Nat.cast_nonneg _
  rcases A_i.eq_empty_or_nonempty with hA_empty | hA_ne
  · simp [hA_empty]; positivity
  have hM_pos : 1 ≤ z₂ * 2 ^ i := Nat.mul_pos (by omega) (by positivity)
  have hA_sub := primeDyadicBlock_subset_Icc z₂ (z_strip - 1) i
  have hA_prime : ∀ p ∈ A_i, Nat.Prime p := fun p hp => (mem_primeDyadicBlock_iff.mp hp).2.2
  have hA_sq_cond : ∀ p ∈ A_i, Nat.Prime p ∧ boxP2 X < p ∧ 2 * boxK X < p ^ 2 := by
    intro p hp
    have hp_lo : z₂ ≤ p := by
      have h1 := (mem_primeDyadicBlock_iff.mp hp).1
      have h2 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
      nlinarith
    exact ⟨hA_prime p hp, lt_of_lt_of_le hz₂_gt_P2 hp_lo,
      lt_of_lt_of_le hz₂_sq_gt_K (Nat.pow_le_pow_left hp_lo 2)⟩
  have hA_card_nn : (0 : ℝ) ≤ (A_i.card : ℝ) := Nat.cast_nonneg _
  set G : ℕ → ℕ → ℕ → ℝ := fun p q r =>
    if p * (q * r) ≤ X then harmanDiff X z₀ H (p * (q * r)) else 0
  have hG_sym12 : ∀ p q r, G p q r = G q p r := by
    intro p q r; dsimp [G]
    have : p * (q * r) = q * (p * r) := by ring
    rw [this]
  have hG_sym23 : ∀ p q r, G p q r = G p r q := by
    intro p q r; dsimp [G]
    have : p * (q * r) = p * (r * q) := by ring
    rw [this]
  have hrew :
      (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter
          (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
        harmanDiff X z₀ H (p * (qr.1 * qr.2))) =
      (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2),
        G p qr.1 qr.2) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro qr _
    have hiff : qr.1 * qr.2 ≤ X / p ↔ p * (qr.1 * qr.2) ≤ X := by
      rw [Nat.le_div_iff_mul_le (hA_prime p hp).pos, mul_comm]
    dsimp [G]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hrew]
  -- Empty cases: j < i or l < j
  by_cases hji : j < i
  · have hz0 : (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2),
        G p qr.1 qr.2) = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      apply Finset.sum_eq_zero; intro qr hqr
      rcases Finset.mem_filter.mp hqr with ⟨hprod, hpq, _⟩
      have hqB := (Finset.mem_product.mp hprod).1
      have hp_lo := (mem_primeDyadicBlock_iff.mp hp).1
      have hq_hi := le_trans (mem_primeDyadicBlock_iff.mp hqB).2.1 (min_le_left _ _)
      have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : z₂ * 2 ^ (j + 1) ≤ z₂ * 2 ^ i := Nat.mul_le_mul_left z₂ hpow
      have hpos : 1 ≤ z₂ * 2 ^ (j + 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    rw [hz0, abs_zero]; positivity
  by_cases hlj : l < j
  · have hz0 : (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2),
        G p qr.1 qr.2) = 0 := by
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro qr hqr
      rcases Finset.mem_filter.mp hqr with ⟨hprod, _, hqr_le⟩
      rcases Finset.mem_product.mp hprod with ⟨hqB, hrB⟩
      have hq_lo := (mem_primeDyadicBlock_iff.mp hqB).1
      have hr_hi := le_trans (mem_primeDyadicBlock_iff.mp hrB).2.1 (min_le_left _ _)
      have hpow : 2 ^ (l + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : z₂ * 2 ^ (l + 1) ≤ z₂ * 2 ^ j := Nat.mul_le_mul_left z₂ hpow
      have hpos : 1 ≤ z₂ * 2 ^ (l + 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    rw [hz0, abs_zero]; positivity
  have hij_le : i ≤ j := by omega
  have hjl_le : j ≤ l := by omega
  rcases lt_or_eq_of_le hij_le with hij_lt | rfl
  · -- Case 2a: i < j <= l (p <= qr.1 always holds)
    have hfilt : ∀ p ∈ A_i,
        (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2) =
        (B_j ×ˢ B_l).filter (fun qr => qr.1 ≤ qr.2) := by
      intro p hp
      ext qr
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨⟨hqB, hrB⟩, h3⟩ => ⟨⟨hqB, hrB⟩, ?_, h3⟩⟩
      have hp_hi := le_trans (mem_primeDyadicBlock_iff.mp hp).2.1 (min_le_left _ _)
      have hq_lo := (mem_primeDyadicBlock_iff.mp hqB).1
      have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : z₂ * 2 ^ (i + 1) ≤ z₂ * 2 ^ j := Nat.mul_le_mul_left z₂ hpow
      have hpos : 1 ≤ z₂ * 2 ^ (i + 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hsimp :
        (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2), G p qr.1 qr.2) =
        (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => qr.1 ≤ qr.2), G p qr.1 qr.2) :=
      Finset.sum_congr rfl (fun p hp => by rw [hfilt p hp])
    rw [hsimp]
    have h1 := dyadic_prime_block_pairImage_le hM_pos (hdyad hA_ne) A_i
      ((B_j ×ˢ B_l).filter (fun qr => qr.1 ≤ qr.2)) hA_sub hA_prime
      (fun qr hqr => by
        rcases Finset.mem_filter.mp hqr with ⟨hp, hle⟩
        rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
        exact ⟨(mem_primeDyadicBlock_iff.mp hq).2.2, (mem_primeDyadicBlock_iff.mp hr).2.2, hle⟩)
    nlinarith only [h1, hE_nn, hA_card_nn, hP2_nn]
  · rcases lt_or_eq_of_le hjl_le with hjl_lt | rfl
    · -- Case 2b: i = j < l (qr.1 < qr.2 always holds; split B_i into A_i and B_i \ A_i)
      have hA_sub_Bi : A_i ⊆ B_j := by
        intro q hq
        rcases mem_primeDyadicBlock_iff.mp hq with ⟨hlo, hhi, hqp⟩
        rw [mem_primeDyadicBlock_iff]
        have h1 : q ≤ z_strip - 1 := le_trans hhi (min_le_right _ _)
        exact ⟨hlo, le_min (le_trans hhi (min_le_left _ _)) (by omega), hqp⟩
      set C := B_j \ A_i
      have hqr_auto : ∀ q ∈ B_j, ∀ r ∈ B_l, q ≤ r := by
        intro q hq r hr
        have hq_hi := le_trans (mem_primeDyadicBlock_iff.mp hq).2.1 (min_le_left _ _)
        have hr_lo := (mem_primeDyadicBlock_iff.mp hr).1
        have hpow : 2 ^ (i + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmul : z₂ * 2 ^ (i + 1) ≤ z₂ * 2 ^ l := Nat.mul_le_mul_left z₂ hpow
        have hpos : 1 ≤ z₂ * 2 ^ (i + 1) := Nat.mul_pos (by omega) (by positivity)
        omega
      have hC_gt : ∀ p ∈ A_i, ∀ q ∈ C, p ≤ q := by
        intro p hp q hq
        rcases Finset.mem_sdiff.mp hq with ⟨hqB, hq_notA⟩
        rcases mem_primeDyadicBlock_iff.mp hqB with ⟨hq_lo, hq_hi, hqp⟩
        by_cases hqz : q ≤ z_strip - 1
        · exfalso; apply hq_notA; rw [mem_primeDyadicBlock_iff]
          exact ⟨hq_lo, le_min (le_trans hq_hi (min_le_left _ _)) hqz, hqp⟩
        · have hp_hi := le_trans (mem_primeDyadicBlock_iff.mp hp).2.1 (min_le_right _ _)
          omega
      have hpart : ∀ p ∈ A_i,
          (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2) =
          ((A_i.filter (fun q => p ≤ q)) ×ˢ B_l) ∪ (C ×ˢ B_l) := by
        intro p hp
        ext qr
        simp only [C, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hqB, hrB⟩, hpq, _⟩
          by_cases hqA : qr.1 ∈ A_i
          · exact Or.inl ⟨⟨hqA, hpq⟩, hrB⟩
          · exact Or.inr ⟨⟨hqB, hqA⟩, hrB⟩
        · rintro (⟨⟨hqA, hpq⟩, hrB⟩ | ⟨⟨hqB, hqnotA⟩, hrB⟩)
          · exact ⟨⟨hA_sub_Bi hqA, hrB⟩, hpq, hqr_auto qr.1 (hA_sub_Bi hqA) qr.2 hrB⟩
          · exact ⟨⟨hqB, hrB⟩, hC_gt p hp qr.1 (Finset.mem_sdiff.mpr ⟨hqB, hqnotA⟩),
              hqr_auto qr.1 hqB qr.2 hrB⟩
      have hdisj : ∀ p ∈ A_i, Disjoint ((A_i.filter (fun q => p ≤ q)) ×ˢ B_l) (C ×ˢ B_l) := by
        intro p _
        rw [Finset.disjoint_left]
        intro qr h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).1).2
          (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
      have hsplit :
          (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2), G p qr.1 qr.2) =
          (∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), ∑ r ∈ B_l, G p q r) +
          (∑ p ∈ A_i, ∑ qr ∈ C ×ˢ B_l, G p qr.1 qr.2) := by
        have h1 : ∀ p ∈ A_i,
            ∑ qr ∈ (B_j ×ˢ B_l).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2), G p qr.1 qr.2 =
            (∑ q ∈ A_i.filter (fun q => p ≤ q), ∑ r ∈ B_l, G p q r) +
            (∑ qr ∈ C ×ˢ B_l, G p qr.1 qr.2) := by
          intro p hp
          rw [hpart p hp, Finset.sum_union (hdisj p hp), Finset.sum_product]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      rw [hsplit]
      have hC_bd : |∑ p ∈ A_i, ∑ qr ∈ C ×ˢ B_l, G p qr.1 qr.2| ≤ E :=
        dyadic_prime_block_pairImage_le hM_pos (hdyad hA_ne) A_i (C ×ˢ B_l) hA_sub hA_prime
          (fun qr hqr => by
            rcases Finset.mem_product.mp hqr with ⟨hqC, hrB⟩
            have hqB := (Finset.mem_sdiff.mp hqC).1
            exact ⟨(mem_primeDyadicBlock_iff.mp hqB).2.2, (mem_primeDyadicBlock_iff.mp hrB).2.2,
              hqr_auto qr.1 hqB qr.2 hrB⟩)
      set F₂ : ℕ → ℕ → ℝ := fun p q => ∑ r ∈ B_l, G p q r
      have hF₂_sym : ∀ p q, F₂ p q = F₂ q p := by
        intro p q; dsimp [F₂]; apply Finset.sum_congr rfl; intro r _; exact hG_sym12 p q r
      have hsym_eq := two_mul_sum_ordered_pairs_eq (A := A_i) F₂ hF₂_sym
      have hA_full : |∑ p ∈ A_i, ∑ q ∈ A_i, F₂ p q| ≤ E := by
        have heq_prod :
            (∑ p ∈ A_i, ∑ q ∈ A_i, F₂ p q) =
            (∑ p ∈ A_i, ∑ qr ∈ A_i ×ˢ B_l, G p qr.1 qr.2) := by
          apply Finset.sum_congr rfl
          intro p _
          dsimp [F₂]
          rw [Finset.sum_product]
        rw [heq_prod]
        exact dyadic_prime_block_pairImage_le hM_pos (hdyad hA_ne) A_i (A_i ×ˢ B_l)
          hA_sub hA_prime (fun qr hqr => by
            rcases Finset.mem_product.mp hqr with ⟨hqA, hrB⟩
            exact ⟨hA_prime qr.1 hqA, (mem_primeDyadicBlock_iff.mp hrB).2.2,
              hqr_auto qr.1 (hA_sub_Bi hqA) qr.2 hrB⟩)
      have hA_diag : |∑ p ∈ A_i, F₂ p p| ≤ 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) :=
        sum_sq_prime_diag_le hX hz hH A_i (fun _ => B_l) hA_sq_cond
          (fun _ _ r hr => (mem_primeDyadicBlock_iff.mp hr).2.2.pos)
      have hA_ord :
          |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F₂ p q| ≤
          E + (A_i.card : ℝ) * (boxP2 X : ℝ) := by
        have h2 : 2 * |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F₂ p q| ≤
            |∑ p ∈ A_i, ∑ q ∈ A_i, F₂ p q| + |∑ p ∈ A_i, F₂ p p| := by
          calc 2 * |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F₂ p q|
              = |2 * ∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F₂ p q| := by
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ = |(∑ p ∈ A_i, ∑ q ∈ A_i, F₂ p q) + (∑ p ∈ A_i, F₂ p p)| := by rw [hsym_eq]
            _ ≤ |∑ p ∈ A_i, ∑ q ∈ A_i, F₂ p q| + |∑ p ∈ A_i, F₂ p p| := abs_add_le _ _
        linarith
      calc |(∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F₂ p q) +
              (∑ p ∈ A_i, ∑ qr ∈ C ×ˢ B_l, G p qr.1 qr.2)|
          ≤ |∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => p ≤ q), F₂ p q| +
            |∑ p ∈ A_i, ∑ qr ∈ C ×ˢ B_l, G p qr.1 qr.2| := abs_add_le _ _
        _ ≤ 2 * E + 8 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
            nlinarith only [hA_ord, hC_bd, hA_card_nn, hP2_nn]
    · -- Case 2c: i = j = l
      by_cases hhi_le : z₂ * 2 ^ (i + 1) - 1 ≤ z_strip - 1
      · have hBi_eq_Ai : B_j = A_i := by
          ext q
          simp only [B_j, A_i, mem_primeDyadicBlock_iff]
          have hmin1 : min (z₂ * 2 ^ (i + 1) - 1) (z_strip - 1) = z₂ * 2 ^ (i + 1) - 1 :=
            min_eq_left hhi_le
          have hmin2 : min (z₂ * 2 ^ (i + 1) - 1) X = z₂ * 2 ^ (i + 1) - 1 :=
            min_eq_left (by omega)
          rw [hmin1, hmin2]
        change |∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_j).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2),
          G p qr.1 qr.2| ≤ _
        rw [hBi_eq_Ai]
        have hdecom := sum_le_triples_eq_strict_add_diag (A := A_i) G
        have h3sym := three_mul_sum_strict_triples_eq (A := A_i) G hG_sym12 hG_sym23
        set U := ∑ p ∈ A_i, ∑ qr ∈ (A_i ×ˢ A_i).filter (fun qr => qr.1 < qr.2), G p qr.1 qr.2
        set T_s := ∑ p ∈ A_i, ∑ qr ∈ (A_i ×ˢ A_i).filter (fun qr => p < qr.1 ∧ qr.1 < qr.2), G p qr.1 qr.2
        set D₁ := ∑ p ∈ A_i, ∑ r ∈ A_i.filter (fun r => p < r), G p p r
        set D₂a := ∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => q < p), G p q p
        set D₂b := ∑ q ∈ A_i, ∑ p ∈ A_i.filter (fun p => p < q), G p q q
        set D₃ := ∑ p ∈ A_i, G p p p
        have hU_bd : |U| ≤ E :=
          dyadic_prime_block_pairImage_le hM_pos (hdyad hA_ne) A_i
            ((A_i ×ˢ A_i).filter (fun qr => qr.1 < qr.2)) hA_sub hA_prime
            (fun qr hqr => by
              rcases Finset.mem_filter.mp hqr with ⟨hp, hlt⟩
              rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
              exact ⟨hA_prime qr.1 hq, hA_prime qr.2 hr, hlt.le⟩)
        have hD₁_bd : |D₁| ≤ 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) :=
          sum_sq_prime_diag_le hX hz hH A_i (fun p => A_i.filter (fun r => p < r)) hA_sq_cond
            (fun _ _ r hr => (hA_prime r (Finset.mem_filter.mp hr).1).pos)
        have hD₂a_eq : D₂a = ∑ p ∈ A_i, ∑ q ∈ A_i.filter (fun q => q < p), G p p q := by
          dsimp [D₂a]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          exact hG_sym23 p q p
        have hD₂a_bd : |D₂a| ≤ 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
          rw [hD₂a_eq]
          exact sum_sq_prime_diag_le hX hz hH A_i (fun p => A_i.filter (fun q => q < p)) hA_sq_cond
            (fun _ _ q hq => (hA_prime q (Finset.mem_filter.mp hq).1).pos)
        have hD₂b_eq : D₂b = ∑ q ∈ A_i, ∑ p ∈ A_i.filter (fun p => p < q), G q q p := by
          dsimp [D₂b]
          apply Finset.sum_congr rfl; intro q _
          apply Finset.sum_congr rfl; intro p _
          rw [hG_sym12 p q q, hG_sym23 q p q]
        have hD₂b_bd : |D₂b| ≤ 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
          rw [hD₂b_eq]
          exact sum_sq_prime_diag_le hX hz hH A_i (fun q => A_i.filter (fun p => p < q)) hA_sq_cond
            (fun _ _ p hp => (hA_prime p (Finset.mem_filter.mp hp).1).pos)
        have hD₃_eq : D₃ = ∑ p ∈ A_i, ∑ t ∈ ({p} : Finset ℕ), G p p t := by
          dsimp [D₃]
          apply Finset.sum_congr rfl; intro p _; simp
        have hD₃_bd : |D₃| ≤ 2 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
          rw [hD₃_eq]
          exact sum_sq_prime_diag_le hX hz hH A_i (fun p => {p}) hA_sq_cond
            (fun p hp t ht => by rw [Finset.mem_singleton.mp ht]; exact (hA_prime p hp).pos)
        have hTs_bd : 3 * |T_s| ≤ E + 4 * (A_i.card : ℝ) * (boxP2 X : ℝ) := by
          have h1 : 3 * T_s = U - D₁ - D₂a := by linarith
          have h2 : 3 * |T_s| = |U - D₁ - D₂a| := by
            calc 3 * |T_s| = |3 * T_s| := by
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
              _ = |U - D₁ - D₂a| := by rw [h1]
          have h3 : |U - D₁ - D₂a| ≤ |U| + |D₁| + |D₂a| := by
            calc |U - D₁ - D₂a| ≤ |U - D₁| + |D₂a| := abs_sub _ _
              _ ≤ |U| + |D₁| + |D₂a| := by linarith [abs_sub U D₁]
          linarith
        rw [hdecom]
        have htot : |T_s + D₁ + D₂b + D₃| ≤ |T_s| + |D₁| + |D₂b| + |D₃| := by
          calc |T_s + D₁ + D₂b + D₃|
              ≤ |T_s + D₁ + D₂b| + |D₃| := abs_add_le _ _
            _ ≤ |T_s + D₁| + |D₂b| + |D₃| := by linarith [abs_add_le (T_s + D₁) D₂b]
            _ ≤ |T_s| + |D₁| + |D₂b| + |D₃| := by linarith [abs_add_le T_s D₁]
        nlinarith only [htot, hTs_bd, hD₁_bd, hD₂b_bd, hD₃_bd, hE_nn, hA_card_nn, hP2_nn]
      · -- z_strip - 1 < z₂ * 2^(i+1) - 1 implies z_strip / 2 <= z₂ * 2^i, so p * (q * r) > X
        have hz0 :
            (∑ p ∈ A_i, ∑ qr ∈ (B_j ×ˢ B_j).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2),
              G p qr.1 qr.2) = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          apply Finset.sum_eq_zero; intro qr hqr
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hqr).1 with ⟨hqB, hrB⟩
          have hp_lo := (mem_primeDyadicBlock_iff.mp hp).1
          have hq_lo := (mem_primeDyadicBlock_iff.mp hqB).1
          have hr_lo := (mem_primeDyadicBlock_iff.mp hrB).1
          have hM_ge : z_strip / 2 ≤ z₂ * 2 ^ i := by
            have h2 : z₂ * 2 ^ (i + 1) = 2 * (z₂ * 2 ^ i) := by ring
            omega
          have hp_z : z_strip / 2 ≤ p := le_trans hM_ge hp_lo
          have hq_z : z_strip / 2 ≤ qr.1 := le_trans hM_ge hq_lo
          have hr_z : z_strip / 2 ≤ qr.2 := le_trans hM_ge hr_lo
          have hcube : (z_strip / 2) ^ 3 ≤ p * (qr.1 * qr.2) := by
            have h1 : (z_strip / 2) * (z_strip / 2) ≤ qr.1 * qr.2 := Nat.mul_le_mul hq_z hr_z
            have h2 : (z_strip / 2) * ((z_strip / 2) * (z_strip / 2)) ≤ p * (qr.1 * qr.2) :=
              Nat.mul_le_mul hp_z h1
            have h3 : (z_strip / 2) ^ 3 = (z_strip / 2) * ((z_strip / 2) * (z_strip / 2)) := by ring
            linarith
          have hgt : ¬ p * (qr.1 * qr.2) ≤ X := by omega
          dsimp [G]; simp [hgt]
        rw [hz0, abs_zero]; positivity

end Term2MainBlockBounds

section Term2MainAndFullAssembly

/-- Auxiliary logarithm bound `Nat.log 2 X + 1 <= 3 * log X` for `X >= 100000`. -/
lemma nat_log2_add_one_le_three_log {X : ℕ} (hX : 100000 ≤ X) :
    ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
  have hlog10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX
  have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hlog_pow : Real.log ((2 : ℝ) ^ (Nat.log 2 X)) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog_pow
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h2_ge : Real.exp (1 / 2) ≤ (2 : ℝ) := by
      have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos _) h2_ge
    rwa [Real.log_exp] at this
  have h1 : (Nat.log 2 X : ℝ) * ((1 : ℝ) / 2) ≤ (Nat.log 2 X : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
  push_cast
  linarith

/-- Atomic dyadic assembly for Term 2 main range `[z₂, z_strip - 1]`: given atomic parameter
    hypotheses and per-block Type II bounds `E`, bounds the sum over `p in [z₂, z_strip - 1]`
    and `m in roughSet (X/p) p` by `4 * (Nat.log 2 X + 1)^3 * E + 10 * (Nat.log 2 X + 1)^2 * z_strip * boxP2 X`. -/
lemma term2_main_of_atomic {X z₀ H z₂ z_strip : ℕ} {E : ℝ}
    (hX100 : 100000 ≤ X) (hz₀_le_P1 : z₀ ≤ boxP1 X) (hH1 : 1 ≤ H)
    (hz₂_ge2 : 2 ≤ z₂) (hpow4_gt : X < z₂ ^ 4)
    (hz₂_gt_P2 : boxP2 X < z₂) (hz₂_sq_gt_K : 2 * boxK X < z₂ ^ 2)
    (hz_strip_lt_pow4 : z_strip < (boxP1 X) ^ 4)
    (hz_strip_le_X : z_strip ≤ X) (hz_strip_cube : X < (z_strip / 2) ^ 3)
    (hE_nn : 0 ≤ E)
    (hdyad_i : ∀ i : ℕ, (primeDyadicBlock z₂ (z_strip - 1) i).Nonempty →
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
        (∀ n ∈ Finset.Icc 2 X,
          ((Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i))).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
            100 * (Nat.log 2 X + 1) ^ 2) →
        (∀ n ∈ Finset.Icc 2 X,
          ((primaryPrimitiveSet (z₂ * 2 ^ i)).filter
            (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
            400 * (Nat.log 2 X + 1) ^ 2) →
        |∑ m ∈ Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i)),
          ∑ r ∈ Finset.Icc 1 (X / (z₂ * 2 ^ i)),
            if 2 ≤ m * r ∧ m * r ≤ X then
              α m * β r * harmanDiff X z₀ H (m * r)
            else 0| ≤ E) :
    |∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
      ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m)| ≤
    4 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 * E +
      10 * ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) := by
  have hper_p : ∀ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
      ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m) =
        (∑ q ∈ (Finset.Icc p (X / p)).filter Nat.Prime, harmanDiff X z₀ H (p * q)) +
        (∑ qr ∈ (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
            ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
              (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
          harmanDiff X z₀ H (p * (qr.1 * qr.2))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, _⟩
    rcases Finset.mem_Icc.mp hpIcc with ⟨hp_lo, hp_hi⟩
    have hp_lt_pow4 : p < (boxP1 X) ^ 4 := lt_of_le_of_lt (by omega : p ≤ z_strip) hz_strip_lt_pow4
    exact sum_roughSet_eq_prime_add_semiprime (harmanDiff X z₀ H) hz₂_ge2 hpow4_gt hp_lo
      (by omega) (harmanDiff_eq_zero_of_lt_boxP1_pow4 hX100 hp_lt_pow4)
  rw [Finset.sum_congr rfl hper_p, Finset.sum_add_distrib]
  set N_B : ℕ := Nat.log 2 X + 1
  set K_A := Finset.range (Nat.log 2 (z_strip - 1) + 1)
  set K_B := Finset.range N_B
  have hKB_card : K_B.card = N_B := Finset.card_range N_B
  have hKA_le_KB : K_A.card ≤ N_B := by
    simp only [K_A, N_B, Finset.card_range]
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega : z_strip - 1 ≤ X)) 1
  have hp_biUnion := (biUnion_primeDyadicBlock_eq (z₂ := z₂) (upper := z_strip - 1) (by omega)).symm
  have hq_biUnion := (biUnion_primeDyadicBlock_eq (z₂ := z₂) (upper := X) (by omega)).symm
  have hS1_eq : ∀ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
      (Finset.Icc p (X / p)).filter Nat.Prime =
      (K_B.biUnion (primeDyadicBlock z₂ X)).filter (fun q => p ≤ q ∧ q ≤ X / p) := by
    intro p hp
    have hp_lo : z₂ ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    dsimp only [K_B, N_B]
    rw [← hq_biUnion]
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpq, hqXp⟩, hqp⟩
      exact ⟨⟨⟨le_trans hp_lo hpq, le_trans hqXp (Nat.div_le_self X p)⟩, hqp⟩, hpq, hqXp⟩
    · rintro ⟨⟨_, hqp⟩, hpq, hqXp⟩
      exact ⟨⟨hpq, hqXp⟩, hqp⟩
  have hSum1_rew :
      (∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc p (X / p)).filter Nat.Prime, harmanDiff X z₀ H (p * q)) =
      ∑ i ∈ K_A, ∑ j ∈ K_B,
        ∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
          ∑ q ∈ (primeDyadicBlock z₂ X j).filter (fun q => p ≤ q ∧ q ≤ X / p),
            harmanDiff X z₀ H (p * q) := by
    have h1 : ∀ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc p (X / p)).filter Nat.Prime, harmanDiff X z₀ H (p * q) =
        ∑ j ∈ K_B, ∑ q ∈ (primeDyadicBlock z₂ X j).filter (fun q => p ≤ q ∧ q ≤ X / p),
          harmanDiff X z₀ H (p * q) := by
      intro p hp
      rw [hS1_eq p hp, Finset.filter_biUnion,
          Finset.sum_biUnion (fun a ha b hb hab =>
            Finset.disjoint_filter_filter
              (primeDyadicBlock_pairwiseDisjoint z₂ X (by omega) ha hb hab))]
    rw [Finset.sum_congr rfl h1, hp_biUnion,
        Finset.sum_biUnion (primeDyadicBlock_pairwiseDisjoint z₂ (z_strip - 1) (by omega))]
    apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
  have hcard_sum_KA :
      (∑ i ∈ K_A, ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ)) ≤ (z_strip : ℝ) := by
    have hnat : (∑ i ∈ K_A, (primeDyadicBlock z₂ (z_strip - 1) i).card) ≤ z_strip := by
      rw [← Finset.card_biUnion (primeDyadicBlock_pairwiseDisjoint z₂ (z_strip - 1) (by omega)),
          ← hp_biUnion]
      have hsub : (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime ⊆ Finset.Icc 1 z_strip := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpp⟩
        exact Finset.mem_Icc.mpr ⟨hpp.pos, by have := (Finset.mem_Icc.mp hpIcc).2; omega⟩
      calc ((Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 z_strip).card := Finset.card_le_card hsub
        _ = z_strip := by simp
    exact_mod_cast hnat
  have hSum1_bd :
      |∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc p (X / p)).filter Nat.Prime, harmanDiff X z₀ H (p * q)| ≤
      2 * (N_B : ℝ) ^ 2 * E + 2 * (N_B : ℝ) * (z_strip : ℝ) * (boxP2 X : ℝ) := by
    rw [hSum1_rew]
    calc |∑ i ∈ K_A, ∑ j ∈ K_B,
            ∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
              ∑ q ∈ (primeDyadicBlock z₂ X j).filter (fun q => p ≤ q ∧ q ≤ X / p),
                harmanDiff X z₀ H (p * q)|
        ≤ ∑ i ∈ K_A, ∑ j ∈ K_B,
            |∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
              ∑ q ∈ (primeDyadicBlock z₂ X j).filter (fun q => p ≤ q ∧ q ≤ X / p),
                harmanDiff X z₀ H (p * q)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i ∈ K_A, ∑ _j ∈ K_B,
            (2 * E + 2 * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ) * (boxP2 X : ℝ)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
            term2_pair_block_bound hX100 hz₀_le_P1 hH1 hz₂_ge2 hz_strip_le_X hE_nn (hdyad_i i)))
      _ ≤ 2 * (N_B : ℝ) ^ 2 * E + 2 * (N_B : ℝ) * (z_strip : ℝ) * (boxP2 X : ℝ) := by
          simp only [Finset.sum_const, hKB_card, nsmul_eq_mul]
          rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ K_A,
              (N_B : ℝ) * (2 * E + 2 * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ) * (boxP2 X : ℝ)) =
              2 * (N_B : ℝ) * E +
              (2 * (N_B : ℝ) * (boxP2 X : ℝ)) * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ)),
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have hKA_r : (K_A.card : ℝ) ≤ (N_B : ℝ) := by exact_mod_cast hKA_le_KB
          have hNB_nn : (0 : ℝ) ≤ (N_B : ℝ) := Nat.cast_nonneg _
          have h1 : (K_A.card : ℝ) * (2 * (N_B : ℝ) * E) ≤ 2 * (N_B : ℝ) ^ 2 * E := by
            have : (K_A.card : ℝ) * (N_B : ℝ) ≤ (N_B : ℝ) ^ 2 := by
              nlinarith only [hKA_r, hNB_nn]
            nlinarith only [this, hE_nn]
          have h2 : (2 * (N_B : ℝ) * (boxP2 X : ℝ)) *
              (∑ i ∈ K_A, ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ)) ≤
              2 * (N_B : ℝ) * (z_strip : ℝ) * (boxP2 X : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hcard_sum_KA
              (by positivity : 0 ≤ 2 * (N_B : ℝ) * (boxP2 X : ℝ))
            linarith
          linarith
  have hSum2_rew :
      (∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ qr ∈ (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
            ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
              (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
          harmanDiff X z₀ H (p * (qr.1 * qr.2))) =
      ∑ i ∈ K_A, ∑ j ∈ K_B, ∑ l ∈ K_B,
        ∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
          ∑ qr ∈ ((primeDyadicBlock z₂ X j) ×ˢ (primeDyadicBlock z₂ X l)).filter
              (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
            harmanDiff X z₀ H (p * (qr.1 * qr.2)) := by
    have h1 : ∀ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        (∑ qr ∈ (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
            ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
              (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
          harmanDiff X z₀ H (p * (qr.1 * qr.2))) =
        ∑ j ∈ K_B, ∑ l ∈ K_B,
          ∑ qr ∈ ((primeDyadicBlock z₂ X j) ×ˢ (primeDyadicBlock z₂ X l)).filter
              (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
            harmanDiff X z₀ H (p * (qr.1 * qr.2)) := by
      intro p hp
      have hp_lo : z₂ ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      set Qall := (Finset.Icc z₂ X).filter Nat.Prime
      have hset_eq :
          (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
            ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
              (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p) =
          (Qall ×ˢ Qall).filter (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p) := by
        ext ⟨q, r⟩
        simp only [Qall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨⟨hpq, hqXp⟩, hqp⟩, ⟨⟨hpr, hrXp⟩, hrp⟩⟩, hqr, hmul⟩
          exact ⟨⟨⟨⟨le_trans hp_lo hpq, le_trans hqXp (Nat.div_le_self X p)⟩, hqp⟩,
                  ⟨⟨le_trans hp_lo hpr, le_trans hrXp (Nat.div_le_self X p)⟩, hrp⟩⟩,
                 hpq, hqr, hmul⟩
        · rintro ⟨⟨⟨_, hqp⟩, ⟨_, hrp⟩⟩, hpq, hqr, hmul⟩
          have hqXp : q ≤ X / p := le_trans (Nat.le_mul_of_pos_right q hrp.pos) hmul
          have hrXp : r ≤ X / p := le_trans (Nat.le_mul_of_pos_left r hqp.pos) hmul
          exact ⟨⟨⟨⟨hpq, hqXp⟩, hqp⟩, ⟨⟨le_trans hpq hqr, hrXp⟩, hrp⟩⟩, hqr, hmul⟩
      rw [hset_eq]
      have hprod_biU :
          Qall ×ˢ Qall =
          (K_B ×ˢ K_B).biUnion (fun jl => primeDyadicBlock z₂ X jl.1 ×ˢ primeDyadicBlock z₂ X jl.2) := by
        have hQB : Qall = K_B.biUnion (primeDyadicBlock z₂ X) := hq_biUnion
        ext ⟨q, r⟩
        rw [hQB]
        simp only [Finset.mem_product, Finset.mem_biUnion, Prod.exists]
        constructor
        · rintro ⟨⟨j, hj, hqj⟩, ⟨l, hl, hrl⟩⟩
          exact ⟨j, l, ⟨hj, hl⟩, hqj, hrl⟩
        · rintro ⟨j, l, ⟨hj, hl⟩, hqj, hrl⟩
          exact ⟨⟨j, hj, hqj⟩, ⟨l, hl, hrl⟩⟩
      have hdisj_prod :
          Set.PairwiseDisjoint (↑(K_B ×ˢ K_B) : Set (ℕ × ℕ))
            (fun jl => (primeDyadicBlock z₂ X jl.1 ×ˢ primeDyadicBlock z₂ X jl.2).filter
              (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p)) := by
        intro jl₁ h1 jl₂ h2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨q, r⟩ hqr1 hqr2
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hqr1).1 with ⟨hq1, hr1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hqr2).1 with ⟨hq2, hr2⟩
        have hpd := primeDyadicBlock_pairwiseDisjoint z₂ X (by omega)
        by_cases hj_eq : jl₁.1 = jl₂.1
        · have hl_ne : jl₁.2 ≠ jl₂.2 := fun hl => hne (Prod.ext hj_eq hl)
          exact Finset.disjoint_left.mp
            (hpd (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2 hl_ne) hr1 hr2
        · exact Finset.disjoint_left.mp
            (hpd (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1 hj_eq) hq1 hq2
      rw [hprod_biU, Finset.filter_biUnion, Finset.sum_biUnion hdisj_prod, Finset.sum_product]
    rw [Finset.sum_congr rfl h1, hp_biUnion,
        Finset.sum_biUnion (primeDyadicBlock_pairwiseDisjoint z₂ (z_strip - 1) (by omega))]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    exact Finset.sum_comm
  have hSum2_bd :
      |∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ qr ∈ (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
            ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
              (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
          harmanDiff X z₀ H (p * (qr.1 * qr.2))| ≤
      2 * (N_B : ℝ) ^ 3 * E + 8 * (N_B : ℝ) ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) := by
    rw [hSum2_rew]
    calc |∑ i ∈ K_A, ∑ j ∈ K_B, ∑ l ∈ K_B,
            ∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
              ∑ qr ∈ ((primeDyadicBlock z₂ X j) ×ˢ (primeDyadicBlock z₂ X l)).filter
                  (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
                harmanDiff X z₀ H (p * (qr.1 * qr.2))|
        ≤ ∑ i ∈ K_A, ∑ j ∈ K_B, ∑ l ∈ K_B,
            |∑ p ∈ primeDyadicBlock z₂ (z_strip - 1) i,
              ∑ qr ∈ ((primeDyadicBlock z₂ X j) ×ˢ (primeDyadicBlock z₂ X l)).filter
                  (fun qr => p ≤ qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
                harmanDiff X z₀ H (p * (qr.1 * qr.2))| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))))
      _ ≤ ∑ i ∈ K_A, ∑ _j ∈ K_B, ∑ _l ∈ K_B,
            (2 * E + 8 * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ) * (boxP2 X : ℝ)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ =>
            term2_triple_block_bound hX100 hz₀_le_P1 hH1 hz₂_ge2 hz₂_gt_P2 hz₂_sq_gt_K
              hz_strip_le_X hz_strip_cube hE_nn (hdyad_i i))))
      _ ≤ 2 * (N_B : ℝ) ^ 3 * E + 8 * (N_B : ℝ) ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) := by
          simp only [Finset.sum_const, hKB_card, nsmul_eq_mul]
          rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ K_A,
              (N_B : ℝ) * ((N_B : ℝ) *
                (2 * E + 8 * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ) * (boxP2 X : ℝ))) =
              2 * (N_B : ℝ) ^ 2 * E +
              (8 * (N_B : ℝ) ^ 2 * (boxP2 X : ℝ)) * ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ)),
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have hKA_r : (K_A.card : ℝ) ≤ (N_B : ℝ) := by exact_mod_cast hKA_le_KB
          have h1 : (K_A.card : ℝ) * (2 * (N_B : ℝ) ^ 2 * E) ≤ 2 * (N_B : ℝ) ^ 3 * E := by
            have : (K_A.card : ℝ) * (N_B : ℝ) ^ 2 ≤ (N_B : ℝ) ^ 3 := by
              have hsq : 0 ≤ (N_B : ℝ) ^ 2 := sq_nonneg _
              calc (K_A.card : ℝ) * (N_B : ℝ) ^ 2
                  ≤ (N_B : ℝ) * (N_B : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hKA_r hsq
                _ = (N_B : ℝ) ^ 3 := by ring
            nlinarith only [this, hE_nn]
          have h2 : (8 * (N_B : ℝ) ^ 2 * (boxP2 X : ℝ)) *
              (∑ i ∈ K_A, ((primeDyadicBlock z₂ (z_strip - 1) i).card : ℝ)) ≤
              8 * (N_B : ℝ) ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hcard_sum_KA
              (by positivity : 0 ≤ 8 * (N_B : ℝ) ^ 2 * (boxP2 X : ℝ))
            linarith
          linarith
  have hNB1 : (1 : ℝ) ≤ (N_B : ℝ) := by
    exact_mod_cast (by unfold N_B; omega : 1 ≤ N_B)
  have hNB_sq_le_cube : (N_B : ℝ) ^ 2 ≤ (N_B : ℝ) ^ 3 := by
    calc (N_B : ℝ) ^ 2 = 1 * (N_B : ℝ) ^ 2 := by ring
      _ ≤ (N_B : ℝ) * (N_B : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hNB1 (sq_nonneg _)
      _ = (N_B : ℝ) ^ 3 := by ring
  have hNB_le_sq : (N_B : ℝ) ≤ (N_B : ℝ) ^ 2 := by nlinarith only [hNB1]
  have hP2_nn : (0 : ℝ) ≤ (boxP2 X : ℝ) := Nat.cast_nonneg _
  have hz_nn : (0 : ℝ) ≤ (z_strip : ℝ) := Nat.cast_nonneg _
  have hE_comb : 2 * (N_B : ℝ) ^ 2 * E + 2 * (N_B : ℝ) ^ 3 * E ≤ 4 * (N_B : ℝ) ^ 3 * E := by
    nlinarith only [hNB_sq_le_cube, hE_nn]
  have hD_comb :
      2 * (N_B : ℝ) * (z_strip : ℝ) * (boxP2 X : ℝ) +
      8 * (N_B : ℝ) ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) ≤
      10 * (N_B : ℝ) ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) := by
    have hnn : 0 ≤ (z_strip : ℝ) * (boxP2 X : ℝ) := mul_nonneg hz_nn hP2_nn
    nlinarith only [hNB_le_sq, hnn]
  have habs := abs_add_le
    (∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc p (X / p)).filter Nat.Prime, harmanDiff X z₀ H (p * q))
    (∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
      ∑ qr ∈ (((Finset.Icc p (X / p)).filter Nat.Prime) ×ˢ
          ((Finset.Icc p (X / p)).filter Nat.Prime)).filter
            (fun qr => qr.1 ≤ qr.2 ∧ qr.1 * qr.2 ≤ X / p),
        harmanDiff X z₀ H (p * (qr.1 * qr.2)))
  linarith

/-- Main Type II Term 2 bound on `[z₂, floor(X^(1/2 - δ)) - 1]`:
    `|sum_{p in [z₂, z_strip - 1]} sum_{m in roughSet (X/p) p} (f_A(p*m) - f_B(p*m))| <= 200 * X^(3/4) / (log X)^3`. -/
theorem harman_term2_main_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      let z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
      |∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m)| ≤
      200 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 := by
  rcases harman_typeII_dyadic_bound δ hδ hδ_le with ⟨X₁, hX₁, htypeII⟩
  rcases eventually_rpow_three_quarters_lt_boxP1_pow4 with ⟨X₂, hX₂, hbp1_pow4⟩
  rcases typeII_E_and_z0_pow_bounds with ⟨X₃, hX₃, hz0_bounds⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 8 0 (by positivity : 0 < δ / 100) with
    ⟨X₄, hX₄, hH_ev⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 16 0 (by norm_num : (0 : ℝ) < (1 : ℝ) / 10000) with
    ⟨X₅, hX₅, hgap_ev⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 500 8 (by positivity : 0 < δ) with
    ⟨X₆, hX₆, hdiag_ev⟩
  refine ⟨max X₁ (max X₂ (max X₃ (max X₄ (max X₅ X₆)))),
    le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X₄ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hX_ge5 : X₅ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hX
  have hX_ge6 : X₆ ≤ X :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set E := (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6
  have hE_nn : 0 ≤ E := by positivity
  -- Parameter bounds: 1 <= H, z₀ <= boxP1 X, 2 <= z₂, X < z₂^4, boxP2 X < z₂, 2 * boxK X < z₂^2
  have hH1 : 1 ≤ H := by
    have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (δ / 100) := by simpa using hH_ev X hX_ge4
    exact Nat.le_floor (by linarith)
  have hz₀_le_P1 : z₀ ≤ boxP1 X := (hz0_bounds X hX_ge3).2.1
  have h16_10000 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := by simpa using hgap_ev X hX_ge5
  have hz₂_ge_rpow2504 : (X : ℝ) ^ ((2504 : ℝ) / 10000) * 8 ≤ (z₂ : ℝ) := by
    have hmul : (X : ℝ) ^ ((2504 : ℝ) / 10000) * 16 ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) := by
      have hsplit : (X : ℝ) ^ ((2505 : ℝ) / 10000) =
          (X : ℝ) ^ ((2504 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 10000) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left h16_10000 (by positivity)
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
      Real.one_le_rpow hX_ge1_r (by norm_num)
    have hlt : (X : ℝ) ^ ((2505 : ℝ) / 10000) - 1 < (z₂ : ℝ) :=
      Nat.sub_one_lt_floor _
    linarith
  have hz₂_ge2 : 2 ≤ z₂ := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) := Real.one_le_rpow hX_ge1_r (by norm_num)
    have : (8 : ℝ) ≤ (z₂ : ℝ) := by linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (z₂ : ℝ))
  have hz₂_ge_floor2504 : Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) ≤ z₂ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num))
  have hpow4_gt : X < z₂ ^ 4 := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 4) * 2 ≤ (z₂ : ℝ) := by
      have hr : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)
      linarith
    have hp4 : ((X : ℝ) ^ ((1 : ℝ) / 4) * 2) ^ 4 ≤ (z₂ : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have hr4 : ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have h16X : 16 * (X : ℝ) ≤ ((z₂ ^ 4 : ℕ) : ℝ) := by
      have : ((X : ℝ) ^ ((1 : ℝ) / 4) * 2) ^ 4 = 16 * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
      rw [this, hr4] at hp4
      exact_mod_cast hp4
    exact_mod_cast (by linarith : (X : ℝ) < ((z₂ ^ 4 : ℕ) : ℝ))
  have hz₂_gt_P2 : boxP2 X < z₂ := by
    have hP2 := boxP2_le_rpow_quarter hX100
    have hr : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hX_ge1_r (by norm_num)
    exact_mod_cast (by linarith : (boxP2 X : ℝ) < (z₂ : ℝ))
  have hz₂_sq_gt_K : 2 * boxK X < z₂ ^ 2 := by
    have hK := boxK_le_rpow_half hX100
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 4) * 2 ≤ (z₂ : ℝ) := by
      have hr : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)
      linarith
    have hsq : ((X : ℝ) ^ ((1 : ℝ) / 4) * 2) ^ 2 ≤ (z₂ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hr2 : ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX_ge1_r (by norm_num)
    have h4 : 4 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ ((z₂ ^ 2 : ℕ) : ℝ) := by
      have : ((X : ℝ) ^ ((1 : ℝ) / 4) * 2) ^ 2 = 4 * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      rw [this, hr2] at hsq
      exact_mod_cast hsq
    have h2K : ((2 * boxK X : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      push_cast; linarith
    exact_mod_cast (by linarith : ((2 * boxK X : ℕ) : ℝ) < ((z₂ ^ 2 : ℕ) : ℝ))
  have hz_strip_le_34 : z_strip ≤ Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith))
  have hz_strip_le_X : z_strip ≤ X := by
    have h1 : (z_strip : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith)
    rw [Real.rpow_one] at h2
    exact_mod_cast le_trans h1 h2
  have hz_strip_cube : X < (z_strip / 2) ^ 3 := by
    have hfl_gt : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (z_strip : ℝ) := Nat.sub_one_lt_floor _
    have hdiv_ge : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) / 4 ≤ ((z_strip / 2 : ℕ) : ℝ) := by
      have h499 : (X : ℝ) ^ ((499 : ℝ) / 1000) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith)
      have h16_499 : (16 : ℝ) ≤ (X : ℝ) ^ ((499 : ℝ) / 1000) :=
        le_trans h16_10000 (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num))
      have hnat : z_strip ≤ 2 * (z_strip / 2) + 1 := by omega
      have hnat_r : (z_strip : ℝ) ≤ 2 * ((z_strip / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hcube : ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) / 4) ^ 3 ≤ (((z_strip / 2) ^ 3 : ℕ) : ℝ) := by
      have := pow_le_pow_left₀ (by positivity) hdiv_ge 3
      exact_mod_cast this
    have hexp_ge : (X : ℝ) ^ ((1497 : ℝ) / 1000) ≤ ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith)
    have hX_1497 : 128 * (X : ℝ) ≤ (X : ℝ) ^ ((1497 : ℝ) / 1000) := by
      have hsplit : (X : ℝ) ^ ((1497 : ℝ) / 1000) =
          (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((497 : ℝ) / 1000) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      rw [hsplit, Real.rpow_one]
      have h497 : (128 : ℝ) ≤ (X : ℝ) ^ ((497 : ℝ) / 1000) := by
        have h1 : (16 : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h16_10000 2
        have h2 : ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 ≤ (X : ℝ) ^ ((497 : ℝ) / 1000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)
        linarith
      nlinarith only [h497, hX_pos]
    have h64 : ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) / 4) ^ 3 =
        ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) ^ 3 / 64 := by ring
    rw [h64] at hcube
    exact_mod_cast (by linarith : (X : ℝ) < (((z_strip / 2) ^ 3 : ℕ) : ℝ))
  -- Apply atomic dyadic assembly
  have hz_strip_lt_pow4 : z_strip < (boxP1 X) ^ 4 :=
    lt_of_le_of_lt hz_strip_le_34 (hbp1_pow4 X hX_ge2)
  have hdyad_i : ∀ i : ℕ, (primeDyadicBlock z₂ (z_strip - 1) i).Nonempty →
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
        (∀ n ∈ Finset.Icc 2 X,
          ((Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i))).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
            100 * (Nat.log 2 X + 1) ^ 2) →
        (∀ n ∈ Finset.Icc 2 X,
          ((primaryPrimitiveSet (z₂ * 2 ^ i)).filter
            (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
            400 * (Nat.log 2 X + 1) ^ 2) →
        |∑ m ∈ Finset.Icc (z₂ * 2 ^ i) (2 * (z₂ * 2 ^ i)),
          ∑ r ∈ Finset.Icc 1 (X / (z₂ * 2 ^ i)),
            if 2 ≤ m * r ∧ m * r ≤ X then
              α m * β r * harmanDiff X z₀ H (m * r)
            else 0| ≤ E := by
    intro i ⟨p₀, hp₀⟩
    rcases mem_primeDyadicBlock_iff.mp hp₀ with ⟨hM_le_p0, hp0_hi, _⟩
    have hM_lo : Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) ≤ z₂ * 2 ^ i :=
      le_trans hz₂_ge_floor2504 (Nat.le_mul_of_pos_right z₂ (by positivity))
    have hM_hi : z₂ * 2 ^ i ≤ z_strip :=
      le_trans hM_le_p0 (by have := le_trans hp0_hi (min_le_right _ _); omega)
    intro α β hα hβ hdiv hgauss
    exact htypeII X hX_ge1 (z₂ * 2 ^ i) α β hM_lo hM_hi hα hβ hdiv hgauss
  have hatom := term2_main_of_atomic hX100 hz₀_le_P1 hH1 hz₂_ge2 hpow4_gt hz₂_gt_P2 hz₂_sq_gt_K
    hz_strip_lt_pow4 hz_strip_le_X hz_strip_cube hE_nn hdyad_i
  set N_B : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ)
  have hNB_nn : 0 ≤ N_B := Nat.cast_nonneg _
  have hNB_le : N_B ≤ 3 * Real.log (X : ℝ) := nat_log2_add_one_le_three_log hX100
  have hNB_cube : N_B ^ 3 ≤ 27 * (Real.log (X : ℝ)) ^ 3 := by
    have := pow_le_pow_left₀ hNB_nn hNB_le 3
    linarith [show (3 * Real.log (X : ℝ)) ^ 3 = 27 * (Real.log (X : ℝ)) ^ 3 by ring]
  have hE_part : 4 * N_B ^ 3 * E ≤ 108 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 := by
    have h1 : 4 * N_B ^ 3 * E ≤ 108 * (Real.log (X : ℝ)) ^ 3 * E := by
      nlinarith only [hNB_cube, hE_nn]
    have hpos3 : (Real.log (X : ℝ)) ^ 3 ≠ 0 := by positivity
    have h2 : 108 * (Real.log (X : ℝ)) ^ 3 * E =
        108 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 := by
      dsimp [E]
      have hpow6 : (Real.log (X : ℝ)) ^ 6 = (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ 3 := by ring
      rw [hpow6]
      field_simp [hpos3]
    linarith
  have hdiag_part :
      10 * N_B ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) ≤
      92 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 := by
    have hNB_sq : N_B ^ 2 ≤ 9 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hNB_nn hNB_le 2
      linarith [show (3 * Real.log (X : ℝ)) ^ 2 = 9 * (Real.log (X : ℝ)) ^ 2 by ring]
    have hz_P2 : (z_strip : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4 - δ) := by
      have hz_fl : (z_strip : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := Nat.floor_le (by positivity)
      have hP2 := boxP2_le_rpow_quarter hX100
      calc (z_strip : ℝ) * (boxP2 X : ℝ)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hz_fl hP2 (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4 - δ) := by
            rw [← Real.rpow_add hX_pos]; congr 1; ring
    have h1 : 10 * N_B ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ) ≤
        90 * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) := by
      have hnn : 0 ≤ (z_strip : ℝ) * (boxP2 X : ℝ) := by positivity
      calc 10 * N_B ^ 2 * (z_strip : ℝ) * (boxP2 X : ℝ)
          = (10 * N_B ^ 2) * ((z_strip : ℝ) * (boxP2 X : ℝ)) := by ring
        _ ≤ (90 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) :=
            mul_le_mul (by linarith) hz_P2 hnn (by positivity)
        _ = 90 * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) := by ring
    have hlog5_le_rpow : 90 * (Real.log (X : ℝ)) ^ 5 ≤ 92 * (X : ℝ) ^ δ := by
      have h500 := hdiag_ev X hX_ge6
      have hlog_pos : 0 ≤ Real.log (X : ℝ) := by linarith
      have hle_add : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ) + 1) ^ 8 := by
        calc (Real.log (X : ℝ)) ^ 5
            ≤ (Real.log (X : ℝ) + 1) ^ 5 := pow_le_pow_left₀ hlog_pos (by linarith) 5
          _ ≤ (Real.log (X : ℝ) + 1) ^ 8 :=
              pow_le_pow_right₀ (by linarith) (by norm_num)
      have hrpow_nn : 0 ≤ (X : ℝ) ^ δ := by positivity
      linarith only [h500, hle_add, hrpow_nn]
    have hsplit34 : (X : ℝ) ^ ((3 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4 - δ) * (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hmul_rpow :
        90 * (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) ≤
        92 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [hsplit34]
      have hm := mul_le_mul_of_nonneg_right hlog5_le_rpow
        (Real.rpow_nonneg hX_pos.le ((3 : ℝ) / 4 - δ))
      linarith
    have hpos3 : 0 < (Real.log (X : ℝ)) ^ 3 := by positivity
    rw [le_div_iff₀ hpos3]
    have hm := mul_le_mul_of_nonneg_right h1 hpos3.le
    linarith [show 90 * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) * (Real.log (X : ℝ)) ^ 3 =
      90 * (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) by ring]
  have hsum200 :
      108 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 +
      92 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 =
      200 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 := by ring
  linarith only [hatom, hE_part, hdiag_part, hsum200]

/-- Full Term 2 upper bound combining the main Type II range `[z₂, floor(X^(1/2 - δ)) - 1]`
    and the Selberg `Λ^2` strip `[floor(X^(1/2 - δ)), sqrt X]`:
    `T2(f_A) - T2(f_B) <= C₂ * δ * (boxMainTerm X / log X)`. -/
theorem harman_term2_upper_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let H := Nat.floor ((X : ℝ) ^ (δ / 100))
        let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
        (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
          ∑ m ∈ roughSet (X / p) p,
            ((boxPrimeCount X (p * m) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * m))) ≤
        C₂ * δ * (boxMainTerm X / Real.log (X : ℝ)) := by
  rcases strip_upper_bound with ⟨C_s, hCs_pos, hstrip_all⟩
  refine ⟨C_s + 1, by linarith, fun δ hδ hδ_le => ?_⟩
  rcases hstrip_all δ hδ (by linarith : δ ≤ (1 : ℝ) / 100) with ⟨X₁, hX₁, hstrip⟩
  rcases harman_term2_main_bound δ hδ hδ_le with ⟨X₂, hX₂, hmain⟩
  rcases boxMainTerm_lower with ⟨X₃, hX₃, hbox_lo⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 8 0 (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000) with
    ⟨X₄, hX₄, hgap_ev⟩
  have hlog_ev : ∀ᶠ x : ℝ in Filter.atTop, 25600 / δ ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (25600 / δ)
  rcases Filter.eventually_atTop.mp hlog_ev with ⟨R₅, hR₅⟩
  set X₅ := max 100000 (Nat.ceil R₅)
  refine ⟨max X₁ (max X₂ (max X₃ (max X₄ X₅))),
    le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X₄ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hX_ge5 : X₅ ≤ X :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [log_X_ge_ten hX100]
  have hlog_big : 25600 / δ ≤ Real.log (X : ℝ) := by
    apply hR₅ (X : ℝ)
    calc R₅ ≤ (Nat.ceil R₅ : ℝ) := Nat.le_ceil R₅
      _ ≤ (X₅ : ℝ) := by exact_mod_cast le_max_right 100000 (Nat.ceil R₅)
      _ ≤ (X : ℝ) := by exact_mod_cast hX_ge5
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  -- Verify z₂ < z_strip <= Nat.sqrt X
  have hz₂_lt_strip : z₂ < z_strip := by
    have h8 : (8 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by simpa using hgap_ev X hX_ge4
    have h1 : (z₂ : ℝ) ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ ((2505 : ℝ) / 10000) * 8 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
      calc (X : ℝ) ^ ((2505 : ℝ) / 10000) * 8
          ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (X : ℝ) ^ ((2515 : ℝ) / 10000) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith)
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) := Real.one_le_rpow hX_ge1_r (by norm_num)
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (z_strip : ℝ) := Nat.sub_one_lt_floor _
    exact_mod_cast (by linarith : (z₂ : ℝ) < (z_strip : ℝ))
  have hstrip_le_sqrt : z_strip ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (z_strip : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      le_trans (Nat.floor_le (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith))
    have hsq : (z_strip : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have hr : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    rw [hr] at hsq
    have : ((z_strip * z_strip : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  -- Split [z₂, Nat.sqrt X] into [z₂, z_strip - 1] ∪ [z_strip, Nat.sqrt X]
  have hunion :
      (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime =
      ((Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime) ∪
      ((Finset.Icc z_strip (Nat.sqrt X)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hpz : p ≤ z_strip - 1
      · exact Or.inl ⟨⟨h1, hpz⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj :
      Disjoint ((Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime)
               ((Finset.Icc z_strip (Nat.sqrt X)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    omega
  change (∑ p ∈ (Finset.Icc z₂ (Nat.sqrt X)).filter Nat.Prime,
    ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m)) ≤ _
  rw [hunion, Finset.sum_union hdisj]
  have hmain_le :
      (∑ p ∈ (Finset.Icc z₂ (z_strip - 1)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m)) ≤
      δ * (boxMainTerm X / Real.log (X : ℝ)) := by
    have h1 := le_trans (le_abs_self _) (hmain X hX_ge2)
    have h2 : 200 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3 ≤
        δ * (boxMainTerm X / Real.log (X : ℝ)) := by
      have hlo := hbox_lo X hX_ge3
      have hdiv_lo :
          (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * (Real.log (X : ℝ)) ^ 2) ≤
          boxMainTerm X / Real.log (X : ℝ) := by
        have := div_le_div_of_nonneg_right hlo hlog_pos.le
        rwa [div_div, show 128 * Real.log (X : ℝ) * Real.log (X : ℝ) =
          128 * (Real.log (X : ℝ)) ^ 2 by ring] at this
      have hδ_log : 25600 ≤ δ * Real.log (X : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hlog_big hδ.le
        rwa [mul_div_cancel₀ _ hδ.ne'] at hm
      calc 200 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 3
          = (25600 / Real.log (X : ℝ)) *
              ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * (Real.log (X : ℝ)) ^ 2)) := by
            field_simp [hlog_pos.ne']; ring
        _ ≤ δ * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * (Real.log (X : ℝ)) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rwa [div_le_iff₀ hlog_pos]
        _ ≤ δ * (boxMainTerm X / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_lo hδ.le
    exact le_trans h1 h2
  have hstrip_le :
      (∑ p ∈ (Finset.Icc z_strip (Nat.sqrt X)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m)) ≤
      C_s * δ * (boxMainTerm X / Real.log (X : ℝ)) := by
    calc (∑ p ∈ (Finset.Icc z_strip (Nat.sqrt X)).filter Nat.Prime,
            ∑ m ∈ roughSet (X / p) p, harmanDiff X z₀ H (p * m))
        ≤ ∑ p ∈ (Finset.Icc z_strip (Nat.sqrt X)).filter Nat.Prime,
            ∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ) := by
          apply Finset.sum_le_sum; intro p _
          apply Finset.sum_le_sum; intro m _
          unfold harmanDiff
          linarith [boxRoughSeqPiecewise_nonneg X z₀ H (p * m)]
      _ ≤ C_s * δ * (boxMainTerm X / Real.log (X : ℝ)) := hstrip X hX_ge1
  linarith

end Term2MainAndFullAssembly

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
