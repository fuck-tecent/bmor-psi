import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs

open scoped BigOperators Classical
open Finset

namespace Chen1978

/-!
# Exact Buchstab Identity and Wu (2004) Weighted Inequalities (Lemmas 4.1 & 4.2)

Proves the exact one-step Buchstab identity `buchstab_step` for `Chen1978.siftCount`
and derives both Wu (2004) weighted inequalities (`lemma_4_1` and `lemma_4_2`) with
zero error terms, exploiting the fact that `ChenCore.siftPrimes N (d * e) z`
automatically excludes primes dividing `e`.
-/

/-- Sifting primes `p` in `[z₁, z₂)` with `2 < p` and `¬ p ∣ N * d`. -/
noncomputable def siftBand (N d : ℕ) (z₁ z₂ : ℝ) : Finset ℕ :=
  (ChenCore.siftPrimes N d z₂).filter (fun p => z₁ ≤ (p : ℝ))

lemma mem_siftPrimes {N d p : ℕ} {z : ℝ} :
    p ∈ ChenCore.siftPrimes N d z ↔ p.Prime ∧ 2 < p ∧ ¬ p ∣ N * d ∧ (p : ℝ) < z := by
  simp only [ChenCore.siftPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

lemma mem_siftBand {N d p : ℕ} {z₁ z₂ : ℝ} :
    p ∈ siftBand N d z₁ z₂ ↔
      p.Prime ∧ 2 < p ∧ ¬ p ∣ N * d ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂ := by
  simp only [siftBand, Finset.mem_filter, mem_siftPrimes]
  tauto

/-! ### Exact One-Step Buchstab Identity and Core Corollaries -/

/-- Exact 1-step Buchstab identity for `Chen1978.siftCount`. -/
theorem buchstab_step (N d : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    siftCount N d z₂ = siftCount N d z₁ -
      ∑ p ∈ siftBand N d z₁ z₂, siftCount N (d * p) (p : ℝ) := by
  unfold siftCount
  set I := (candSet N).filter (fun m => d ∣ m)
  set Q := ChenCore.siftPrimes N d z₁
  set P := ChenCore.siftPrimes N d z₂
  have hQP : Q ⊆ P := by
    intro p hp
    rcases mem_siftPrimes.mp hp with ⟨hpr, hp2, hnd, hlt⟩
    exact mem_siftPrimes.mpr ⟨hpr, hp2, hnd, lt_of_lt_of_le hlt hz⟩
  have hsdiff : P \ Q = siftBand N d z₁ z₂ := by
    ext p
    simp only [Finset.mem_sdiff, mem_siftPrimes, mem_siftBand, P, Q]
    constructor
    · rintro ⟨⟨hpr, hp2, hnd, hlt₂⟩, hnotQ⟩
      refine ⟨hpr, hp2, hnd, ?_, hlt₂⟩
      by_contra hnotge
      exact hnotQ ⟨hpr, hp2, hnd, lt_of_not_ge hnotge⟩
    · rintro ⟨hpr, hp2, hnd, hge₁, hlt₂⟩
      exact ⟨⟨hpr, hp2, hnd, hlt₂⟩, fun h => not_lt_of_ge hge₁ h.2.2.2⟩
  have hord : ∀ p ∈ P \ Q, ∀ q ∈ Q, q < p := by
    intro p hp q hq
    rw [hsdiff] at hp
    have h1 : (q : ℝ) < z₁ := (mem_siftPrimes.mp hq).2.2.2
    have h2 : z₁ ≤ (p : ℝ) := (mem_siftBand.mp hp).2.2.2.1
    exact_mod_cast lt_of_lt_of_le h1 h2
  rw [BuchstabSwitching.buchstab_identity I (fun _ => (1 : ℝ)) Q P hQP hord, hsdiff]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases mem_siftBand.mp hp with ⟨hpPrime, _, hpnd, _, hplt₂⟩
  have hnd_d : ¬ p ∣ d := fun h => hpnd (dvd_mul_of_dvd_right h N)
  have hcop : Nat.Coprime d p := (hpPrime.coprime_iff_not_dvd.mpr hnd_d).symm
  have hI : I.filter (fun m => p ∣ m) = (candSet N).filter (fun m => d * p ∣ m) := by
    ext m
    simp only [Finset.mem_filter, I, and_assoc]
    constructor
    · rintro ⟨hm, hdm, hpm⟩
      exact ⟨hm, hcop.mul_dvd_of_dvd_of_dvd hdm hpm⟩
    · rintro ⟨hm, hdpm⟩
      exact ⟨hm, dvd_trans (dvd_mul_right d p) hdpm, dvd_trans (dvd_mul_left p d) hdpm⟩
  have hP : P.filter (fun q => q < p) = ChenCore.siftPrimes N (d * p) (p : ℝ) := by
    ext q
    simp only [Finset.mem_filter, mem_siftPrimes, P]
    constructor
    · rintro ⟨⟨hqPrime, hq2, hqnd, _⟩, hqp⟩
      refine ⟨hqPrime, hq2, ?_, by exact_mod_cast hqp⟩
      rw [← mul_assoc, hqPrime.dvd_mul]
      rintro (h | h)
      · exact hqnd h
      · exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hqPrime hpPrime).mp h)
    · rintro ⟨hqPrime, hq2, hqnd, hqp⟩
      have hqp_nat : q < p := by exact_mod_cast hqp
      refine ⟨⟨hqPrime, hq2, ?_, lt_trans hqp hplt₂⟩, hqp_nat⟩
      intro h
      exact hqnd (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left h p)
  rw [hI, hP]

lemma siftCount_ge_sum_step (N d : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    ∑ p ∈ siftBand N d z₁ z₂, siftCount N (d * p) (p : ℝ) ≤ siftCount N d z₁ := by
  have h1 := buchstab_step N d hz
  have h2 := siftCount_nonneg N d z₂
  linarith

lemma siftCount_sub_eq_sum_step (N d : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    siftCount N d z₁ - siftCount N d z₂ =
      ∑ p ∈ siftBand N d z₁ z₂, siftCount N (d * p) (p : ℝ) := by
  linarith [buchstab_step N d hz]

lemma siftCount_mul_comm (N d₁ d₂ : ℕ) (z : ℝ) :
    siftCount N (d₁ * d₂) z = siftCount N (d₂ * d₁) z := by
  rw [mul_comm]

lemma siftCount_mul_right_comm (N d₁ d₂ d₃ : ℕ) (z : ℝ) :
    siftCount N (d₁ * d₂ * d₃) z = siftCount N (d₁ * d₃ * d₂) z := by
  rw [mul_right_comm]

lemma siftCount_mul_assoc (N d₁ d₂ d₃ : ℕ) (z : ℝ) :
    siftCount N (d₁ * d₂ * d₃) z = siftCount N (d₁ * (d₂ * d₃)) z := by
  rw [mul_assoc]

/-! ### Band Manipulation, Reindexing, and Buchstab Difference Lemmas -/

lemma siftBand_mul (N d e : ℕ) (a b : ℝ) :
    siftBand N (d * e) a b = (siftBand N d a b).filter (fun p => ¬ p ∣ e) := by
  ext p
  simp only [Finset.mem_filter, mem_siftBand]
  constructor
  · rintro ⟨hp, h2, hnd, hlo, hhi⟩
    rw [← mul_assoc, hp.dvd_mul] at hnd
    exact ⟨⟨hp, h2, fun h => hnd (Or.inl h), hlo, hhi⟩, fun h => hnd (Or.inr h)⟩
  · rintro ⟨⟨hp, h2, hnd, hlo, hhi⟩, hne⟩
    refine ⟨hp, h2, ?_, hlo, hhi⟩
    rw [← mul_assoc, hp.dvd_mul]
    rintro (h | h)
    · exact hnd h
    · exact hne h

lemma siftBand_mul_prime (N e p : ℕ) (hp : p.Prime) (a b : ℝ) :
    siftBand N (e * p) a b = (siftBand N e a b).filter (fun q => q ≠ p) := by
  rw [siftBand_mul]
  ext q
  simp only [Finset.mem_filter, mem_siftBand]
  constructor
  · rintro ⟨hq, hnd⟩
    exact ⟨hq, fun h => hnd (h ▸ dvd_refl p)⟩
  · rintro ⟨hq, hne⟩
    exact ⟨hq, fun h => hne ((Nat.prime_dvd_prime_iff_eq hq.1 hp).mp h)⟩

lemma siftBand_mul_prime_of_lt (N e p : ℕ) (hp : p.Prime) {a b : ℝ} (hpa : (p : ℝ) < a) :
    siftBand N (e * p) a b = siftBand N e a b := by
  rw [siftBand_mul_prime N e p hp a b]
  refine Finset.filter_true_of_mem fun q hq => ?_
  have hqa : a ≤ (q : ℝ) := (mem_siftBand.mp hq).2.2.2.1
  intro heq
  subst heq
  linarith

lemma siftBand_mul_prime_of_le (N e p : ℕ) (hp : p.Prime) {a b : ℝ} (hbp : b ≤ (p : ℝ)) :
    siftBand N (e * p) a b = siftBand N e a b := by
  rw [siftBand_mul_prime N e p hp a b]
  refine Finset.filter_true_of_mem fun q hq => ?_
  have hqb : (q : ℝ) < b := (mem_siftBand.mp hq).2.2.2.2
  intro heq
  subst heq
  linarith

lemma siftBand_mul_prime_left (N e p : ℕ) (hp : p.Prime) (b : ℝ) :
    siftBand N (e * p) (p : ℝ) b = (siftBand N e (p : ℝ) b).filter (p < ·) := by
  rw [siftBand_mul_prime N e p hp (p : ℝ) b]
  ext q
  simp only [Finset.mem_filter, mem_siftBand]
  constructor
  · rintro ⟨⟨hq, h2, hnd, hlo, hhi⟩, hne⟩
    have hle : p ≤ q := by exact_mod_cast hlo
    exact ⟨⟨hq, h2, hnd, hlo, hhi⟩, lt_of_le_of_ne hle hne.symm⟩
  · rintro ⟨hq, hlt⟩
    exact ⟨hq, hlt.ne'⟩

lemma siftBand_eq_filter_gt (N d : ℕ) {z₀ z : ℝ} {p : ℕ} (hp : z₀ ≤ (p : ℝ)) :
    (siftBand N d (p : ℝ) z).filter (p < ·) = (siftBand N d z₀ z).filter (p < ·) := by
  ext q
  simp only [Finset.mem_filter, mem_siftBand]
  constructor
  · rintro ⟨⟨hq, h2, hnd, hlo, hhi⟩, hlt⟩
    exact ⟨⟨hq, h2, hnd, hp.trans hlo, hhi⟩, hlt⟩
  · rintro ⟨⟨hq, h2, hnd, _, hhi⟩, hlt⟩
    have hlo : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlt.le
    exact ⟨⟨hq, h2, hnd, hlo, hhi⟩, hlt⟩

lemma siftBand_eq_filter_lt (N d : ℕ) {z₀ z : ℝ} {p : ℕ} (hp : (p : ℝ) ≤ z) :
    siftBand N d z₀ (p : ℝ) = (siftBand N d z₀ z).filter (· < p) := by
  ext q
  simp only [Finset.mem_filter, mem_siftBand]
  constructor
  · rintro ⟨hq, h2, hnd, hlo, hhi⟩
    exact ⟨⟨hq, h2, hnd, hlo, lt_of_lt_of_le hhi hp⟩, by exact_mod_cast hhi⟩
  · rintro ⟨⟨hq, h2, hnd, hlo, _⟩, hlt⟩
    exact ⟨hq, h2, hnd, hlo, by exact_mod_cast hlt⟩

/-- Exact Buchstab difference `siftCount N (d * e) p_lo - siftCount N (d * e) p_hi`
when `p_lo ∣ e` and no prime in `siftBand N d z₀ z₄` strictly between `p_lo` and `p_hi`
divides `e`. -/
lemma siftCount_diff_between (N d e p_lo p_hi : ℕ) {z₀ z₄ : ℝ}
    (hlo : z₀ ≤ (p_lo : ℝ)) (hhi : (p_hi : ℝ) ≤ z₄) (hlt : p_lo < p_hi)
    (hdvd_lo : p_lo ∣ e)
    (he : ∀ q ∈ siftBand N d z₀ z₄, p_lo < q → q < p_hi → ¬ q ∣ e) :
    siftCount N (d * e) (p_lo : ℝ) - siftCount N (d * e) (p_hi : ℝ) =
      ∑ q ∈ (siftBand N d z₀ z₄).filter (fun q => p_lo < q ∧ q < p_hi),
        siftCount N (d * e * q) (q : ℝ) := by
  rw [siftCount_sub_eq_sum_step N (d * e) (by exact_mod_cast hlt.le)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [siftBand_mul, Finset.mem_filter, mem_siftBand]
  constructor
  · rintro ⟨⟨hq, h2, hnd, hqlo, hqhi⟩, hqne⟩
    have hqge : p_lo ≤ q := by exact_mod_cast hqlo
    have hqne_lo : q ≠ p_lo := fun h => hqne (h ▸ hdvd_lo)
    exact ⟨⟨hq, h2, hnd, hlo.trans hqlo, lt_of_lt_of_le hqhi hhi⟩,
      lt_of_le_of_ne hqge hqne_lo.symm, by exact_mod_cast hqhi⟩
  · rintro ⟨⟨hq, h2, hnd, hqz₀, hqz₄⟩, hqlo, hqhi⟩
    have hqB : q ∈ siftBand N d z₀ z₄ := mem_siftBand.mpr ⟨hq, h2, hnd, hqz₀, hqz₄⟩
    exact ⟨⟨hq, h2, hnd, by exact_mod_cast hqlo.le, by exact_mod_cast hqhi⟩,
      he q hqB hqlo hqhi⟩

lemma siftBand_disjoint (N d : ℕ) (z₁ z₂ z₃ : ℝ) :
    Disjoint (siftBand N d z₁ z₂) (siftBand N d z₂ z₃) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
  have h1 : (p : ℝ) < z₂ := (mem_siftBand.mp hp₁).2.2.2.2
  have h2 : z₂ ≤ (p : ℝ) := (mem_siftBand.mp hp₂).2.2.2.1
  linarith

lemma siftBand_union (N d : ℕ) {z₁ z₂ z₃ : ℝ} (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) :
    siftBand N d z₁ z₃ = siftBand N d z₁ z₂ ∪ siftBand N d z₂ z₃ := by
  ext p
  simp only [Finset.mem_union, mem_siftBand]
  constructor
  · rintro ⟨hp, h2, hnd, hlo, hhi⟩
    by_cases h : (p : ℝ) < z₂
    · exact Or.inl ⟨hp, h2, hnd, hlo, h⟩
    · exact Or.inr ⟨hp, h2, hnd, le_of_not_gt h, hhi⟩
  · rintro (⟨hp, h2, hnd, hlo, hhi⟩ | ⟨hp, h2, hnd, hlo, hhi⟩)
    · exact ⟨hp, h2, hnd, hlo, lt_of_lt_of_le hhi h23⟩
    · exact ⟨hp, h2, hnd, h12.trans hlo, hhi⟩

lemma siftBand_filter_gt_of_mem_left (N d : ℕ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) {p : ℕ} (hp : p ∈ siftBand N d z₁ z₂) :
    (siftBand N d z₁ z₃).filter (p < ·) =
      (siftBand N d z₁ z₂).filter (p < ·) ∪ siftBand N d z₂ z₃ := by
  rw [siftBand_union N d h12 h23, Finset.filter_union]
  congr 1
  refine Finset.filter_true_of_mem fun q hq => ?_
  have h1 : (p : ℝ) < z₂ := (mem_siftBand.mp hp).2.2.2.2
  have h2 : z₂ ≤ (q : ℝ) := (mem_siftBand.mp hq).2.2.2.1
  exact_mod_cast lt_of_lt_of_le h1 h2

lemma siftBand_filter_gt_disjoint_right (N d : ℕ) (z₁ z₂ z₃ : ℝ) (p : ℕ) :
    Disjoint ((siftBand N d z₁ z₂).filter (p < ·)) (siftBand N d z₂ z₃) :=
  Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (siftBand_disjoint N d z₁ z₂ z₃)

lemma siftBand_filter_gt_of_mem_right (N d : ℕ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≤ z₂) {p : ℕ} (hp : p ∈ siftBand N d z₂ z₃) :
    (siftBand N d z₁ z₃).filter (p < ·) = (siftBand N d z₂ z₃).filter (p < ·) := by
  ext q
  simp only [Finset.mem_filter, mem_siftBand]
  have hp2 : z₂ ≤ (p : ℝ) := (mem_siftBand.mp hp).2.2.2.1
  constructor
  · rintro ⟨⟨hq, h2, hnd, _, hhi⟩, hlt⟩
    have hpq : (p : ℝ) < (q : ℝ) := by exact_mod_cast hlt
    exact ⟨⟨hq, h2, hnd, hp2.trans hpq.le, hhi⟩, hlt⟩
  · rintro ⟨⟨hq, h2, hnd, hlo, hhi⟩, hlt⟩
    exact ⟨⟨hq, h2, hnd, h12.trans hlo, hhi⟩, hlt⟩

private lemma sum_siftBand_split (N d : ℕ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (f : ℕ → ℝ) :
    ∑ p ∈ siftBand N d z₁ z₃, f p =
      ∑ p ∈ siftBand N d z₁ z₂, f p + ∑ p ∈ siftBand N d z₂ z₃, f p := by
  rw [siftBand_union N d h12 h23, Finset.sum_union (siftBand_disjoint N d z₁ z₂ z₃)]

private lemma sum2_siftBand_split (N d : ℕ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (f : ℕ → ℕ → ℝ) :
    (∑ p₁ ∈ siftBand N d z₁ z₃, ∑ p₂ ∈ (siftBand N d z₁ z₃).filter (p₁ < ·), f p₁ p₂) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·), f p₁ p₂) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃, f p₁ p₂) +
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·), f p₁ p₂) := by
  rw [sum_siftBand_split N d h12 h23]
  have hL :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₃).filter (p₁ < ·), f p₁ p₂) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·), f p₁ p₂) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃, f p₁ p₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [siftBand_filter_gt_of_mem_left N d h12 h23 hp₁,
      Finset.sum_union (siftBand_filter_gt_disjoint_right N d z₁ z₂ z₃ p₁)]
  have hR :
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₁ z₃).filter (p₁ < ·), f p₁ p₂) =
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·), f p₁ p₂) :=
    Finset.sum_congr rfl fun p₁ hp₁ => by
      rw [siftBand_filter_gt_of_mem_right N d h12 hp₁]
  rw [hL, hR]

private lemma sum3_siftBand_split (N d : ℕ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p₁ ∈ siftBand N d z₁ z₃, ∑ p₂ ∈ (siftBand N d z₁ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₃).filter (p₂ < ·), f p₁ p₂ p₃) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·), f p₁ p₂ p₃) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃, f p₁ p₂ p₃) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·), f p₁ p₂ p₃) +
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·), f p₁ p₂ p₃) := by
  rw [sum2_siftBand_split N d h12 h23]
  have hA :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₃).filter (p₂ < ·), f p₁ p₂ p₃) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·), f p₁ p₂ p₃) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃, f p₁ p₂ p₃) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [siftBand_filter_gt_of_mem_left N d h12 h23 (Finset.mem_filter.mp hp₂).1,
      Finset.sum_union (siftBand_filter_gt_disjoint_right N d z₁ z₂ z₃ p₂)]
  have hB :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
        ∑ p₃ ∈ (siftBand N d z₁ z₃).filter (p₂ < ·), f p₁ p₂ p₃) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·), f p₁ p₂ p₃) :=
    Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ hp₂ => by
      rw [siftBand_filter_gt_of_mem_right N d h12 hp₂]
  have hC :
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₃).filter (p₂ < ·), f p₁ p₂ p₃) =
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·), f p₁ p₂ p₃) :=
    Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ hp₂ => by
      rw [siftBand_filter_gt_of_mem_right N d h12 (Finset.mem_filter.mp hp₂).1]
  rw [hA, hB, hC]

private lemma sum4_siftBand_split (N d : ℕ) {z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p₁ ∈ siftBand N d z₁ z₃, ∑ p₂ ∈ (siftBand N d z₁ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₁ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₁ z₂).filter (p₃ < ·), f p₁ p₂ p₃ p₄) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·),
        ∑ p₄ ∈ siftBand N d z₂ z₃, f p₁ p₂ p₃ p₄) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃,
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) +
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) := by
  rw [sum3_siftBand_split N d h12 h23]
  have hA :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₁ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₁ z₂).filter (p₃ < ·), f p₁ p₂ p₃ p₄) +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₁ z₂).filter (p₂ < ·),
        ∑ p₄ ∈ siftBand N d z₂ z₃, f p₁ p₂ p₃ p₄) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
    rw [siftBand_filter_gt_of_mem_left N d h12 h23 (Finset.mem_filter.mp hp₃).1,
      Finset.sum_union (siftBand_filter_gt_disjoint_right N d z₁ z₂ z₃ p₃)]
  have hB :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃,
        ∑ p₄ ∈ (siftBand N d z₁ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃,
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun p₃ hp₃ => by
        rw [siftBand_filter_gt_of_mem_right N d h12 hp₃]
  have hC :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₁ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) =
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun p₃ hp₃ => by
        rw [siftBand_filter_gt_of_mem_right N d h12 (Finset.mem_filter.mp hp₃).1]
  have hD :
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₁ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) =
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·), f p₁ p₂ p₃ p₄) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun p₃ hp₃ => by
        rw [siftBand_filter_gt_of_mem_right N d h12 (Finset.mem_filter.mp hp₃).1]
  rw [hA, hB, hC, hD]

private lemma sum_filter_lt_swap (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ b ∈ S, ∑ a ∈ S.filter (· < b), f a b =
      ∑ a ∈ S, ∑ b ∈ S.filter (a < ·), f a b := by
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

private lemma sum_filter_between_swap_inner (S : Finset ℕ) (a : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ c ∈ S.filter (a < ·), ∑ b ∈ S.filter (fun b => a < b ∧ b < c), g b c =
      ∑ b ∈ S.filter (a < ·), ∑ c ∈ S.filter (b < ·), g b c := by
  simp only [Finset.sum_filter]
  have hL :
      (∑ c ∈ S, if a < c then ∑ b ∈ S, if a < b ∧ b < c then g b c else 0 else 0) =
      (∑ c ∈ S, ∑ b ∈ S, if a < b ∧ b < c then g b c else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hac
    · rfl
    · symm
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · exact absurd (lt_trans h.1 h.2) hac
      · rfl
  have hR :
      (∑ b ∈ S, if a < b then ∑ c ∈ S, if b < c then g b c else 0 else 0) =
      (∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then g b c else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · exact Finset.sum_congr rfl fun c _ => by simp [hab]
    · symm
      refine Finset.sum_eq_zero fun c _ => by simp [hab]
  rw [hL, hR, Finset.sum_comm]

/-! ### Master Buchstab Stepping Lemmas -/

private lemma prime_not_dvd_prime_of_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    ¬ q ∣ p :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)

private lemma siftCount_ge_sum_gt (N d m a : ℕ) {z_lo z_hi : ℝ}
    (ha : a ∈ siftBand N d z_lo z_hi)
    (hm : ∀ q ∈ siftBand N d z_lo z_hi, a < q → ¬ q ∣ m) :
    ∑ b ∈ (siftBand N d z_lo z_hi).filter (a < ·), siftCount N (d * m * a * b) (b : ℝ) ≤
      siftCount N (d * m * a) (a : ℝ) := by
  have ha_lo : z_lo ≤ (a : ℝ) := (mem_siftBand.mp ha).2.2.2.1
  have ha_hi : (a : ℝ) ≤ z_hi := (mem_siftBand.mp ha).2.2.2.2.le
  have ha_pr : a.Prime := (mem_siftBand.mp ha).1
  have hband : siftBand N (d * m * a) (a : ℝ) z_hi = (siftBand N d z_lo z_hi).filter (a < ·) := by
    rw [siftBand_mul_prime_left N (d * m) a ha_pr z_hi, siftBand_mul, Finset.filter_comm,
      siftBand_eq_filter_gt N d ha_lo]
    exact Finset.filter_true_of_mem fun q hq =>
      hm q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  rw [← hband]
  exact siftCount_ge_sum_step N (d * m * a) ha_hi

private lemma sum_diff_buchstab_inner (N d m a : ℕ) {z_lo z_hi : ℝ}
    (ha : a ∈ siftBand N d z_lo z_hi)
    (hm : ∀ q ∈ siftBand N d z_lo z_hi, a < q → ¬ q ∣ m) :
    ∑ c ∈ (siftBand N d z_lo z_hi).filter (a < ·),
      (siftCount N (d * m * a * c) (a : ℝ) - siftCount N (d * m * a * c) (c : ℝ)) =
    ∑ b ∈ (siftBand N d z_lo z_hi).filter (a < ·),
      ∑ c ∈ (siftBand N d z_lo z_hi).filter (b < ·),
        siftCount N (d * m * a * b * c) (b : ℝ) := by
  have ha_lo : z_lo ≤ (a : ℝ) := (mem_siftBand.mp ha).2.2.2.1
  have hstep :
      ∑ c ∈ (siftBand N d z_lo z_hi).filter (a < ·),
        (siftCount N (d * m * a * c) (a : ℝ) - siftCount N (d * m * a * c) (c : ℝ)) =
      ∑ c ∈ (siftBand N d z_lo z_hi).filter (a < ·),
        ∑ b ∈ (siftBand N d z_lo z_hi).filter (fun b => a < b ∧ b < c),
          siftCount N (d * m * a * b * c) (b : ℝ) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rcases Finset.mem_filter.mp hc with ⟨hcB, hac⟩
    have hc_hi : (c : ℝ) ≤ z_hi := (mem_siftBand.mp hcB).2.2.2.2.le
    have hc_pr : c.Prime := (mem_siftBand.mp hcB).1
    have hEq : d * m * a * c = d * (m * a * c) := by ring
    rw [hEq]
    have hdiff := siftCount_diff_between N d (m * a * c) a c ha_lo hc_hi hac
      (dvd_mul_of_dvd_left (dvd_mul_left a m) c) (fun q hq haq hqc => by
        have hq_pr : q.Prime := (mem_siftBand.mp hq).1
        have ha_pr : a.Prime := (mem_siftBand.mp ha).1
        rw [hq_pr.dvd_mul, hq_pr.dvd_mul]
        rintro ((h | h) | h)
        · exact hm q hq haq h
        · exact haq.ne' ((Nat.prime_dvd_prime_iff_eq hq_pr ha_pr).mp h)
        · exact hqc.ne ((Nat.prime_dvd_prime_iff_eq hq_pr hc_pr).mp h))
    rw [hdiff]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ring
  rw [hstep]
  exact sum_filter_between_swap_inner (siftBand N d z_lo z_hi) a
    (fun b c => siftCount N (d * m * a * b * c) (b : ℝ))

/-! ### Single-Band Buchstab Ladder -/

private noncomputable def bandSift1 (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ siftBand N d a b, siftCount N (d * p) (p : ℝ)

private noncomputable def bandPairLo (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    siftCount N (d * p₁ * p₂) (p₁ : ℝ)

private noncomputable def bandPairHi (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    siftCount N (d * p₁ * p₂) (p₂ : ℝ)

private noncomputable def bandTripleMid (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    ∑ p₃ ∈ (siftBand N d a b).filter (p₂ < ·),
      siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

private noncomputable def bandTripleHi (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    ∑ p₃ ∈ (siftBand N d a b).filter (p₂ < ·),
      siftCount N (d * p₁ * p₂ * p₃) (p₃ : ℝ)

private noncomputable def bandQuadMid (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    ∑ p₃ ∈ (siftBand N d a b).filter (p₂ < ·),
      ∑ p₄ ∈ (siftBand N d a b).filter (p₃ < ·),
        siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)

private noncomputable def bandQuadHi (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    ∑ p₃ ∈ (siftBand N d a b).filter (p₂ < ·),
      ∑ p₄ ∈ (siftBand N d a b).filter (p₃ < ·),
        siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₄ : ℝ)

private noncomputable def bandQuintMid (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    ∑ p₃ ∈ (siftBand N d a b).filter (p₂ < ·),
      ∑ p₄ ∈ (siftBand N d a b).filter (p₃ < ·),
        ∑ p₅ ∈ (siftBand N d a b).filter (p₄ < ·),
          siftCount N (d * p₁ * p₂ * p₃ * p₄ * p₅) (p₄ : ℝ)

private noncomputable def bandQuintHi (N d : ℕ) (a b : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ (siftBand N d a b).filter (p₁ < ·),
    ∑ p₃ ∈ (siftBand N d a b).filter (p₂ < ·),
      ∑ p₄ ∈ (siftBand N d a b).filter (p₃ < ·),
        ∑ p₅ ∈ (siftBand N d a b).filter (p₄ < ·),
          siftCount N (d * p₁ * p₂ * p₃ * p₄ * p₅) (p₅ : ℝ)

private lemma bandSift1_eq_sum_sub_bandPairLo (N d : ℕ) (a b : ℝ) :
    bandSift1 N d a b =
      (∑ p ∈ siftBand N d a b, siftCount N (d * p) a) - bandPairLo N d a b := by
  unfold bandSift1 bandPairLo
  have hswap := sum_filter_lt_swap (siftBand N d a b)
    (fun p₁ p₂ => siftCount N (d * p₁ * p₂) (p₁ : ℝ))
  rw [← hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlo : a ≤ (p : ℝ) := (mem_siftBand.mp hp).2.2.2.1
  have hhi : (p : ℝ) ≤ b := (mem_siftBand.mp hp).2.2.2.2.le
  have hpr : p.Prime := (mem_siftBand.mp hp).1
  rw [buchstab_step N (d * p) hlo, siftBand_mul_prime_of_le N d p hpr le_rfl,
    siftBand_eq_filter_lt N d hhi]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  exact siftCount_mul_right_comm N d p q (q : ℝ)

private lemma bandPairHi_le_bandSift1 (N d : ℕ) (a b : ℝ) :
    bandPairHi N d a b ≤ bandSift1 N d a b := by
  unfold bandPairHi bandSift1
  refine Finset.sum_le_sum fun p₁ hp₁ => ?_
  simpa only [mul_one] using
    siftCount_ge_sum_gt N d 1 p₁ hp₁ (fun q hq _ => (mem_siftBand.mp hq).1.not_dvd_one)

private lemma bandTripleHi_le_bandPairHi (N d : ℕ) (a b : ℝ) :
    bandTripleHi N d a b ≤ bandPairHi N d a b := by
  unfold bandTripleHi bandPairHi
  refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  exact siftCount_ge_sum_gt N d p₁ p₂ hp₂B fun q hq h2q =>
    prime_not_dvd_prime_of_ne (mem_siftBand.mp hq).1 (mem_siftBand.mp hp₁).1
      (lt_trans h12 h2q).ne'

private lemma bandQuadHi_le_bandTripleHi (N d : ℕ) (a b : ℝ) :
    bandQuadHi N d a b ≤ bandTripleHi N d a b := by
  unfold bandQuadHi bandTripleHi
  refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
    Finset.sum_le_sum fun p₃ hp₃ => ?_
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨hp₃B, h23⟩
  have hstep := siftCount_ge_sum_gt N d (p₁ * p₂) p₃ hp₃B fun q hq h3q => by
    have hq_pr := (mem_siftBand.mp hq).1
    rw [hq_pr.dvd_mul]
    rintro (h | h)
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₁).1
        (lt_trans (lt_trans h12 h23) h3q).ne' h
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₂B).1
        (lt_trans h23 h3q).ne' h
  simpa only [mul_assoc] using hstep

private lemma bandQuintHi_le_bandQuadHi (N d : ℕ) (a b : ℝ) :
    bandQuintHi N d a b ≤ bandQuadHi N d a b := by
  unfold bandQuintHi bandQuadHi
  refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
    Finset.sum_le_sum fun p₃ hp₃ => Finset.sum_le_sum fun p₄ hp₄ => ?_
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨hp₃B, h23⟩
  rcases Finset.mem_filter.mp hp₄ with ⟨hp₄B, h34⟩
  have hstep := siftCount_ge_sum_gt N d (p₁ * p₂ * p₃) p₄ hp₄B fun q hq h4q => by
    have hq_pr := (mem_siftBand.mp hq).1
    rw [hq_pr.dvd_mul, hq_pr.dvd_mul]
    rintro ((h | h) | h)
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₁).1
        (lt_trans (lt_trans (lt_trans h12 h23) h34) h4q).ne' h
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₂B).1
        (lt_trans (lt_trans h23 h34) h4q).ne' h
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₃B).1
        (lt_trans h34 h4q).ne' h
  simpa only [mul_assoc] using hstep

private lemma bandPairLo_sub_bandPairHi (N d : ℕ) (a b : ℝ) :
    bandPairLo N d a b - bandPairHi N d a b = bandTripleMid N d a b := by
  unfold bandPairLo bandPairHi bandTripleMid
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [← Finset.sum_sub_distrib]
  simpa only [mul_one] using
    sum_diff_buchstab_inner N d 1 p₁ hp₁ (fun q hq _ => (mem_siftBand.mp hq).1.not_dvd_one)

private lemma bandTripleMid_sub_bandTripleHi (N d : ℕ) (a b : ℝ) :
    bandTripleMid N d a b - bandTripleHi N d a b = bandQuadMid N d a b := by
  unfold bandTripleMid bandTripleHi bandQuadMid
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [← Finset.sum_sub_distrib]
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  exact sum_diff_buchstab_inner N d p₁ p₂ hp₂B fun q hq h2q =>
    prime_not_dvd_prime_of_ne (mem_siftBand.mp hq).1 (mem_siftBand.mp hp₁).1
      (lt_trans h12 h2q).ne'

private lemma bandQuadMid_sub_bandQuadHi (N d : ℕ) (a b : ℝ) :
    bandQuadMid N d a b - bandQuadHi N d a b = bandQuintMid N d a b := by
  unfold bandQuadMid bandQuadHi bandQuintMid
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  rw [← Finset.sum_sub_distrib]
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨hp₃B, h23⟩
  have h := sum_diff_buchstab_inner N d (p₁ * p₂) p₃ hp₃B fun q hq h3q => by
    have hq_pr := (mem_siftBand.mp hq).1
    rw [hq_pr.dvd_mul]
    rintro (h | h)
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₁).1
        (lt_trans (lt_trans h12 h23) h3q).ne' h
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₂B).1
        (lt_trans h23 h3q).ne' h
  simpa only [mul_assoc] using h

/-! ### Wu (2004) Lemma 4.1 -/

noncomputable def Omega1 (N d : ℕ) (z₀ : ℝ) : ℝ :=
  2 * siftCount N d z₀

noncomputable def Omega2 (N d : ℕ) (z₀ z₄ : ℝ) : ℝ :=
  ∑ p ∈ siftBand N d z₀ z₄, siftCount N (d * p) z₀

noncomputable def Omega3 (N d : ℕ) (z₀ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₄,
    ∑ p₂ ∈ (siftBand N d z₀ z₄).filter (p₁ < ·),
      ∑ p₃ ∈ (siftBand N d z₀ z₄).filter (p₂ < ·),
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

/-- Exact Wu (2004) Lemma 4.1 (first weighted inequality) with zero error term. -/
theorem lemma_4_1 (N d : ℕ) {z₀ z₄ : ℝ} (hz : z₀ ≤ z₄) :
    2 * siftCount N d z₄ ≤ Omega1 N d z₀ - Omega2 N d z₀ z₄ + Omega3 N d z₀ z₄ := by
  have h1 : siftCount N d z₄ = siftCount N d z₀ - bandSift1 N d z₀ z₄ :=
    buchstab_step N d hz
  have h2 : bandSift1 N d z₀ z₄ = Omega2 N d z₀ z₄ - bandPairLo N d z₀ z₄ :=
    bandSift1_eq_sum_sub_bandPairLo N d z₀ z₄
  have h3 : bandPairHi N d z₀ z₄ ≤ bandSift1 N d z₀ z₄ :=
    bandPairHi_le_bandSift1 N d z₀ z₄
  have h4 : bandPairLo N d z₀ z₄ - bandPairHi N d z₀ z₄ = Omega3 N d z₀ z₄ :=
    bandPairLo_sub_bandPairHi N d z₀ z₄
  unfold Omega1
  linarith

/-! ### Wu (2004) Lemma 4.2 Definitions (`Gamma1` .. `Gamma21`) -/

noncomputable def Gamma1 (N d : ℕ) (z₀ z₁ : ℝ) : ℝ :=
  4 * siftCount N d z₀ + siftCount N d z₁

noncomputable def Gamma2 (N d : ℕ) (z₀ z₄ : ℝ) : ℝ :=
  ∑ p ∈ siftBand N d z₀ z₄, siftCount N (d * p) z₀

noncomputable def Gamma3 (N d : ℕ) (z₀ z₂ : ℝ) : ℝ :=
  ∑ p ∈ siftBand N d z₀ z₂, siftCount N (d * p) z₀

noncomputable def Gamma4 (N d : ℕ) (z₀ z₃ : ℝ) : ℝ :=
  ∑ p ∈ siftBand N d z₀ z₃, siftCount N (d * p) z₀

noncomputable def Gamma5 (N d : ℕ) (z₀ z₂ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₂,
    ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
      siftCount N (d * p₁ * p₂) z₀

noncomputable def Gamma6 (N d : ℕ) (z₀ z₁ z₂ z₃ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ siftBand N d z₂ z₃,
      siftCount N (d * p₁ * p₂) z₀

noncomputable def Gamma7 (N d : ℕ) (z₀ z₁ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
      siftCount N (d * p₁ * p₂) (p₁ : ℝ)

noncomputable def Gamma8 (N d : ℕ) (z₀ z₁ z₂ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ siftBand N d z₁ z₂,
      siftCount N (d * p₁ * p₂) (p₁ : ℝ)

noncomputable def Gamma9 (N d : ℕ) (z₁ z₃ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₁ z₃,
    ∑ p₂ ∈ (siftBand N d z₁ z₃).filter (p₁ < ·),
      ∑ p₃ ∈ (siftBand N d z₁ z₃).filter (p₂ < ·),
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma10 (N d : ℕ) (z₁ z₂ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₁ z₂,
    ∑ p₂ ∈ (siftBand N d z₁ z₂).filter (p₁ < ·),
      ∑ p₃ ∈ siftBand N d z₂ z₄,
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma11 (N d : ℕ) (z₁ z₂ z₃ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₁ z₂,
    ∑ p₂ ∈ siftBand N d z₂ z₃,
      ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma12 (N d : ℕ) (z₀ z₁ z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
      ∑ p₃ ∈ siftBand N d z₃ z₄,
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma13 (N d : ℕ) (z₀ z₁ z₂ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ siftBand N d z₁ z₂,
      ∑ p₃ ∈ siftBand N d z₂ z₄,
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma14 (N d : ℕ) (z₀ z₁ z₂ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ siftBand N d z₂ z₄,
      ∑ p₃ ∈ (siftBand N d z₂ z₄).filter (p₂ < ·),
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma15 (N d : ℕ) (z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₁ z₂,
    ∑ p₂ ∈ siftBand N d z₂ z₃,
      ∑ p₃ ∈ siftBand N d z₃ z₄,
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

noncomputable def Gamma16 (N d : ℕ) (z₂ z₃ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₂ z₃,
    ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
      ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₂ z₃).filter (p₃ < ·),
          siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)

noncomputable def Gamma17 (N d : ℕ) (z₂ z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₂ z₃,
    ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
      ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
        ∑ p₄ ∈ siftBand N d z₃ z₄,
          siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)

noncomputable def Gamma18 (N d : ℕ) (z₂ z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₂ z₃,
    ∑ p₂ ∈ (siftBand N d z₂ z₃).filter (p₁ < ·),
      ∑ p₃ ∈ siftBand N d z₃ z₄,
        ∑ p₄ ∈ (siftBand N d z₃ z₄).filter (p₃ < ·),
          siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)

noncomputable def Gamma19 (N d : ℕ) (z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₁ z₂,
    ∑ p₂ ∈ siftBand N d z₃ z₄,
      ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₃ z₄).filter (p₃ < ·),
          siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)

noncomputable def Gamma20 (N d : ℕ) (z₂ z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₂ z₃,
    ∑ p₂ ∈ siftBand N d z₃ z₄,
      ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₃ z₄).filter (p₃ < ·),
          ∑ p₅ ∈ (siftBand N d z₃ z₄).filter (p₄ < ·),
            siftCount N (d * p₁ * p₂ * p₃ * p₄ * p₅) (p₄ : ℝ)

noncomputable def Gamma21 (N d : ℕ) (z₃ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₃ z₄,
    ∑ p₂ ∈ (siftBand N d z₃ z₄).filter (p₁ < ·),
      ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
        ∑ p₄ ∈ (siftBand N d z₃ z₄).filter (p₃ < ·),
          ∑ p₅ ∈ (siftBand N d z₃ z₄).filter (p₄ < ·),
            ∑ p₆ ∈ (siftBand N d z₃ z₄).filter (p₅ < ·),
              siftCount N (d * p₁ * p₂ * p₃ * p₄ * p₅ * p₆) (p₅ : ℝ)

/-! ### Helper Lemmas for Wu (2004) Lemma 4.2 -/

private lemma bandQuintMid_sub_bandQuintHi (N d : ℕ) (a b : ℝ) :
    bandQuintMid N d a b - bandQuintHi N d a b = Gamma21 N d a b := by
  unfold bandQuintMid bandQuintHi Gamma21
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₄ hp₄ => ?_
  rw [← Finset.sum_sub_distrib]
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨hp₃B, h23⟩
  rcases Finset.mem_filter.mp hp₄ with ⟨hp₄B, h34⟩
  have h := sum_diff_buchstab_inner N d (p₁ * p₂ * p₃) p₄ hp₄B fun q hq h4q => by
    have hq_pr := (mem_siftBand.mp hq).1
    rw [hq_pr.dvd_mul, hq_pr.dvd_mul]
    rintro ((h | h) | h)
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₁).1
        (lt_trans (lt_trans (lt_trans h12 h23) h34) h4q).ne' h
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₂B).1
        (lt_trans (lt_trans h23 h34) h4q).ne' h
    · exact prime_not_dvd_prime_of_ne hq_pr (mem_siftBand.mp hp₃B).1
        (lt_trans h34 h4q).ne' h
  simpa only [mul_assoc] using h

private noncomputable def E4_sum (N d : ℕ) (z₀ z₁ z₂ z₃ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₁,
    ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
      ∑ p₃ ∈ siftBand N d z₂ z₃,
        siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ)

private noncomputable def E5_sum (N d : ℕ) (z₀ z₂ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₂,
    ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
      ∑ p₃ ∈ (siftBand N d z₀ z₂).filter (p₂ < ·),
        siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ)

private noncomputable def crossLo (N d : ℕ) (a b c e : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ siftBand N d c e, siftCount N (d * p₁ * p₂) (p₁ : ℝ)

private noncomputable def crossHi (N d : ℕ) (a b c e : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d a b, ∑ p₂ ∈ siftBand N d c e, siftCount N (d * p₁ * p₂) (p₂ : ℝ)

private noncomputable def D3_sum (N d : ℕ) (z₀ z₂ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₂,
    ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
      ∑ p₃ ∈ siftBand N d z₂ z₄,
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

private noncomputable def D4_sum (N d : ℕ) (z₀ z₂ z₄ : ℝ) : ℝ :=
  ∑ p₁ ∈ siftBand N d z₀ z₂,
    ∑ p₂ ∈ siftBand N d z₂ z₄,
      ∑ p₃ ∈ (siftBand N d z₂ z₄).filter (p₂ < ·),
        siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)

/-- Wu (2004) equation (4.6). -/
private lemma wu_eq_4_6 (N d : ℕ) {z₀ z₂ z₄ : ℝ} (h02 : z₀ ≤ z₂) (h24 : z₂ ≤ z₄) :
    2 * siftCount N d z₄ =
      2 * siftCount N d z₀ - bandSift1 N d z₀ z₄ - Gamma3 N d z₀ z₂ +
        bandPairLo N d z₀ z₂ - bandSift1 N d z₂ z₄ := by
  have h1 : siftCount N d z₄ = siftCount N d z₀ - bandSift1 N d z₀ z₄ :=
    buchstab_step N d (h02.trans h24)
  have h2 : bandSift1 N d z₀ z₄ = bandSift1 N d z₀ z₂ + bandSift1 N d z₂ z₄ :=
    sum_siftBand_split N d h02 h24 _
  have h3 : bandSift1 N d z₀ z₂ = Gamma3 N d z₀ z₂ - bandPairLo N d z₀ z₂ :=
    bandSift1_eq_sum_sub_bandPairLo N d z₀ z₂
  linarith

/-- Auxiliary expansion for the `(B_{0,1}, B_{2,3})` cross term in Wu (4.8). -/
private lemma crossLo_eq_Gamma6_sub_E4 (N d : ℕ) {z₀ z₁ z₂ z₃ : ℝ} (h12 : z₁ ≤ z₂) :
    crossLo N d z₀ z₁ z₂ z₃ = Gamma6 N d z₀ z₁ z₂ z₃ - E4_sum N d z₀ z₁ z₂ z₃ := by
  unfold crossLo Gamma6 E4_sum
  rw [Finset.sum_comm]
  have hG6 :
      (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₃ ∈ siftBand N d z₂ z₃, siftCount N (d * p₁ * p₃) z₀) =
      (∑ p₃ ∈ siftBand N d z₂ z₃, ∑ p₁ ∈ siftBand N d z₀ z₁, siftCount N (d * p₃ * p₁) z₀) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₁ _ =>
      siftCount_mul_right_comm N d p₁ p₃ z₀
  have hE4 :
      (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃, siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ)) =
      (∑ p₃ ∈ siftBand N d z₂ z₃, ∑ p₁ ∈ siftBand N d z₀ z₁,
        ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
          siftCount N (d * p₃ * p₁ * p₂) (p₁ : ℝ)) := by
    calc
      (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
          ∑ p₃ ∈ siftBand N d z₂ z₃, siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ))
          = ∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₃ ∈ siftBand N d z₂ z₃,
              ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
                siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₃ ∈ siftBand N d z₂ z₃, ∑ p₁ ∈ siftBand N d z₀ z₁,
            ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
              siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ) := Finset.sum_comm
      _ = ∑ p₃ ∈ siftBand N d z₂ z₃, ∑ p₁ ∈ siftBand N d z₀ z₁,
            ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
              siftCount N (d * p₃ * p₁ * p₂) (p₁ : ℝ) :=
            Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₁ _ =>
              Finset.sum_congr rfl fun p₂ _ => by congr 1; ring
  rw [hG6, hE4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  have hp₃_pr : p₃.Prime := (mem_siftBand.mp hp₃).1
  have h1p₃ : z₁ ≤ (p₃ : ℝ) := h12.trans (mem_siftBand.mp hp₃).2.2.2.1
  have hband : siftBand N (d * p₃) z₀ z₁ = siftBand N d z₀ z₁ :=
    siftBand_mul_prime_of_le N d p₃ hp₃_pr h1p₃
  have hstep := bandSift1_eq_sum_sub_bandPairLo N (d * p₃) z₀ z₁
  unfold bandSift1 bandPairLo at hstep
  rw [hband] at hstep
  calc
    (∑ p₁ ∈ siftBand N d z₀ z₁, siftCount N (d * p₁ * p₃) (p₁ : ℝ))
        = ∑ p₁ ∈ siftBand N d z₀ z₁, siftCount N (d * p₃ * p₁) (p₁ : ℝ) :=
          Finset.sum_congr rfl fun p₁ _ => siftCount_mul_right_comm N d p₁ p₃ (p₁ : ℝ)
    _ = _ := hstep

/-- Wu (2004) equation (4.8). -/
private lemma wu_eq_4_8 (N d : ℕ) {z₀ z₁ z₂ z₃ z₄ : ℝ}
    (h01 : z₀ ≤ z₁) (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (h34 : z₃ ≤ z₄) :
    siftCount N d z₄ =
      siftCount N d z₀ - Gamma4 N d z₀ z₃ + Gamma6 N d z₀ z₁ z₂ z₃ +
        Gamma7 N d z₀ z₁ + Gamma8 N d z₀ z₁ z₂ - bandSift1 N d z₃ z₄ +
        bandPairLo N d z₁ z₃ - E4_sum N d z₀ z₁ z₂ z₃ := by
  have h03 : z₀ ≤ z₃ := (h01.trans h12).trans h23
  have h13 : z₁ ≤ z₃ := h12.trans h23
  have h1 : siftCount N d z₄ = siftCount N d z₀ - bandSift1 N d z₀ z₄ :=
    buchstab_step N d (h03.trans h34)
  have h2 : bandSift1 N d z₀ z₄ = bandSift1 N d z₀ z₃ + bandSift1 N d z₃ z₄ :=
    sum_siftBand_split N d h03 h34 _
  have h3 : bandSift1 N d z₀ z₃ = Gamma4 N d z₀ z₃ - bandPairLo N d z₀ z₃ :=
    bandSift1_eq_sum_sub_bandPairLo N d z₀ z₃
  have h4 : bandPairLo N d z₀ z₃ =
      Gamma7 N d z₀ z₁ + Gamma8 N d z₀ z₁ z₂ + crossLo N d z₀ z₁ z₂ z₃ +
        bandPairLo N d z₁ z₃ := by
    unfold bandPairLo Gamma7 Gamma8 crossLo
    rw [sum2_siftBand_split N d h01 h13]
    have hmid :
        (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ siftBand N d z₁ z₃,
          siftCount N (d * p₁ * p₂) (p₁ : ℝ)) =
        (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ siftBand N d z₁ z₂,
          siftCount N (d * p₁ * p₂) (p₁ : ℝ)) +
        (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ siftBand N d z₂ z₃,
          siftCount N (d * p₁ * p₂) (p₁ : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p₁ _ => sum_siftBand_split N d h12 h23 _
    linarith
  have h5 := crossLo_eq_Gamma6_sub_E4 N d (z₀ := z₀) (z₃ := z₃) h12
  linarith

/-- Auxiliary expansion `bandPairLo N d z₀ z₂ = Gamma5 - E5` for Wu (4.9). -/
private lemma bandPairLo_eq_Gamma5_sub_E5 (N d : ℕ) (z₀ z₂ : ℝ) :
    bandPairLo N d z₀ z₂ = Gamma5 N d z₀ z₂ - E5_sum N d z₀ z₂ := by
  unfold bandPairLo Gamma5 E5_sum
  have hE5 :
      (∑ p₁ ∈ siftBand N d z₀ z₂, ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
        ∑ p₃ ∈ (siftBand N d z₀ z₂).filter (p₂ < ·),
          siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ)) =
      (∑ p₁ ∈ siftBand N d z₀ z₂, ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
        ∑ q ∈ (siftBand N d z₀ z₂).filter (· < p₁),
          siftCount N (d * p₁ * p₂ * q) (q : ℝ)) := by
    calc
      (∑ p₁ ∈ siftBand N d z₀ z₂, ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
          ∑ p₃ ∈ (siftBand N d z₀ z₂).filter (p₂ < ·),
            siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ))
          = ∑ p₂ ∈ siftBand N d z₀ z₂, ∑ p₁ ∈ (siftBand N d z₀ z₂).filter (· < p₂),
              ∑ p₃ ∈ (siftBand N d z₀ z₂).filter (p₂ < ·),
                siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ) :=
            (sum_filter_lt_swap (siftBand N d z₀ z₂)
              (fun p₁ p₂ => ∑ p₃ ∈ (siftBand N d z₀ z₂).filter (p₂ < ·),
                siftCount N (d * p₁ * p₂ * p₃) (p₁ : ℝ))).symm
      _ = ∑ p₁ ∈ siftBand N d z₀ z₂, ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
            ∑ q ∈ (siftBand N d z₀ z₂).filter (· < p₁),
              siftCount N (d * q * p₁ * p₂) (q : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁ ∈ siftBand N d z₀ z₂, ∑ p₂ ∈ (siftBand N d z₀ z₂).filter (p₁ < ·),
            ∑ q ∈ (siftBand N d z₀ z₂).filter (· < p₁),
              siftCount N (d * p₁ * p₂ * q) (q : ℝ) :=
            Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
              Finset.sum_congr rfl fun q _ => by congr 1; ring
  rw [hE5, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
  have h1_lo : z₀ ≤ (p₁ : ℝ) := (mem_siftBand.mp hp₁).2.2.2.1
  have h1_hi : (p₁ : ℝ) ≤ z₂ := (mem_siftBand.mp hp₁).2.2.2.2.le
  have h1_pr : p₁.Prime := (mem_siftBand.mp hp₁).1
  have h2_pr : p₂.Prime := (mem_siftBand.mp hp₂B).1
  rw [buchstab_step N (d * p₁ * p₂) h1_lo,
    siftBand_mul_prime_of_le N (d * p₁) p₂ h2_pr (by exact_mod_cast h12.le),
    siftBand_mul_prime_of_le N d p₁ h1_pr le_rfl,
    siftBand_eq_filter_lt N d h1_hi]

/-- Wu (2004) equation (4.9). -/
private lemma wu_eq_4_9 (N d : ℕ) {z₀ z₂ z₄ : ℝ} (h02 : z₀ ≤ z₂) (h24 : z₂ ≤ z₄) :
    siftCount N d z₄ =
      siftCount N d z₀ - Gamma2 N d z₀ z₄ + Gamma5 N d z₀ z₂ - E5_sum N d z₀ z₂ +
        crossLo N d z₀ z₂ z₂ z₄ + bandPairLo N d z₂ z₄ := by
  have h1 : siftCount N d z₄ = siftCount N d z₀ - bandSift1 N d z₀ z₄ :=
    buchstab_step N d (h02.trans h24)
  have h2 : bandSift1 N d z₀ z₄ = Gamma2 N d z₀ z₄ - bandPairLo N d z₀ z₄ :=
    bandSift1_eq_sum_sub_bandPairLo N d z₀ z₄
  have h3 : bandPairLo N d z₀ z₄ =
      bandPairLo N d z₀ z₂ + crossLo N d z₀ z₂ z₂ z₄ + bandPairLo N d z₂ z₄ :=
    sum2_siftBand_split N d h02 h24 _
  have h4 := bandPairLo_eq_Gamma5_sub_E5 N d z₀ z₂
  linarith

/-- Wu (2004) inequality (4.11). -/
private lemma wu_ineq_4_11 (N d : ℕ) {z₁ z₃ z₄ : ℝ} (h13 : z₁ ≤ z₃) (h34 : z₃ ≤ z₄) :
    siftCount N d z₄ ≤
      siftCount N d z₁ - bandPairHi N d z₁ z₃ - crossHi N d z₁ z₃ z₃ z₄ -
        bandSift1 N d z₃ z₄ := by
  have h1 : siftCount N d z₄ = siftCount N d z₁ - bandSift1 N d z₁ z₄ :=
    buchstab_step N d (h13.trans h34)
  have h2 : bandSift1 N d z₁ z₄ = bandSift1 N d z₁ z₃ + bandSift1 N d z₃ z₄ :=
    sum_siftBand_split N d h13 h34 _
  have h3 : bandPairHi N d z₁ z₃ + crossHi N d z₁ z₃ z₃ z₄ ≤ bandSift1 N d z₁ z₃ := by
    unfold bandPairHi crossHi bandSift1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    rw [← Finset.sum_union (siftBand_filter_gt_disjoint_right N d z₁ z₃ z₄ p₁),
      ← siftBand_filter_gt_of_mem_left N d h13 h34 hp₁]
    have hp₁' : p₁ ∈ siftBand N d z₁ z₄ := by
      rw [siftBand_union N d h13 h34]
      exact Finset.mem_union_left _ hp₁
    simpa only [mul_one] using
      siftCount_ge_sum_gt N d 1 p₁ hp₁' (fun q hq _ => (mem_siftBand.mp hq).1.not_dvd_one)
  linarith

/-- Bounding `D₁ - E₁ - E₅ ≤ D₃ + D₄ + D₅` (Wu lines 1795–1841). -/
private lemma wu_ineq_D1_E1_E5 (N d : ℕ) {z₀ z₂ z₄ : ℝ} (h02 : z₀ ≤ z₂) (h24 : z₂ ≤ z₄) :
    bandPairLo N d z₀ z₄ - bandSift1 N d z₀ z₄ - E5_sum N d z₀ z₂ ≤
      D3_sum N d z₀ z₂ z₄ + D4_sum N d z₀ z₂ z₄ + bandTripleMid N d z₂ z₄ := by
  have h1 : bandPairHi N d z₀ z₄ ≤ bandSift1 N d z₀ z₄ := bandPairHi_le_bandSift1 N d z₀ z₄
  have h2 : bandPairLo N d z₀ z₄ - bandPairHi N d z₀ z₄ = bandTripleMid N d z₀ z₄ :=
    bandPairLo_sub_bandPairHi N d z₀ z₄
  have h3 : bandTripleMid N d z₀ z₂ ≤ E5_sum N d z₀ z₂ := by
    unfold bandTripleMid E5_sum
    refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ hp₂ =>
      Finset.sum_le_sum fun p₃ _ => ?_
    have h12 : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₂).2.le
    exact siftCount_antitone_z N (d * p₁ * p₂ * p₃) h12
  have h4 : bandTripleMid N d z₀ z₄ =
      bandTripleMid N d z₀ z₂ + D3_sum N d z₀ z₂ z₄ + D4_sum N d z₀ z₂ z₄ +
        bandTripleMid N d z₂ z₄ :=
    sum3_siftBand_split N d h02 h24 _
  linarith

/-- Bounding `D₃ - E₄ ≤ Gamma10 + Gamma12 + Gamma13` (Wu lines 1843–1845). -/
private lemma wu_ineq_D3_E4 (N d : ℕ) {z₀ z₁ z₂ z₃ z₄ : ℝ}
    (h01 : z₀ ≤ z₁) (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (h34 : z₃ ≤ z₄) :
    D3_sum N d z₀ z₂ z₄ - E4_sum N d z₀ z₁ z₂ z₃ ≤
      Gamma10 N d z₁ z₂ z₄ + Gamma12 N d z₀ z₁ z₃ z₄ + Gamma13 N d z₀ z₁ z₂ z₄ := by
  have hsplit : D3_sum N d z₀ z₂ z₄ =
      (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃, siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) +
      Gamma12 N d z₀ z₁ z₃ z₄ + Gamma13 N d z₀ z₁ z₂ z₄ + Gamma10 N d z₁ z₂ z₄ := by
    unfold D3_sum Gamma10 Gamma12 Gamma13
    rw [sum2_siftBand_split N d h01 h12]
    have hfirst :
        (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
          ∑ p₃ ∈ siftBand N d z₂ z₄, siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) =
        (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
          ∑ p₃ ∈ siftBand N d z₂ z₃, siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) +
        (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
          ∑ p₃ ∈ siftBand N d z₃ z₄, siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p₂ _ => sum_siftBand_split N d h23 h34 _
    linarith
  have hle :
      (∑ p₁ ∈ siftBand N d z₀ z₁, ∑ p₂ ∈ (siftBand N d z₀ z₁).filter (p₁ < ·),
        ∑ p₃ ∈ siftBand N d z₂ z₃, siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) ≤
      E4_sum N d z₀ z₁ z₂ z₃ := by
    unfold E4_sum
    refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ hp₂ =>
      Finset.sum_le_sum fun p₃ _ => ?_
    have h12' : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₂).2.le
    exact siftCount_antitone_z N (d * p₁ * p₂ * p₃) h12'
  linarith

/-- Bounding `D₄ - E₇ ≤ Gamma11 + Gamma14 + Gamma15 + Gamma19 - E₈` (Wu lines 1847–1893). -/
private lemma wu_ineq_D4_E7 (N d : ℕ) {z₀ z₁ z₂ z₃ z₄ : ℝ}
    (h01 : z₀ ≤ z₁) (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (h34 : z₃ ≤ z₄) :
    D4_sum N d z₀ z₂ z₄ - crossHi N d z₁ z₃ z₃ z₄ ≤
      Gamma11 N d z₁ z₂ z₃ + Gamma14 N d z₀ z₁ z₂ z₄ + Gamma15 N d z₁ z₂ z₃ z₄ +
        Gamma19 N d z₁ z₂ z₃ z₄ - crossHi N d z₂ z₃ z₃ z₄ := by
  have hD4 : D4_sum N d z₀ z₂ z₄ =
      Gamma14 N d z₀ z₁ z₂ z₄ + Gamma11 N d z₁ z₂ z₃ + Gamma15 N d z₁ z₂ z₃ z₄ +
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₃ z₄,
        ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
          siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) := by
    unfold D4_sum Gamma11 Gamma14 Gamma15
    rw [sum_siftBand_split N d h01 h12]
    have hR :
        (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₄,
          ∑ p₃ ∈ (siftBand N d z₂ z₄).filter (p₂ < ·),
            siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) =
        (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
          ∑ p₃ ∈ (siftBand N d z₂ z₃).filter (p₂ < ·),
            siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) +
        (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₂ z₃,
          ∑ p₃ ∈ siftBand N d z₃ z₄,
            siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) +
        (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₃ z₄,
          ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
            siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p₁ _ => sum2_siftBand_split N d h23 h34 _
    linarith
  have hE7 : crossHi N d z₁ z₃ z₃ z₄ =
      crossHi N d z₁ z₂ z₃ z₄ + crossHi N d z₂ z₃ z₃ z₄ :=
    sum_siftBand_split N d h12 h23 _
  have hG19 :
      (∑ p₁ ∈ siftBand N d z₁ z₂, ∑ p₂ ∈ siftBand N d z₃ z₄,
        ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
          siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) -
      crossHi N d z₁ z₂ z₃ z₄ ≤ Gamma19 N d z₁ z₂ z₃ z₄ := by
    unfold crossHi Gamma19
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    have hp₁_pr : p₁.Prime := (mem_siftBand.mp hp₁).1
    have hp₁_lt : (p₁ : ℝ) < z₃ := lt_of_lt_of_le (mem_siftBand.mp hp₁).2.2.2.2 h23
    have hband : siftBand N (d * p₁) z₃ z₄ = siftBand N d z₃ z₄ :=
      siftBand_mul_prime_of_lt N d p₁ hp₁_pr hp₁_lt
    have hle := bandPairHi_le_bandSift1 N (d * p₁) z₃ z₄
    have hsub := bandPairLo_sub_bandPairHi N (d * p₁) z₃ z₄
    have hcomb : bandPairLo N (d * p₁) z₃ z₄ - bandSift1 N (d * p₁) z₃ z₄ ≤
        bandTripleMid N (d * p₁) z₃ z₄ := by linarith
    unfold bandPairLo bandSift1 bandTripleMid at hcomb
    rwa [hband] at hcomb
  linarith

/-- Bounding `D₅ - E₂ ≤ D₆` (Wu lines 1895–1910). -/
private lemma wu_ineq_D5_E2 (N d : ℕ) (z₂ z₄ : ℝ) :
    bandTripleMid N d z₂ z₄ - bandSift1 N d z₂ z₄ ≤ bandQuadMid N d z₂ z₄ := by
  have h1 := bandPairHi_le_bandSift1 N d z₂ z₄
  have h2 := bandTripleHi_le_bandPairHi N d z₂ z₄
  have h3 := bandTripleMid_sub_bandTripleHi N d z₂ z₄
  linarith

/-- Bounding `D₆ - 2 E₃ - E₈ ≤ Gamma16 + Gamma17 + Gamma18 + Gamma20 + Gamma21`
(Wu lines 1912–1975). -/
private lemma wu_ineq_D6_E3_E8 (N d : ℕ) {z₂ z₃ z₄ : ℝ} (h23 : z₂ ≤ z₃) (h34 : z₃ ≤ z₄) :
    bandQuadMid N d z₂ z₄ - 2 * bandSift1 N d z₃ z₄ - crossHi N d z₂ z₃ z₃ z₄ ≤
      Gamma16 N d z₂ z₃ + Gamma17 N d z₂ z₃ z₄ + Gamma18 N d z₂ z₃ z₄ +
        Gamma20 N d z₂ z₃ z₄ + Gamma21 N d z₃ z₄ := by
  have hD6 : bandQuadMid N d z₂ z₄ =
      Gamma16 N d z₂ z₃ + Gamma17 N d z₂ z₃ z₄ + Gamma18 N d z₂ z₃ z₄ +
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ siftBand N d z₃ z₄,
        ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
          ∑ p₄ ∈ (siftBand N d z₃ z₄).filter (p₃ < ·),
            siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)) +
      bandQuadMid N d z₃ z₄ :=
    sum4_siftBand_split N d h23 h34 _
  have hG20 :
      (∑ p₁ ∈ siftBand N d z₂ z₃, ∑ p₂ ∈ siftBand N d z₃ z₄,
        ∑ p₃ ∈ (siftBand N d z₃ z₄).filter (p₂ < ·),
          ∑ p₄ ∈ (siftBand N d z₃ z₄).filter (p₃ < ·),
            siftCount N (d * p₁ * p₂ * p₃ * p₄) (p₃ : ℝ)) -
      crossHi N d z₂ z₃ z₃ z₄ ≤ Gamma20 N d z₂ z₃ z₄ := by
    unfold crossHi Gamma20
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    have hp₁_pr : p₁.Prime := (mem_siftBand.mp hp₁).1
    have hp₁_lt : (p₁ : ℝ) < z₃ := (mem_siftBand.mp hp₁).2.2.2.2
    have hband : siftBand N (d * p₁) z₃ z₄ = siftBand N d z₃ z₄ :=
      siftBand_mul_prime_of_lt N d p₁ hp₁_pr hp₁_lt
    have h1 := bandPairHi_le_bandSift1 N (d * p₁) z₃ z₄
    have h2 := bandTripleHi_le_bandPairHi N (d * p₁) z₃ z₄
    have h3 := bandTripleMid_sub_bandTripleHi N (d * p₁) z₃ z₄
    have hcomb : bandTripleMid N (d * p₁) z₃ z₄ - bandSift1 N (d * p₁) z₃ z₄ ≤
        bandQuadMid N (d * p₁) z₃ z₄ := by linarith
    unfold bandTripleMid bandSift1 bandQuadMid at hcomb
    rwa [hband] at hcomb
  have hG21 : bandQuadMid N d z₃ z₄ - 2 * bandSift1 N d z₃ z₄ ≤ Gamma21 N d z₃ z₄ := by
    have h1 := bandPairHi_le_bandSift1 N d z₃ z₄
    have h2 := bandTripleHi_le_bandPairHi N d z₃ z₄
    have h3 := bandQuadHi_le_bandTripleHi N d z₃ z₄
    have h4 := bandQuintHi_le_bandQuadHi N d z₃ z₄
    have h5 := bandQuadMid_sub_bandQuadHi N d z₃ z₄
    have h6 := bandQuintMid_sub_bandQuintHi N d z₃ z₄
    linarith
  linarith

/-! ### Wu (2004) Lemma 4.2 -/

/-- Exact Wu (2004) Lemma 4.2 (second weighted inequality) with zero error term. -/
theorem lemma_4_2 (N d : ℕ) {z₀ z₁ z₂ z₃ z₄ : ℝ}
    (h01 : z₀ ≤ z₁) (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) (h34 : z₃ ≤ z₄) :
    5 * siftCount N d z₄ ≤
      Gamma1 N d z₀ z₁ - Gamma2 N d z₀ z₄ - Gamma3 N d z₀ z₂ - Gamma4 N d z₀ z₃ +
      Gamma5 N d z₀ z₂ + Gamma6 N d z₀ z₁ z₂ z₃ + Gamma7 N d z₀ z₁ + Gamma8 N d z₀ z₁ z₂ +
      Gamma9 N d z₁ z₃ + Gamma10 N d z₁ z₂ z₄ + Gamma11 N d z₁ z₂ z₃ +
      Gamma12 N d z₀ z₁ z₃ z₄ + Gamma13 N d z₀ z₁ z₂ z₄ + Gamma14 N d z₀ z₁ z₂ z₄ +
      Gamma15 N d z₁ z₂ z₃ z₄ + Gamma16 N d z₂ z₃ + Gamma17 N d z₂ z₃ z₄ +
      Gamma18 N d z₂ z₃ z₄ + Gamma19 N d z₁ z₂ z₃ z₄ +
      Gamma20 N d z₂ z₃ z₄ + Gamma21 N d z₃ z₄ := by
  have h02 : z₀ ≤ z₂ := h01.trans h12
  have h13 : z₁ ≤ z₃ := h12.trans h23
  have h24 : z₂ ≤ z₄ := h23.trans h34
  have h46 := wu_eq_4_6 N d h02 h24
  have h48 := wu_eq_4_8 N d h01 h12 h23 h34
  have h49 := wu_eq_4_9 N d h02 h24
  have h411 := wu_ineq_4_11 N d h13 h34
  have hD1 : bandPairLo N d z₀ z₄ =
      bandPairLo N d z₀ z₂ + crossLo N d z₀ z₂ z₂ z₄ + bandPairLo N d z₂ z₄ :=
    sum2_siftBand_split N d h02 h24 _
  have hG9 : bandPairLo N d z₁ z₃ - bandPairHi N d z₁ z₃ = Gamma9 N d z₁ z₃ :=
    bandPairLo_sub_bandPairHi N d z₁ z₃
  have hD1E1E5 := wu_ineq_D1_E1_E5 N d h02 h24
  have hD3E4 := wu_ineq_D3_E4 N d h01 h12 h23 h34
  have hD4E7 := wu_ineq_D4_E7 N d h01 h12 h23 h34
  have hD5E2 := wu_ineq_D5_E2 N d z₂ z₄
  have hD6E3E8 := wu_ineq_D6_E3_E8 N d h23 h34
  unfold Gamma1
  linarith

end Chen1978
