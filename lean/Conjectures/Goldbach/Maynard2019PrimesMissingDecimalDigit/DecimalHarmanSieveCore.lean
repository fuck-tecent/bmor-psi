import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Harman Sieve Core for Maynard (2019) Base-10 Missing Digit

Self-contained combinatorial Harman sieve machinery for base-10 missing-digit primes
(`Maynard2019PrimesMissingDecimalDigit`):
1. Sifting function `siftSum w X d z`, `isRough z n`, exact Buchstab identity
   (`buchstab_identity`), linearity, nonnegativity, and prime-count link.
2. Maynard Section 6 exact multi-step Buchstab decomposition (`harman_stage1_identity`,
   `buchstab_two_steps`, `buchstab_upward_step`) with full subset-product Type II
   exclusion (`noTypeII3`, `noTypeII4`) and exact combinatorial lower bound
   (`harman_sieve_combinatorial_lower`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section SiftingAndBuchstab

/-- `isRough z n` means every prime factor of `n` is at least `z`. -/
def isRough (z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p

lemma isRough_iff_primeFactors {z n : ℕ} (hn : n ≠ 0) :
    isRough z n ↔ ∀ p ∈ n.primeFactors, z ≤ p := by
  constructor
  · intro h p hp
    have hmem := Nat.mem_primeFactors.mp hp
    exact h p hmem.1 hmem.2.1
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)

instance instDecidableIsRough (z n : ℕ) : Decidable (isRough z n) :=
  if hn : n = 0 then
    decidable_of_iff (z ≤ 2) (by
      subst hn
      constructor
      · intro hz p hp _
        exact le_trans hz hp.two_le
      · intro h
        exact h 2 Nat.prime_two (dvd_zero 2))
  else
    decidable_of_iff (∀ p ∈ n.primeFactors, z ≤ p) (isRough_iff_primeFactors hn).symm

lemma isRough_one (z : ℕ) : isRough z 1 := by
  intro p hp hdvd
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hp.two_le; omega)

lemma isRough_of_le {z₁ z₂ n : ℕ} (hz : z₁ ≤ z₂) (h : isRough z₂ n) : isRough z₁ n :=
  fun p hp hdvd => le_trans hz (h p hp hdvd)

lemma isRough_iff_le_minFac {z n : ℕ} (hn : 2 ≤ n) :
    isRough z n ↔ z ≤ n.minFac := by
  constructor
  · intro h
    exact h n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  · intro h p hp hdvd
    exact le_trans h (Nat.minFac_le_of_dvd hp.two_le hdvd)

lemma isRough_mul_prime {p m : ℕ} (hp : p.Prime) (hm : isRough p m) :
    isRough p (p * m) := by
  intro q hq hdvd
  rcases hq.dvd_mul.mp hdvd with hqp | hqm
  · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega
  · exact hm q hq hqm

lemma minFac_mul_of_isRough {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hm : isRough p m) :
    (p * m).minFac = p := by
  have hpm2 : 2 ≤ p * m := by
    have := hp.two_le
    nlinarith
  have hle : (p * m).minFac ≤ p :=
    Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)
  have hge : p ≤ (p * m).minFac :=
    (isRough_iff_le_minFac hpm2).mp (isRough_mul_prime hp hm)
  omega

lemma prime_of_isRough_sqrt_succ {X n : ℕ} (hn2 : 2 ≤ n) (hnX : n < X)
    (hrough : isRough (Nat.sqrt X + 1) n) : n.Prime := by
  by_contra hnp
  have hfac_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hge : Nat.sqrt X + 1 ≤ n.minFac := (isRough_iff_le_minFac hn2).mp hrough
  have hX_lt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
  have hsq_le : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ n.minFac * n.minFac :=
    Nat.mul_le_mul hge hge
  omega

/-- The sifted index set `{n in [1, X) : d * n < X and isRough z n}`. -/
def siftSet (X d z : ℕ) : Finset ℕ :=
  (Finset.Ico 1 X).filter (fun n => d * n < X ∧ isRough z n)

lemma mem_siftSet {X d z n : ℕ} :
    n ∈ siftSet X d z ↔ 1 ≤ n ∧ n < X ∧ d * n < X ∧ isRough z n := by
  simp [siftSet, and_assoc]

lemma siftSet_subset_of_le {X d z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    siftSet X d z₂ ⊆ siftSet X d z₁ := by
  intro n hn
  rw [mem_siftSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.1, isRough_of_le hz hn.2.2.2⟩

/-- When `d * z >= X` and `1 <= d < X`, the only element of `siftSet X d z` is `1`. -/
lemma siftSet_eq_singleton_of_mul_ge {X d z : ℕ} (hd1 : 1 ≤ d) (hdX : d < X) (hdz : X ≤ d * z) :
    siftSet X d z = {1} := by
  ext n
  rw [mem_siftSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hn1, _, hdn, hrough⟩
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    have hge : z ≤ n.minFac := (isRough_iff_le_minFac hn2).mp hrough
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    have hzn : z ≤ n := le_trans hge hle
    have hmul : d * z ≤ d * n := Nat.mul_le_mul_left d hzn
    omega
  · rintro rfl
    refine ⟨le_refl 1, by omega, by simpa using hdX, isRough_one z⟩

/-- When `X <= d`, `siftSet X d z` is empty. -/
lemma siftSet_eq_empty_of_le {X d z : ℕ} (hdX : X ≤ d) : siftSet X d z = ∅ := by
  ext n
  rw [mem_siftSet]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hn1 _ hdn
  have : d ≤ d * n := Nat.le_mul_of_pos_right d (by omega)
  omega

/-- Weighted sifting sum `S(w, X, d, z) = sum_{n in siftSet X d z} w (d * n)`. -/
noncomputable def siftSum (w : ℕ → ℝ) (X d z : ℕ) : ℝ :=
  ∑ n ∈ siftSet X d z, w (d * n)

/-- Indicator of a finite set `A`. -/
noncomputable def indSet (A : Finset ℕ) (n : ℕ) : ℝ :=
  if n ∈ A then 1 else 0

/-- Constant-1 weight on `[1, X)` (representing the model set `B = [1, X)`). -/
noncomputable def oneWeight (_ : ℕ) : ℝ := 1

lemma siftSum_oneWeight (X d z : ℕ) :
    siftSum oneWeight X d z = ((siftSet X d z).card : ℝ) := by
  simp [siftSum, oneWeight]

lemma siftSum_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (X d z : ℕ) :
    0 ≤ siftSum w X d z :=
  Finset.sum_nonneg fun n _ => hw (d * n)

lemma siftSum_indSet_nonneg (A : Finset ℕ) (X d z : ℕ) :
    0 ≤ siftSum (indSet A) X d z :=
  siftSum_nonneg (fun n => by unfold indSet; split_ifs <;> norm_num) X d z

lemma siftSum_sub (w₁ w₂ : ℕ → ℝ) (X d z : ℕ) :
    siftSum (fun n => w₁ n - w₂ n) X d z = siftSum w₁ X d z - siftSum w₂ X d z := by
  simp [siftSum, Finset.sum_sub_distrib]

lemma siftSum_const_mul (c : ℝ) (w : ℕ → ℝ) (X d z : ℕ) :
    siftSum (fun n => c * w n) X d z = c * siftSum w X d z := by
  simp [siftSum, Finset.mul_sum]

lemma siftSum_mono_z {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {X d z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    siftSum w X d z₂ ≤ siftSum w X d z₁ :=
  Finset.sum_le_sum_of_subset_of_nonneg (siftSet_subset_of_le hz) (fun n _ _ => hw (d * n))

/-- Pointwise lower bound: dropping the nonnegative `A`-contribution gives
`siftSum (indSet A - alpha * oneWeight) X d z >= -alpha * siftSum oneWeight X d z`. -/
lemma siftSum_diff_ge_neg (A : Finset ℕ) (α : ℝ) (X d z : ℕ) :
    -(α * siftSum oneWeight X d z) ≤
      siftSum (fun n => indSet A n - α * oneWeight n) X d z := by
  rw [siftSum_sub, siftSum_const_mul]
  have hnn := siftSum_indSet_nonneg A X d z
  linarith

/-- Exact Buchstab identity for `siftSum`: for any `w`, `1 <= d`, and `z₁ <= z₂`,
`S(w, X, d, z₂) = S(w, X, d, z₁) - sum_{z₁ <= p < z₂, p prime} S(w, X, d * p, p)`. -/
theorem buchstab_identity (w : ℕ → ℝ) (X d z₁ z₂ : ℕ) (hd : 1 ≤ d) (hz : z₁ ≤ z₂) :
    siftSum w X d z₂ =
      siftSum w X d z₁ -
        ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, siftSum w X (d * p) p := by
  unfold siftSum
  have hsub : siftSet X d z₂ ⊆ siftSet X d z₁ := siftSet_subset_of_le hz
  have hsplit :
      ∑ n ∈ siftSet X d z₁, w (d * n) =
        ∑ n ∈ siftSet X d z₂, w (d * n) +
          ∑ n ∈ siftSet X d z₁ \ siftSet X d z₂, w (d * n) :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hdiff_eq :
      ∑ n ∈ siftSet X d z₁ \ siftSet X d z₂, w (d * n) =
        ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, ∑ m ∈ siftSet X (d * p) p, w (d * p * m) := by
    let P : Finset ℕ := (Finset.Ico z₁ z₂).filter Nat.Prime
    have hsig : ∑ p ∈ P, ∑ m ∈ siftSet X (d * p) p, w (d * p * m) =
        ∑ x ∈ P.sigma (fun p => siftSet X (d * p) p), w (d * x.1 * x.2) :=
      (Finset.sum_sigma P (fun p => siftSet X (d * p) p) (fun x => w (d * x.1 * x.2))).symm
    change ∑ n ∈ siftSet X d z₁ \ siftSet X d z₂, w (d * n) =
      ∑ p ∈ P, ∑ m ∈ siftSet X (d * p) p, w (d * p * m)
    rw [hsig]
    refine (Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hp, hm⟩
      have hp' := Finset.mem_filter.mp hp
      have hp_ico := Finset.mem_Ico.mp hp'.1
      have hp_prime : x.1.Prime := hp'.2
      have hm' := mem_siftSet.mp hm
      have hmul1 : 1 ≤ x.1 * x.2 := Nat.mul_pos hp_prime.pos (by omega)
      have hdm : d * (x.1 * x.2) < X := by
        simpa [mul_assoc] using hm'.2.2.1
      have hmulX : x.1 * x.2 < X := by
        have h1 : x.1 * x.2 ≤ d * (x.1 * x.2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hrough1 : isRough z₁ (x.1 * x.2) :=
        isRough_of_le hp_ico.1 (isRough_mul_prime hp_prime hm'.2.2.2)
      have hnot2 : ¬ isRough z₂ (x.1 * x.2) := by
        intro h2
        have hle := h2 x.1 hp_prime (dvd_mul_right x.1 x.2)
        omega
      rw [Finset.mem_sdiff, mem_siftSet, mem_siftSet]
      exact ⟨⟨hmul1, hmulX, hdm, hrough1⟩, fun h => hnot2 h.2.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨hp₁, hm₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hp₂, hm₂⟩
      have hp₁' : x₁.1.Prime := (Finset.mem_filter.mp hp₁).2
      have hp₂' : x₂.1.Prime := (Finset.mem_filter.mp hp₂).2
      have hm₁' := mem_siftSet.mp hm₁
      have hm₂' := mem_siftSet.mp hm₂
      have hf₁ := minFac_mul_of_isRough hp₁' hm₁'.1 hm₁'.2.2.2
      have hf₂ := minFac_mul_of_isRough hp₂' hm₂'.1 hm₂'.2.2.2
      have hp_eq : x₁.1 = x₂.1 := by rw [← hf₁, heq, hf₂]
      have hm_eq : x₁.2 = x₂.2 := by
        have hmul : x₁.1 * x₁.2 = x₁.1 * x₂.2 := by simpa [hp_eq] using heq
        exact Nat.eq_of_mul_eq_mul_left hp₁'.pos hmul
      exact Sigma.ext hp_eq (heq_of_eq hm_eq)
    · intro n hn
      rw [Finset.mem_sdiff, mem_siftSet, mem_siftSet] at hn
      rcases hn with ⟨⟨hn1, hnX, hdn, hrough1⟩, hnot2⟩
      have hnot_rough2 : ¬ isRough z₂ n := fun hr => hnot2 ⟨hn1, hnX, hdn, hr⟩
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn_eq : n = 1 := by omega
        subst hn_eq
        exact hnot_rough2 (isRough_one z₂)
      let p : ℕ := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_ge : z₁ ≤ p := hrough1 p hp_prime hp_dvd
      have hp_lt : p < z₂ := by
        by_contra hge
        have : z₂ ≤ p := by omega
        exact hnot_rough2 ((isRough_iff_le_minFac hn2).mpr this)
      let m : ℕ := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := by
        have : p ≤ n := Nat.minFac_le (by omega)
        exact Nat.div_pos this hp_prime.pos
      have hmX : m < X := lt_of_le_of_lt (Nat.div_le_self n p) hnX
      have hdpm : d * p * m < X := by rw [mul_assoc, hpm]; exact hdn
      have hm_rough : isRough p m := by
        intro q hq hqm
        exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqm (Nat.div_dvd_of_dvd hp_dvd))
      refine ⟨⟨p, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge, hp_lt⟩, hp_prime⟩,
        mem_siftSet.mpr ⟨hm1, hmX, hdpm, hm_rough⟩⟩, hpm⟩
    · intro x _
      rw [mul_assoc]
  linarith

/-- Linking `siftSum (indSet A) X 1 (Nat.sqrt X + 1)` to primes in `A` below `X`. -/
lemma card_primes_ge_siftSum_sub_one (A : Finset ℕ) (X : ℕ) :
    siftSum (indSet A) X 1 (Nat.sqrt X + 1) - 1 ≤
      ((A.filter (fun p => p.Prime ∧ p < X)).card : ℝ) := by
  unfold siftSum
  have hsub : (siftSet X 1 (Nat.sqrt X + 1)).erase 1 ⊆
      (Finset.Ico 1 X).filter Nat.Prime := by
    intro n hn
    have hne : n ≠ 1 := (Finset.mem_erase.mp hn).1
    have hmem := mem_siftSet.mp (Finset.mem_erase.mp hn).2
    have hn2 : 2 ≤ n := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmem.1, hmem.2.1⟩,
      prime_of_isRough_sqrt_succ hn2 hmem.2.1 hmem.2.2.2⟩
  have hsum_split :
      ∑ n ∈ siftSet X 1 (Nat.sqrt X + 1), indSet A (1 * n) ≤
        1 + ∑ n ∈ (siftSet X 1 (Nat.sqrt X + 1)).erase 1, indSet A n := by
    by_cases h1 : 1 ∈ siftSet X 1 (Nat.sqrt X + 1)
    · rw [← Finset.add_sum_erase _ _ h1]
      have h1le : indSet A (1 * 1) ≤ 1 := by unfold indSet; split_ifs <;> norm_num
      have heq : ∑ n ∈ (siftSet X 1 (Nat.sqrt X + 1)).erase 1, indSet A (1 * n) =
          ∑ n ∈ (siftSet X 1 (Nat.sqrt X + 1)).erase 1, indSet A n := by
        refine Finset.sum_congr rfl fun n _ => by rw [one_mul]
      linarith
    · rw [Finset.erase_eq_of_notMem h1]
      have heq : ∑ n ∈ siftSet X 1 (Nat.sqrt X + 1), indSet A (1 * n) =
          ∑ n ∈ siftSet X 1 (Nat.sqrt X + 1), indSet A n := by
        refine Finset.sum_congr rfl fun n _ => by rw [one_mul]
      linarith
  have hsum_le_card :
      ∑ n ∈ (siftSet X 1 (Nat.sqrt X + 1)).erase 1, indSet A n ≤
        ((A.filter (fun p => p.Prime ∧ p < X)).card : ℝ) := by
    calc
      ∑ n ∈ (siftSet X 1 (Nat.sqrt X + 1)).erase 1, indSet A n
          ≤ ∑ n ∈ (Finset.Ico 1 X).filter Nat.Prime, indSet A n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
          unfold indSet; split_ifs <;> norm_num
      _ = ((((Finset.Ico 1 X).filter Nat.Prime).filter (fun n => n ∈ A)).card : ℝ) := by
        simp only [indSet, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
          mul_zero, add_zero]
      _ ≤ ((A.filter (fun p => p.Prime ∧ p < X)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun n hn => by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          exact ⟨hn.2, hn.1.2, hn.1.1.2⟩
  linarith

/-- Model-set prime count identity:
`siftSum oneWeight X 1 (Nat.sqrt X + 1) >= (Nat.primeCounting (X - 1) - Nat.primeCounting (Nat.sqrt X))`
when `2 <= X`. -/
lemma siftSum_oneWeight_sqrt_ge {X : ℕ} (hX : 2 ≤ X) :
    (Nat.primeCounting (X - 1) : ℝ) - (Nat.primeCounting (Nat.sqrt X) : ℝ) ≤
      siftSum oneWeight X 1 (Nat.sqrt X + 1) := by
  rw [siftSum_oneWeight]
  have hsub : (Finset.Icc (Nat.sqrt X + 1) (X - 1)).filter Nat.Prime ⊆
      siftSet X 1 (Nat.sqrt X + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_icc := Finset.mem_Icc.mp hp'.1
    have hp_prime : p.Prime := hp'.2
    rw [mem_siftSet]
    refine ⟨hp_prime.one_le, by omega, by rw [one_mul]; omega, ?_⟩
    intro q hq hqp
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
    omega
  have hcard_le : (((Finset.Icc (Nat.sqrt X + 1) (X - 1)).filter Nat.Prime).card : ℝ) ≤
      ((siftSet X 1 (Nat.sqrt X + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcnt : (Nat.primeCounting (X - 1) : ℝ) - (Nat.primeCounting (Nat.sqrt X) : ℝ) ≤
      (((Finset.Icc (Nat.sqrt X + 1) (X - 1)).filter Nat.Prime).card : ℝ) := by
    have h1 : Nat.primeCounting (X - 1) = ((Finset.range (X - 1 + 1)).filter Nat.Prime).card := by
      rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
    have h2 : Nat.primeCounting (Nat.sqrt X) =
        ((Finset.range (Nat.sqrt X + 1)).filter Nat.Prime).card := by
      rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
    have hsqrt_le : Nat.sqrt X ≤ X - 1 := by
      have hlt : Nat.sqrt X < X := Nat.sqrt_lt_self (by omega)
      omega
    have hsub_rng : (Finset.range (Nat.sqrt X + 1)).filter Nat.Prime ⊆
        (Finset.range (X - 1 + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hsdiff_sub : ((Finset.range (X - 1 + 1)).filter Nat.Prime) \
        ((Finset.range (Nat.sqrt X + 1)).filter Nat.Prime) ⊆
        (Finset.Icc (Nat.sqrt X + 1) (X - 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      have hnot : ¬ p < Nat.sqrt X + 1 := fun h => hp.2 ⟨h, hp.1.2⟩
      exact ⟨⟨by omega, by omega⟩, hp.1.2⟩
    have hcard_sdiff : (((Finset.range (X - 1 + 1)).filter Nat.Prime) \
        ((Finset.range (Nat.sqrt X + 1)).filter Nat.Prime)).card =
        ((Finset.range (X - 1 + 1)).filter Nat.Prime).card -
        ((Finset.range (Nat.sqrt X + 1)).filter Nat.Prime).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_rng]
    have hle_nat : Nat.primeCounting (X - 1) - Nat.primeCounting (Nat.sqrt X) ≤
        ((Finset.Icc (Nat.sqrt X + 1) (X - 1)).filter Nat.Prime).card := by
      rw [h1, h2, ← hcard_sdiff]
      exact Finset.card_le_card hsdiff_sub
    have hmono : Nat.primeCounting (Nat.sqrt X) ≤ Nat.primeCounting (X - 1) :=
      Nat.monotone_primeCounting hsqrt_le
    have hcast : ((Nat.primeCounting (X - 1) - Nat.primeCounting (Nat.sqrt X) : ℕ) : ℝ) =
        (Nat.primeCounting (X - 1) : ℝ) - (Nat.primeCounting (Nat.sqrt X) : ℝ) :=
      Nat.cast_sub hmono
    rw [← hcast]
    exact_mod_cast hle_nat
  linarith

end SiftingAndBuchstab

section HarmanDecomposition

/-- Cutoff parameters `z₁ <= z₂ <= z₃ <= z₄ <= z₅ <= z₆` for Maynard Section 6 Harman sieve. -/
structure HarmanCutoffs where
  X : ℕ
  z₁ : ℕ
  z₂ : ℕ
  z₃ : ℕ
  z₄ : ℕ
  z₅ : ℕ
  z₆ : ℕ
  hz₁ : 2 ≤ z₁
  h12 : z₁ ≤ z₂
  h23 : z₂ ≤ z₃
  h34 : z₃ ≤ z₄
  h45 : z₄ ≤ z₅
  h56 : z₅ ≤ z₆
  h6X : z₆ ≤ X
  hz₄_eq : z₄ = Nat.sqrt X + 1

/-- Predicate that `n` falls inside the Type II range `[z₂, z₃) ∪ [z₅, z₆)`. -/
def inTypeII (C : HarmanCutoffs) (n : ℕ) : Prop :=
  (C.z₂ ≤ n ∧ n < C.z₃) ∨ (C.z₅ ≤ n ∧ n < C.z₆)

instance instDecidableInTypeII (C : HarmanCutoffs) (n : ℕ) : Decidable (inTypeII C n) := by
  unfold inTypeII; infer_instance

/-- Primes in `[a, b)`. -/
def primeIco (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter Nat.Prime

/-- Helper: split a finite sum by a decidable predicate `P`. -/
lemma sum_split_pred {ι : Type*} (S : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    ∑ x ∈ S, f x = ∑ x ∈ S.filter P, f x + ∑ x ∈ S.filter (fun x => ¬ P x), f x :=
  (Finset.sum_filter_add_sum_filter_not S P f).symm

/-- Predicate that a triple `(p, q, r)` has NO nonempty subset product in Type II range. -/
def noTypeII3 (C : HarmanCutoffs) (p q r : ℕ) : Prop :=
  ¬ inTypeII C p ∧ ¬ inTypeII C q ∧ ¬ inTypeII C r ∧
  ¬ inTypeII C (p * q) ∧ ¬ inTypeII C (p * r) ∧ ¬ inTypeII C (q * r) ∧
  ¬ inTypeII C (p * q * r)

instance instDecidableNoTypeII3 (C : HarmanCutoffs) (p q r : ℕ) :
    Decidable (noTypeII3 C p q r) := by
  unfold noTypeII3; infer_instance

/-- Predicate that a 4-tuple `(p, q, r, s)` has NO nonempty subset product in Type II range. -/
def noTypeII4 (C : HarmanCutoffs) (p q r s : ℕ) : Prop :=
  ¬ inTypeII C (p * q) ∧ ¬ inTypeII C (p * r) ∧ ¬ inTypeII C (p * s) ∧
  ¬ inTypeII C (q * r) ∧ ¬ inTypeII C (q * s) ∧ ¬ inTypeII C (r * s) ∧
  ¬ inTypeII C (p * q * r) ∧ ¬ inTypeII C (p * q * s) ∧
  ¬ inTypeII C (p * r * s) ∧ ¬ inTypeII C (q * r * s) ∧
  ¬ inTypeII C (p * q * r * s)

instance instDecidableNoTypeII4 (C : HarmanCutoffs) (p q r s : ℕ) :
    Decidable (noTypeII4 C p q r s) := by
  unfold noTypeII4; infer_instance

/-- Exact 2-step Buchstab identity on `siftSum w C.X 1 C.z₄` splitting `p` into
`[z₁, z₂)`, `[z₂, z₃)` (Type II), and `[z₃, z₄)`. -/
theorem harman_stage1_identity (C : HarmanCutoffs) (w : ℕ → ℝ) :
    siftSum w C.X 1 C.z₄ =
      siftSum w C.X 1 C.z₁
      - ∑ p ∈ primeIco C.z₂ C.z₃, siftSum w C.X p p
      - ∑ p ∈ primeIco C.z₁ C.z₂, siftSum w C.X p C.z₁
      - ∑ p ∈ primeIco C.z₃ C.z₄, siftSum w C.X p C.z₁
      + ∑ p ∈ primeIco C.z₁ C.z₂, ∑ q ∈ primeIco C.z₁ p, siftSum w C.X (p * q) q
      + ∑ p ∈ primeIco C.z₃ C.z₄, ∑ q ∈ primeIco C.z₁ p, siftSum w C.X (p * q) q := by
  have hstep1 := buchstab_identity w C.X 1 C.z₁ C.z₄ (le_refl 1)
    (le_trans C.h12 (le_trans C.h23 C.h34))
  simp only [one_mul] at hstep1
  have hpart1 : primeIco C.z₁ C.z₄ =
      primeIco C.z₁ C.z₂ ∪ primeIco C.z₂ C.z₃ ∪ primeIco C.z₃ C.z₄ := by
    ext p
    simp only [primeIco, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    have h12 := C.h12; have h23 := C.h23; have h34 := C.h34
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      by_cases h1 : p < C.z₂
      · exact Or.inl (Or.inl ⟨⟨hlo, h1⟩, hp⟩)
      · by_cases h2 : p < C.z₃
        · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, hp⟩)
        · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
    · rintro ((⟨⟨hlo, hhi⟩, hp⟩ | ⟨⟨hlo, hhi⟩, hp⟩) | ⟨⟨hlo, hhi⟩, hp⟩) <;>
        exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj12 : Disjoint (primeIco C.z₁ C.z₂) (primeIco C.z₂ C.z₃) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primeIco, Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    omega
  have hdisj123 : Disjoint (primeIco C.z₁ C.z₂ ∪ primeIco C.z₂ C.z₃) (primeIco C.z₃ C.z₄) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primeIco, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    have h23 := C.h23
    rcases hp1 with h | h <;> omega
  have hsum_split :
      ∑ p ∈ primeIco C.z₁ C.z₄, siftSum w C.X p p =
        ∑ p ∈ primeIco C.z₁ C.z₂, siftSum w C.X p p +
        ∑ p ∈ primeIco C.z₂ C.z₃, siftSum w C.X p p +
        ∑ p ∈ primeIco C.z₃ C.z₄, siftSum w C.X p p := by
    rw [hpart1, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have hb1 : ∀ p ∈ primeIco C.z₁ C.z₂,
      siftSum w C.X p p =
        siftSum w C.X p C.z₁ - ∑ q ∈ primeIco C.z₁ p, siftSum w C.X (p * q) q := by
    intro p hp
    simp only [primeIco, Finset.mem_filter, Finset.mem_Ico] at hp
    exact buchstab_identity w C.X p C.z₁ p hp.2.one_le hp.1.1
  have hb2 : ∀ p ∈ primeIco C.z₃ C.z₄,
      siftSum w C.X p p =
        siftSum w C.X p C.z₁ - ∑ q ∈ primeIco C.z₁ p, siftSum w C.X (p * q) q := by
    intro p hp
    simp only [primeIco, Finset.mem_filter, Finset.mem_Ico] at hp
    have hz1p : C.z₁ ≤ p := le_trans C.h12 (le_trans C.h23 hp.1.1)
    exact buchstab_identity w C.X p C.z₁ p hp.2.one_le hz1p
  have hs1 : ∑ p ∈ primeIco C.z₁ C.z₂, siftSum w C.X p p =
      ∑ p ∈ primeIco C.z₁ C.z₂, siftSum w C.X p C.z₁ -
        ∑ p ∈ primeIco C.z₁ C.z₂, ∑ q ∈ primeIco C.z₁ p, siftSum w C.X (p * q) q := by
    rw [Finset.sum_congr rfl hb1, Finset.sum_sub_distrib]
  have hs2 : ∑ p ∈ primeIco C.z₃ C.z₄, siftSum w C.X p p =
      ∑ p ∈ primeIco C.z₃ C.z₄, siftSum w C.X p C.z₁ -
        ∑ p ∈ primeIco C.z₃ C.z₄, ∑ q ∈ primeIco C.z₁ p, siftSum w C.X (p * q) q := by
    rw [Finset.sum_congr rfl hb2, Finset.sum_sub_distrib]
  change siftSum w C.X 1 C.z₄ =
    siftSum w C.X 1 C.z₁ - ∑ p ∈ primeIco C.z₁ C.z₄, siftSum w C.X p p at hstep1
  linarith

/-- Two-step Buchstab iteration on a single pair `(p, q)` with `z₁ <= q`:
`S_{pq}(q) = S_{pq}(z₁) - sum_{z₁ <= r < q} S_{pqr}(z₁) + sum_{z₁ <= s < r < q} S_{pqrs}(s)`. -/
theorem buchstab_two_steps (C : HarmanCutoffs) (w : ℕ → ℝ) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hzq : C.z₁ ≤ q) :
    siftSum w C.X (p * q) q =
      siftSum w C.X (p * q) C.z₁
      - ∑ r ∈ primeIco C.z₁ q, siftSum w C.X (p * q * r) C.z₁
      + ∑ r ∈ primeIco C.z₁ q, ∑ s ∈ primeIco C.z₁ r, siftSum w C.X (p * q * r * s) s := by
  have hpq : 1 ≤ p * q := Nat.mul_pos hp hq
  have h1 := buchstab_identity w C.X (p * q) C.z₁ q hpq hzq
  have h2 : ∀ r ∈ primeIco C.z₁ q,
      siftSum w C.X (p * q * r) r =
        siftSum w C.X (p * q * r) C.z₁ -
          ∑ s ∈ primeIco C.z₁ r, siftSum w C.X (p * q * r * s) s := by
    intro r hr
    simp only [primeIco, Finset.mem_filter, Finset.mem_Ico] at hr
    exact buchstab_identity w C.X (p * q * r) C.z₁ r (Nat.mul_pos hpq hr.2.one_le) hr.1.1
  have hs : ∑ r ∈ primeIco C.z₁ q, siftSum w C.X (p * q * r) r =
      ∑ r ∈ primeIco C.z₁ q, siftSum w C.X (p * q * r) C.z₁ -
        ∑ r ∈ primeIco C.z₁ q, ∑ s ∈ primeIco C.z₁ r, siftSum w C.X (p * q * r * s) s := by
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib]
  change siftSum w C.X (p * q) q =
    siftSum w C.X (p * q) C.z₁ - ∑ r ∈ primeIco C.z₁ q, siftSum w C.X (p * q * r) r at h1
  linarith

/-- Reverse Buchstab decomposition for the large-`q^2 * p` region (`I₂`, `I₃`, `I₄`):
for `q <= z' := Nat.sqrt (C.X / (p * q)) + 1`,
`S_{pq}(q) = S_{pq}(z') + sum_{q <= r < z'} S_{pqr}(r)`. -/
theorem buchstab_upward_step (X p q : ℕ) (w : ℕ → ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hqz : q ≤ Nat.sqrt (X / (p * q)) + 1) :
    siftSum w X (p * q) q =
      siftSum w X (p * q) (Nat.sqrt (X / (p * q)) + 1)
      + ∑ r ∈ primeIco q (Nat.sqrt (X / (p * q)) + 1), siftSum w X (p * q * r) r := by
  have h := buchstab_identity w X (p * q) q (Nat.sqrt (X / (p * q)) + 1) (Nat.mul_pos hp hq) hqz
  change siftSum w X (p * q) (Nat.sqrt (X / (p * q)) + 1) =
    siftSum w X (p * q) q -
      ∑ r ∈ primeIco q (Nat.sqrt (X / (p * q)) + 1), siftSum w X (p * q * r) r at h
  linarith

/-- The 2-prime pairs `(p, q)` with `p in primeIco a b` and `q in primeIco z₁ p`. -/
def pairSet (C : HarmanCutoffs) (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((primeIco a b).sigma (fun p => primeIco C.z₁ p)).image (fun x => (x.1, x.2))

lemma mem_pairSet {C : HarmanCutoffs} {a b : ℕ} {x : ℕ × ℕ} :
    x ∈ pairSet C a b ↔ x.1 ∈ primeIco a b ∧ x.2 ∈ primeIco C.z₁ x.1 := by
  simp only [pairSet, Finset.mem_image, Finset.mem_sigma]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact ⟨hp, hq⟩
  · intro ⟨hp, hq⟩
    exact ⟨⟨x.1, x.2⟩, ⟨hp, hq⟩, rfl⟩

lemma sum_pairSet {C : HarmanCutoffs} {a b : ℕ} (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ pairSet C a b, f x =
      ∑ p ∈ primeIco a b, ∑ q ∈ primeIco C.z₁ p, f (p, q) := by
  unfold pairSet
  rw [Finset.sum_image (fun x _ y _ h => by
    cases x; cases y; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl)]
  rw [Finset.sum_sigma]

/-- On `pairSet C a b`, splitting off `p * q * q >= X` leaves only `n = 1` terms
(`if p * q < X then w (p * q) else 0`). -/
lemma sum_pairSet_split_boundary (C : HarmanCutoffs) (a b : ℕ) (w : ℕ → ℝ) :
    ∑ x ∈ pairSet C a b, siftSum w C.X (x.1 * x.2) x.2 =
      ∑ x ∈ (pairSet C a b).filter (fun x => x.1 * x.2 * x.2 < C.X),
        siftSum w C.X (x.1 * x.2) x.2 +
      ∑ x ∈ (pairSet C a b).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
        w (x.1 * x.2) := by
  rw [sum_split_pred (pairSet C a b) (fun x => x.1 * x.2 * x.2 < C.X)]
  congr 1
  have h1 :
      ∑ x ∈ (pairSet C a b).filter (fun x => ¬ x.1 * x.2 * x.2 < C.X),
        siftSum w C.X (x.1 * x.2) x.2 =
      ∑ x ∈ (pairSet C a b).filter (fun x => C.X ≤ x.1 * x.2 * x.2),
        if x.1 * x.2 < C.X then w (x.1 * x.2) else 0 := by
    have hfilt : (pairSet C a b).filter (fun x => ¬ x.1 * x.2 * x.2 < C.X) =
        (pairSet C a b).filter (fun x => C.X ≤ x.1 * x.2 * x.2) := by
      ext x; simp [not_lt]
    rw [hfilt]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_filter.mp hx
    have hmem := mem_pairSet.mp hx'.1
    have hp : x.1.Prime := (Finset.mem_filter.mp hmem.1).2
    have hq : x.2.Prime := (Finset.mem_filter.mp hmem.2).2
    have hmul1 : 1 ≤ x.1 * x.2 := Nat.mul_pos hp.one_le hq.one_le
    by_cases hlt : x.1 * x.2 < C.X
    · simp only [hlt, ↓reduceIte, siftSum]
      rw [siftSet_eq_singleton_of_mul_ge hmul1 hlt hx'.2]
      simp
    · simp only [hlt, ↓reduceIte, siftSum]
      rw [siftSet_eq_empty_of_le (by omega)]
      simp
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext x
  simp [and_assoc]

/- The 8 dropped model-set regions (indexed by tuples of primes) for Maynard Section 6,
with full subset-product Type II exclusion in `R34`, `R5`, `R6`, `R9`. -/

/-- Region 1 (`I₁`): `z₁ <= q < p < z₂`, `p * q^2 < X`, `z₆ <= p * q`. -/
def reg1 (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ C.z₆ ≤ x.1 * x.2)

/-- Region 2 (`I₂`): `z₁ <= q < p < z₂`, `z₃ <= p * q < z₅`, `z₆ <= p * q^2 < X`. -/
def reg2 (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₁ C.z₂).filter (fun x =>
    x.1 * x.2 * x.2 < C.X ∧ C.z₃ ≤ x.1 * x.2 ∧ x.1 * x.2 < C.z₅ ∧ C.z₆ ≤ x.1 * x.2 * x.2)

/-- Region 3+4 (`I₃ + I₄`): `(p, q) in reg2`, `q <= r < sqrt(X/(pq)) + 1`, `noTypeII3 C p q r`. -/
def reg34 (C : HarmanCutoffs) : Finset (ℕ × ℕ × ℕ) :=
  ((reg2 C).sigma (fun x =>
    (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
      (fun r => noTypeII3 C x.1 x.2 r))).image (fun y => (y.1.1, y.1.2, y.2))

/-- Region 5a (intermediate 2-step region): `z₁ <= q < p < z₂`, `z₃ <= p * q < z₅`, `p * q^2 < z₆`. -/
def reg5Base (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₁ C.z₂).filter (fun x =>
    x.1 * x.2 * x.2 < C.X ∧ C.z₃ ≤ x.1 * x.2 ∧ x.1 * x.2 < C.z₅ ∧ x.1 * x.2 * x.2 < C.z₆)

/-- Region 6a (intermediate 2-step region): `z₁ <= q < p < z₂`, `p * q < z₂`, `p * q^2 < X`. -/
def reg6Base (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ x.1 * x.2 < C.z₂)

/-- Region 7 (`I₇`): `z₃ <= p < z₄`, `z₁ <= q < p`, `p * q^2 < X`, `z₆ <= p * q`. -/
def reg7 (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ C.z₆ ≤ x.1 * x.2)

/-- Region 8 (`I₈`): `z₃ <= p < z₄`, `z₁ <= q < p`, `z₃ <= p * q < z₅`, `z₆ <= p * q^2 < X`. -/
def reg8 (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₃ C.z₄).filter (fun x =>
    x.1 * x.2 * x.2 < C.X ∧ C.z₃ ≤ x.1 * x.2 ∧ x.1 * x.2 < C.z₅ ∧ C.z₆ ≤ x.1 * x.2 * x.2)

/-- Region 9a (intermediate 2-step region): `z₃ <= p < z₄`, `z₁ <= q < p`, `z₃ <= p * q < z₅`, `p * q^2 < z₆`. -/
def reg9Base (C : HarmanCutoffs) : Finset (ℕ × ℕ) :=
  (pairSet C C.z₃ C.z₄).filter (fun x =>
    x.1 * x.2 * x.2 < C.X ∧ C.z₃ ≤ x.1 * x.2 ∧ x.1 * x.2 < C.z₅ ∧ x.1 * x.2 * x.2 < C.z₆)

/-- Helper: expand a base pair set `S` by two Buchstab steps `(r, s)` keeping `noTypeII4` and
`p * q * r * s * s < X`. -/
def reg4Tuple (C : HarmanCutoffs) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((S.sigma (fun x => primeIco C.z₁ x.2)).sigma (fun y =>
    (primeIco C.z₁ y.2).filter (fun s =>
      noTypeII4 C y.1.1 y.1.2 y.2 s ∧ y.1.1 * y.1.2 * y.2 * s * s < C.X)))).image
    (fun z => (z.1.1.1, z.1.1.2, z.1.2, z.2))

def reg5 (C : HarmanCutoffs) : Finset (ℕ × ℕ × ℕ × ℕ) := reg4Tuple C (reg5Base C)
def reg6 (C : HarmanCutoffs) : Finset (ℕ × ℕ × ℕ × ℕ) := reg4Tuple C (reg6Base C)
def reg9 (C : HarmanCutoffs) : Finset (ℕ × ℕ × ℕ × ℕ) := reg4Tuple C (reg9Base C)

/-- Exact sum of all Type I (`z₁`-sifted) terms in Maynard Section 6. -/
noncomputable def harmanTypeISum (C : HarmanCutoffs) (w : ℕ → ℝ) : ℝ :=
  siftSum w C.X 1 C.z₁
  - ∑ p ∈ primeIco C.z₁ C.z₂, siftSum w C.X p C.z₁
  - ∑ p ∈ primeIco C.z₃ C.z₄, siftSum w C.X p C.z₁
  + ∑ x ∈ reg5Base C, siftSum w C.X (x.1 * x.2) C.z₁
  + ∑ x ∈ reg6Base C, siftSum w C.X (x.1 * x.2) C.z₁
  + ∑ x ∈ reg9Base C, siftSum w C.X (x.1 * x.2) C.z₁
  - ∑ x ∈ reg5Base C, ∑ r ∈ primeIco C.z₁ x.2, siftSum w C.X (x.1 * x.2 * r) C.z₁
  - ∑ x ∈ reg6Base C, ∑ r ∈ primeIco C.z₁ x.2, siftSum w C.X (x.1 * x.2 * r) C.z₁
  - ∑ x ∈ reg9Base C, ∑ r ∈ primeIco C.z₁ x.2, siftSum w C.X (x.1 * x.2 * r) C.z₁

/-- Helper for 4-tuple Type II terms over a base pair set `S`. -/
noncomputable def harmanTypeII4Sum (C : HarmanCutoffs) (S : Finset (ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2,
    ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
      ¬ noTypeII4 C x.1 x.2 r s ∧ x.1 * x.2 * r * s * s < C.X),
      siftSum w C.X (x.1 * x.2 * r * s) s

/-- Exact sum of all Type II terms (subset product in `[z₂, z₃) ∪ [z₅, z₆)`) in Maynard Section 6. -/
noncomputable def harmanTypeIISum (C : HarmanCutoffs) (w : ℕ → ℝ) : ℝ :=
  - ∑ p ∈ primeIco C.z₂ C.z₃, siftSum w C.X p p
  + ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)),
      siftSum w C.X (x.1 * x.2) x.2
  + ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)),
      siftSum w C.X (x.1 * x.2) x.2
  + ∑ x ∈ reg2 C,
      ∑ r ∈ (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
        (fun r => ¬ noTypeII3 C x.1 x.2 r),
        siftSum w C.X (x.1 * x.2 * r) r
  + harmanTypeII4Sum C (reg5Base C) w
  + harmanTypeII4Sum C (reg6Base C) w
  + harmanTypeII4Sum C (reg9Base C) w

/-- Helper for 4-tuple `n = 1` boundary terms (`p * q * r * s < X <= p * q * r * s^2`). -/
noncomputable def harmanBoundary4Sum (C : HarmanCutoffs) (S : Finset (ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2,
    ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
      C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X),
      w (x.1 * x.2 * r * s)

/-- Exact sum of all `n = 1` boundary terms (`d < X <= d * z`). -/
noncomputable def harmanBoundarySum (C : HarmanCutoffs) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
    w (x.1 * x.2)
  + ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
    w (x.1 * x.2)
  + harmanBoundary4Sum C (reg5Base C) w
  + harmanBoundary4Sum C (reg6Base C) w
  + harmanBoundary4Sum C (reg9Base C) w

/-- The 8 dropped nonnegative model-set sums `D₁, D₂, D₃₄, D₅, D₆, D₇, D₈, D₉`. -/
noncomputable def droppedD1 (C : HarmanCutoffs) : ℝ :=
  ∑ x ∈ reg1 C, siftSum oneWeight C.X (x.1 * x.2) x.2

noncomputable def droppedD2 (C : HarmanCutoffs) : ℝ :=
  ∑ x ∈ reg2 C, siftSum oneWeight C.X (x.1 * x.2) (Nat.sqrt (C.X / (x.1 * x.2)) + 1)

noncomputable def droppedD34 (C : HarmanCutoffs) : ℝ :=
  ∑ y ∈ reg34 C, siftSum oneWeight C.X (y.1 * y.2.1 * y.2.2) y.2.2

noncomputable def droppedD5 (C : HarmanCutoffs) : ℝ :=
  ∑ z ∈ reg5 C, siftSum oneWeight C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2

noncomputable def droppedD6 (C : HarmanCutoffs) : ℝ :=
  ∑ z ∈ reg6 C, siftSum oneWeight C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2

noncomputable def droppedD7 (C : HarmanCutoffs) : ℝ :=
  ∑ x ∈ reg7 C, siftSum oneWeight C.X (x.1 * x.2) x.2

noncomputable def droppedD8 (C : HarmanCutoffs) : ℝ :=
  ∑ x ∈ reg8 C, siftSum oneWeight C.X (x.1 * x.2) x.2

noncomputable def droppedD9 (C : HarmanCutoffs) : ℝ :=
  ∑ z ∈ reg9 C, siftSum oneWeight C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2

noncomputable def harmanDroppedModelSum (C : HarmanCutoffs) : ℝ :=
  droppedD1 C + droppedD2 C + droppedD34 C + droppedD5 C +
  droppedD6 C + droppedD7 C + droppedD8 C + droppedD9 C

/-- Expanding a 2-step base set `S` into Type I + Type II + boundary + dropped `reg4Tuple`. -/
lemma sum_two_steps_decomp (C : HarmanCutoffs) (S : Finset (ℕ × ℕ)) (w : ℕ → ℝ)
    (hS : ∀ x ∈ S, x.1.Prime ∧ x.2 ∈ primeIco C.z₁ x.1) :
    ∑ x ∈ S, siftSum w C.X (x.1 * x.2) x.2 =
      ∑ x ∈ S, siftSum w C.X (x.1 * x.2) C.z₁
      - ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2, siftSum w C.X (x.1 * x.2 * r) C.z₁
      + harmanTypeII4Sum C S w
      + harmanBoundary4Sum C S w
      + ∑ z ∈ reg4Tuple C S, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 := by
  have hstep : ∀ x ∈ S,
      siftSum w C.X (x.1 * x.2) x.2 =
        siftSum w C.X (x.1 * x.2) C.z₁
        - ∑ r ∈ primeIco C.z₁ x.2, siftSum w C.X (x.1 * x.2 * r) C.z₁
        + ∑ r ∈ primeIco C.z₁ x.2, ∑ s ∈ primeIco C.z₁ r,
            siftSum w C.X (x.1 * x.2 * r * s) s := by
    intro x hx
    have ⟨hp, hq⟩ := hS x hx
    have hq' := Finset.mem_filter.mp hq
    exact buchstab_two_steps C w hp.one_le hq'.2.one_le (Finset.mem_Ico.mp hq'.1).1
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hinner :
      ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2, ∑ s ∈ primeIco C.z₁ r,
          siftSum w C.X (x.1 * x.2 * r * s) s =
        harmanTypeII4Sum C S w + harmanBoundary4Sum C S w +
          ∑ z ∈ reg4Tuple C S, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 := by
    have hreg :
        ∑ z ∈ reg4Tuple C S, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 =
          ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2,
            ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
              noTypeII4 C x.1 x.2 r s ∧ x.1 * x.2 * r * s * s < C.X),
              siftSum w C.X (x.1 * x.2 * r * s) s := by
      unfold reg4Tuple
      rw [Finset.sum_image (fun a _ b _ h => by
        rcases a with ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        rcases b with ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rfl)]
      rw [Finset.sum_sigma, Finset.sum_sigma]
    rw [hreg]
    unfold harmanTypeII4Sum harmanBoundary4Sum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have ⟨hp, hq⟩ := hS x hx
    have hq_prime : x.2.Prime := (Finset.mem_filter.mp hq).2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_prime : r.Prime := (Finset.mem_filter.mp hr).2
    rw [sum_split_pred (primeIco C.z₁ r) (fun s => x.1 * x.2 * r * s * s < C.X)]
    rw [sum_split_pred ((primeIco C.z₁ r).filter (fun s => x.1 * x.2 * r * s * s < C.X))
      (fun s => noTypeII4 C x.1 x.2 r s)]
    have hfilt1 :
        ((primeIco C.z₁ r).filter (fun s => x.1 * x.2 * r * s * s < C.X)).filter
          (fun s => noTypeII4 C x.1 x.2 r s) =
        (primeIco C.z₁ r).filter (fun s =>
          noTypeII4 C x.1 x.2 r s ∧ x.1 * x.2 * r * s * s < C.X) := by
      ext s; simp only [Finset.mem_filter]; tauto
    have hfilt2 :
        ((primeIco C.z₁ r).filter (fun s => x.1 * x.2 * r * s * s < C.X)).filter
          (fun s => ¬ noTypeII4 C x.1 x.2 r s) =
        (primeIco C.z₁ r).filter (fun s =>
          ¬ noTypeII4 C x.1 x.2 r s ∧ x.1 * x.2 * r * s * s < C.X) := by
      ext s; simp only [Finset.mem_filter]; tauto
    have hbd :
        ∑ s ∈ (primeIco C.z₁ r).filter (fun s => ¬ x.1 * x.2 * r * s * s < C.X),
          siftSum w C.X (x.1 * x.2 * r * s) s =
        ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
          C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X),
          w (x.1 * x.2 * r * s) := by
      have hf : (primeIco C.z₁ r).filter (fun s => ¬ x.1 * x.2 * r * s * s < C.X) =
          (primeIco C.z₁ r).filter (fun s => C.X ≤ x.1 * x.2 * r * s * s) := by
        ext s; simp [not_lt]
      rw [hf]
      have hite :
          ∑ s ∈ (primeIco C.z₁ r).filter (fun s => C.X ≤ x.1 * x.2 * r * s * s),
            siftSum w C.X (x.1 * x.2 * r * s) s =
          ∑ s ∈ (primeIco C.z₁ r).filter (fun s => C.X ≤ x.1 * x.2 * r * s * s),
            if x.1 * x.2 * r * s < C.X then w (x.1 * x.2 * r * s) else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_filter.mp hs
        have hs_prime : s.Prime := (Finset.mem_filter.mp hs'.1).2
        have hd1 : 1 ≤ x.1 * x.2 * r * s :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.one_le hq_prime.one_le) hr_prime.one_le)
            hs_prime.one_le
        by_cases hlt : x.1 * x.2 * r * s < C.X
        · simp only [hlt, ↓reduceIte, siftSum]
          rw [siftSet_eq_singleton_of_mul_ge hd1 hlt hs'.2]
          simp
        · simp only [hlt, ↓reduceIte, siftSum]
          rw [siftSet_eq_empty_of_le (by omega)]
          simp
      rw [hite, ← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter]
      tauto
    rw [hfilt1, hfilt2, hbd]
    ring
  linarith

/-- Partition of `(pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X)` into
`reg6Base`, `inTypeII`, `reg5Base`, `reg2`, and `reg1`. -/
lemma sum_pairSet_low_partition (C : HarmanCutoffs) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X), f x =
      ∑ x ∈ reg6Base C, f x
      + ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)), f x
      + ∑ x ∈ reg5Base C, f x
      + ∑ x ∈ reg2 C, f x
      + ∑ x ∈ reg1 C, f x := by
  let S := (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X)
  let T := (pairSet C C.z₁ C.z₂).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2))
  have h12 := C.h12; have h23 := C.h23; have h34 := C.h34
  have h45 := C.h45; have h56 := C.h56
  have h35 : C.z₃ ≤ C.z₅ := le_trans h34 h45
  have hsub1 : S = reg6Base C ∪ (T ∪ (reg5Base C ∪ (reg2 C ∪ reg1 C))) := by
    ext x
    simp only [S, T, reg6Base, reg5Base, reg2, reg1, Finset.mem_union, Finset.mem_filter]
    simp only [inTypeII]
    constructor
    · rintro ⟨hx, hlt⟩
      by_cases h1 : x.1 * x.2 < C.z₂
      · exact Or.inl ⟨hx, hlt, h1⟩
      · by_cases h2 : x.1 * x.2 < C.z₃
        · exact Or.inr (Or.inl ⟨hx, hlt, Or.inl ⟨by omega, h2⟩⟩)
        · by_cases h3 : x.1 * x.2 < C.z₅
          · by_cases h4 : x.1 * x.2 * x.2 < C.z₆
            · exact Or.inr (Or.inr (Or.inl ⟨hx, hlt, by omega, h3, h4⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hlt, by omega, h3, by omega⟩)))
          · by_cases h5 : x.1 * x.2 < C.z₆
            · exact Or.inr (Or.inl ⟨hx, hlt, Or.inr ⟨by omega, h5⟩⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hlt, by omega⟩)))
    · rintro (⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩) <;>
        exact ⟨hx, hlt⟩
  have hd_21 : Disjoint (reg2 C) (reg1 C) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [reg2, reg1, Finset.mem_filter] at hx1 hx2; omega
  have hd_5_21 : Disjoint (reg5Base C) (reg2 C ∪ reg1 C) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [reg5Base, reg2, reg1, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    rcases hx2 with h | h <;> omega
  have hd_t_521 : Disjoint T (reg5Base C ∪ (reg2 C ∪ reg1 C)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [T, reg5Base, reg2, reg1, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    simp only [inTypeII] at hx1
    rcases hx1.2.2 with h | h <;> rcases hx2 with h2 | h2 | h2 <;> omega
  have hd_6_rest : Disjoint (reg6Base C) (T ∪ (reg5Base C ∪ (reg2 C ∪ reg1 C))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [T, reg6Base, reg5Base, reg2, reg1, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    simp only [inTypeII] at hx2
    rcases hx2 with ⟨_, _, h | h⟩ | h | h | h <;> omega
  calc
    ∑ x ∈ S, f x
        = ∑ x ∈ reg6Base C, f x +
          (∑ x ∈ T, f x + (∑ x ∈ reg5Base C, f x + (∑ x ∈ reg2 C, f x + ∑ x ∈ reg1 C, f x))) := by
      rw [hsub1, Finset.sum_union hd_6_rest, Finset.sum_union hd_t_521,
        Finset.sum_union hd_5_21, Finset.sum_union hd_21]
    _ = _ := by ring

/-- Partition of `(pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X)` into
`inTypeII`, `reg9Base`, `reg8`, and `reg7`. -/
lemma sum_pairSet_high_partition (C : HarmanCutoffs) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X), f x =
      ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2)), f x
      + ∑ x ∈ reg9Base C, f x
      + ∑ x ∈ reg8 C, f x
      + ∑ x ∈ reg7 C, f x := by
  let S := (pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X)
  let T := (pairSet C C.z₃ C.z₄).filter (fun x => x.1 * x.2 * x.2 < C.X ∧ inTypeII C (x.1 * x.2))
  have h12 := C.h12; have h23 := C.h23; have h34 := C.h34
  have h45 := C.h45; have h56 := C.h56; have hz1 := C.hz₁
  have hsub : S = T ∪ (reg9Base C ∪ (reg8 C ∪ reg7 C)) := by
    ext x
    simp only [S, T, reg9Base, reg8, reg7, Finset.mem_union, Finset.mem_filter]
    simp only [inTypeII]
    constructor
    · rintro ⟨hx, hlt⟩
      have hm := mem_pairSet.mp hx
      have hp_ge : C.z₃ ≤ x.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm.1).1).1
      have hq_ge : 1 ≤ x.2 := (Finset.mem_filter.mp hm.2).2.one_le
      have hpq_ge : C.z₃ ≤ x.1 * x.2 := le_trans hp_ge (Nat.le_mul_of_pos_right x.1 hq_ge)
      by_cases h1 : x.1 * x.2 < C.z₅
      · by_cases h2 : x.1 * x.2 * x.2 < C.z₆
        · exact Or.inr (Or.inl ⟨hx, hlt, hpq_ge, h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hx, hlt, hpq_ge, h1, by omega⟩))
      · by_cases h3 : x.1 * x.2 < C.z₆
        · exact Or.inl ⟨hx, hlt, Or.inr ⟨by omega, h3⟩⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hlt, by omega⟩))
    · rintro (⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩) <;> exact ⟨hx, hlt⟩
  have hd_87 : Disjoint (reg8 C) (reg7 C) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [reg8, reg7, Finset.mem_filter] at hx1 hx2; omega
  have hd_9_87 : Disjoint (reg9Base C) (reg8 C ∪ reg7 C) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [reg9Base, reg8, reg7, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    rcases hx2 with h | h <;> omega
  have hd_t_987 : Disjoint T (reg9Base C ∪ (reg8 C ∪ reg7 C)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [T, reg9Base, reg8, reg7, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    simp only [inTypeII] at hx1
    rcases hx1.2.2 with h | h <;> rcases hx2 with h2 | h2 | h2 <;> omega
  calc
    ∑ x ∈ S, f x
        = ∑ x ∈ T, f x + (∑ x ∈ reg9Base C, f x + (∑ x ∈ reg8 C, f x + ∑ x ∈ reg7 C, f x)) := by
      rw [hsub, Finset.sum_union hd_t_987, Finset.sum_union hd_9_87, Finset.sum_union hd_87]
    _ = _ := by ring

/-- Expanding `reg2` via upward Buchstab step to `max q (sqrt(X/(pq)) + 1)`. -/
lemma sum_reg2_decomp (C : HarmanCutoffs) (w : ℕ → ℝ) :
    ∑ x ∈ reg2 C, siftSum w C.X (x.1 * x.2) x.2 =
      ∑ x ∈ reg2 C, siftSum w C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1))
      + ∑ y ∈ reg34 C, siftSum w C.X (y.1 * y.2.1 * y.2.2) y.2.2
      + ∑ x ∈ reg2 C,
          ∑ r ∈ (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
            (fun r => ¬ noTypeII3 C x.1 x.2 r),
            siftSum w C.X (x.1 * x.2 * r) r := by
  have hstep : ∀ x ∈ reg2 C,
      siftSum w C.X (x.1 * x.2) x.2 =
        siftSum w C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1))
        + ∑ r ∈ primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1),
            siftSum w C.X (x.1 * x.2 * r) r := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hm := mem_pairSet.mp hx'.1
    have hp : x.1.Prime := (Finset.mem_filter.mp hm.1).2
    have hq : x.2.Prime := (Finset.mem_filter.mp hm.2).2
    have hb := buchstab_identity w C.X (x.1 * x.2) x.2
      (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1))
      (Nat.mul_pos hp.one_le hq.one_le) (le_max_left _ _)
    have hico : primeIco x.2 (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)) =
        primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1) := by
      ext r
      simp only [primeIco, Finset.mem_filter, Finset.mem_Ico]
      constructor <;> rintro ⟨⟨h1, h2⟩, hp'⟩ <;> exact ⟨⟨h1, by omega⟩, hp'⟩
    change siftSum w C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)) =
      siftSum w C.X (x.1 * x.2) x.2 -
        ∑ r ∈ primeIco x.2 (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)),
          siftSum w C.X (x.1 * x.2 * r) r at hb
    rw [hico] at hb
    linarith
  have hreg34 :
      ∑ y ∈ reg34 C, siftSum w C.X (y.1 * y.2.1 * y.2.2) y.2.2 =
        ∑ x ∈ reg2 C,
          ∑ r ∈ (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
            (fun r => noTypeII3 C x.1 x.2 r),
            siftSum w C.X (x.1 * x.2 * r) r := by
    unfold reg34
    rw [Finset.sum_image (fun a _ b _ h => by
      rcases a with ⟨⟨a1, a2⟩, a3⟩
      rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl)]
    rw [Finset.sum_sigma]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hreg34, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sum_split_pred (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1))
    (fun r => noTypeII3 C x.1 x.2 r) _

/-- Exact Combinatorial Harman Sieve Lower Bound (Maynard 2019, Section 6):
for any finite set `A`, density parameter `alpha >= 0`, and cutoffs `C`,
dropping the nonnegative `A`-contributions on the 8 regions yields the exact inequality
linking `#{p in A : p prime, p < X}` to the model-set difference
`alpha * (S(1_B, X, 1, z₄) - harmanDroppedModelSum C)` plus Type I, Type II, and boundary errors. -/
theorem harman_sieve_combinatorial_lower (C : HarmanCutoffs) (A : Finset ℕ) (α : ℝ)
    (hα : 0 ≤ α) :
    α * (siftSum oneWeight C.X 1 C.z₄ - harmanDroppedModelSum C)
      + harmanTypeISum C (fun n => indSet A n - α * oneWeight n)
      + harmanTypeIISum C (fun n => indSet A n - α * oneWeight n)
      + harmanBoundarySum C (fun n => indSet A n - α * oneWeight n)
      - 1 ≤
      ((A.filter (fun p => p.Prime ∧ p < C.X)).card : ℝ) := by
  let w : ℕ → ℝ := fun n => indSet A n - α * oneWeight n
  have hcard : siftSum (indSet A) C.X 1 C.z₄ - 1 ≤
      ((A.filter (fun p => p.Prime ∧ p < C.X)).card : ℝ) := by
    rw [C.hz₄_eq]
    exact card_primes_ge_siftSum_sub_one A C.X
  have hdiff : siftSum w C.X 1 C.z₄ =
      siftSum (indSet A) C.X 1 C.z₄ - α * siftSum oneWeight C.X 1 C.z₄ := by
    dsimp [w]
    rw [siftSum_sub, siftSum_const_mul]
  have hstage1 := harman_stage1_identity C w
  rw [← sum_pairSet (C := C) (a := C.z₁) (b := C.z₂) (f := fun x => siftSum w C.X (x.1 * x.2) x.2),
    ← sum_pairSet (C := C) (a := C.z₃) (b := C.z₄) (f := fun x => siftSum w C.X (x.1 * x.2) x.2)] at hstage1
  rw [sum_pairSet_split_boundary C C.z₁ C.z₂ w,
    sum_pairSet_split_boundary C C.z₃ C.z₄ w] at hstage1
  rw [sum_pairSet_low_partition C (fun x => siftSum w C.X (x.1 * x.2) x.2),
    sum_pairSet_high_partition C (fun x => siftSum w C.X (x.1 * x.2) x.2)] at hstage1
  have h5_mem : ∀ x ∈ reg5Base C, x.1.Prime ∧ x.2 ∈ primeIco C.z₁ x.1 := fun x hx => by
    have hm := mem_pairSet.mp (Finset.mem_filter.mp hx).1
    exact ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩
  have h6_mem : ∀ x ∈ reg6Base C, x.1.Prime ∧ x.2 ∈ primeIco C.z₁ x.1 := fun x hx => by
    have hm := mem_pairSet.mp (Finset.mem_filter.mp hx).1
    exact ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩
  have h9_mem : ∀ x ∈ reg9Base C, x.1.Prime ∧ x.2 ∈ primeIco C.z₁ x.1 := fun x hx => by
    have hm := mem_pairSet.mp (Finset.mem_filter.mp hx).1
    exact ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩
  rw [sum_two_steps_decomp C (reg5Base C) w h5_mem,
    sum_two_steps_decomp C (reg6Base C) w h6_mem,
    sum_two_steps_decomp C (reg9Base C) w h9_mem,
    sum_reg2_decomp C w] at hstage1
  have hD1 : -(α * droppedD1 C) ≤ ∑ x ∈ reg1 C, siftSum w C.X (x.1 * x.2) x.2 := by
    unfold droppedD1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => siftSum_diff_ge_neg A α C.X (x.1 * x.2) x.2
  have hD2 : -(α * droppedD2 C) ≤
      ∑ x ∈ reg2 C, siftSum w C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)) := by
    unfold droppedD2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := siftSum_diff_ge_neg A α C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1))
    have h2 : siftSum oneWeight C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)) ≤
        siftSum oneWeight C.X (x.1 * x.2) (Nat.sqrt (C.X / (x.1 * x.2)) + 1) :=
      siftSum_mono_z (fun _ => by unfold oneWeight; norm_num) (le_max_right _ _)
    nlinarith
  have hD34 : -(α * droppedD34 C) ≤
      ∑ y ∈ reg34 C, siftSum w C.X (y.1 * y.2.1 * y.2.2) y.2.2 := by
    unfold droppedD34; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun y _ => siftSum_diff_ge_neg A α C.X (y.1 * y.2.1 * y.2.2) y.2.2
  have hD5 : -(α * droppedD5 C) ≤
      ∑ z ∈ reg5 C, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 := by
    unfold droppedD5 reg5; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun z _ => siftSum_diff_ge_neg A α C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2
  have hD6 : -(α * droppedD6 C) ≤
      ∑ z ∈ reg6 C, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 := by
    unfold droppedD6 reg6; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun z _ => siftSum_diff_ge_neg A α C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2
  have hD7 : -(α * droppedD7 C) ≤ ∑ x ∈ reg7 C, siftSum w C.X (x.1 * x.2) x.2 := by
    unfold droppedD7; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => siftSum_diff_ge_neg A α C.X (x.1 * x.2) x.2
  have hD8 : -(α * droppedD8 C) ≤ ∑ x ∈ reg8 C, siftSum w C.X (x.1 * x.2) x.2 := by
    unfold droppedD8; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => siftSum_diff_ge_neg A α C.X (x.1 * x.2) x.2
  have hD9 : -(α * droppedD9 C) ≤
      ∑ z ∈ reg9 C, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 := by
    unfold droppedD9 reg9; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun z _ => siftSum_diff_ge_neg A α C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2
  have hdecomp :
      siftSum w C.X 1 C.z₄ =
        harmanTypeISum C w + harmanTypeIISum C w + harmanBoundarySum C w
        + ∑ x ∈ reg1 C, siftSum w C.X (x.1 * x.2) x.2
        + ∑ x ∈ reg2 C, siftSum w C.X (x.1 * x.2) (max x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1))
        + ∑ y ∈ reg34 C, siftSum w C.X (y.1 * y.2.1 * y.2.2) y.2.2
        + ∑ z ∈ reg5 C, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2
        + ∑ z ∈ reg6 C, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2
        + ∑ x ∈ reg7 C, siftSum w C.X (x.1 * x.2) x.2
        + ∑ x ∈ reg8 C, siftSum w C.X (x.1 * x.2) x.2
        + ∑ z ∈ reg9 C, siftSum w C.X (z.1 * z.2.1 * z.2.2.1 * z.2.2.2) z.2.2.2 := by
    unfold harmanTypeISum harmanTypeIISum harmanBoundarySum reg5 reg6 reg9
    linarith
  unfold harmanDroppedModelSum
  linarith

end HarmanDecomposition

end Maynard2019PrimesMissingDecimalDigit
