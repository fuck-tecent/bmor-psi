import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Rows
import Conjectures.Goldbach.Ogp00ElliottAll.Trace17

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksRankProbability

open Finset


lemma prod_primeFactors_dvd (z : G) : (∏ p ∈ z.primeFactors, p) ∣ z := by
  refine Finset.prod_dvd_of_coprime ?_ (fun _ hp => dvd_of_mem_primeFactors hp)
  exact fun _ hp _ hq hne =>
    (coprime_primes (prime_of_mem_primeFactors hp) (prime_of_mem_primeFactors hq)).mpr hne

lemma card_primeFactors_le_log_two (n : G) (hn : n ≠ 0) :
    n.primeFactors.card ≤ Nat.log 2 (gnorm n) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc
    2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, gnorm p :=
      pow_card_le_prod _ _ _ (fun p hp => (prime_of_mem_primeFactors hp).two_le)
    _ = gnorm (∏ p ∈ n.primeFactors, p) := (gnorm_prod _ (fun p => p)).symm
    _ ≤ gnorm n := gnorm_le_of_dvd hn (prod_primeFactors_dvd n)

lemma card_prime_divisors_le_log (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p)
    (z : G) (hz : z ≠ 0) :
    (P.filter (fun p : G => (p : G) ∣ z)).card ≤ Nat.log 2 (gnorm z) := by
  apply (card_le_card ?_).trans (card_primeFactors_le_log_two _ (by simpa using hz))
  intro p hp
  obtain ⟨hp, hd⟩ := mem_filter.mp hp
  exact mem_primeFactors.mpr ⟨hP p hp, hd, by simpa using hz⟩

namespace FiniteLaw
open DyadicChowlaOai007.TwoPointCorrelations.FiniteLaw

lemma prime_divisibility_probability (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p)
    (μ : FiniteLaw P) (α : ℝ) (hα : 0 ≤ α) (hμ : ∀ p, μ.weight p ≤ α)
    (z : G) (hz : z ≠ 0) :
    μ.probability (fun p => (p.val : G) ∣ z) ≤ α * (Nat.log 2 (gnorm z) : ℝ) := by
  classical
  let S : Finset P := univ.filter (fun p => (p.val : G) ∣ z)
  have hc : S.card ≤ Nat.log 2 (gnorm z) := by
    apply (card_le_card_of_injOn (fun p : P => p.val) ?_ ?_).trans
      (card_prime_divisors_le_log P hP z hz)
    · intro p hp
      exact mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
    · intro p _ q _ hpq
      exact Subtype.ext hpq
  have heq : μ.probability (fun p => (p.val : G) ∣ z) = ∑ p ∈ S, μ.weight p := by
    simp [probability, average, S, sum_filter]
  rw [heq]
  calc
    ∑ p ∈ S, μ.weight p ≤ ∑ _p ∈ S, α := sum_le_sum (fun p _ => hμ p)
    _ = α * S.card := by simp [mul_comm]
    _ ≤ α * (Nat.log 2 (gnorm z) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hα

theorem zero_set_product_bound {Y ι : Type*} [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : FiniteLaw Y) (v : Y → ι → G) (α β : ℝ) (hβ : 0 ≤ β)
    (hzero : ∀ S : Finset ι,
      μ.average (fun y => ∏ i ∈ S, if v y i = 0 then (1 : ℝ) else 0) ≤ α ^ S.card) :
    μ.average (fun y => ∏ i, if v y i = 0 then (1 : ℝ) else β) ≤
      (α + β) ^ Fintype.card ι := by
  classical
  calc
    _ ≤ μ.average (fun y => ∏ i, ((if v y i = 0 then (1 : ℝ) else 0) + β)) := by
      apply μ.average_mono
      intro y
      apply prod_le_prod₀
      · intro i _
        split_ifs <;> positivity
      · intro i _
        split_ifs <;> linarith
    _ = ∑ S : Finset ι, μ.average (fun y =>
        (∏ i ∈ S, if v y i = 0 then (1 : ℝ) else 0) * β ^ Sᶜ.card) := by
      simp_rw [Fintype.prod_add, prod_const]
      exact μ.average_sum _
    _ ≤ ∑ S : Finset ι, α ^ S.card * β ^ Sᶜ.card := by
      apply sum_le_sum
      intro S _
      rw [μ.average_mul_const]
      exact mul_le_mul_of_nonneg_right (hzero S) (pow_nonneg hβ _)
    _ = (α + β) ^ Fintype.card ι := by
      simpa only [prod_const, card_univ] using
        (Fintype.prod_add (fun _ : ι => α) (fun _ : ι => β)).symm

end FiniteLaw

end MWalksRankProbability

section MBoundsRandomPrimeRank

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def primeDifference (P : Finset G) (B : Matrix ι ι G)
    (y z : ι → P) : ι → G :=
  B *ᵥ ((fun j => ((y j).val : G)) - (fun j => ((z j).val : G)))

lemma average_probability_comm {A C : Type*} [Fintype A] [Fintype C]
    (μ : FiniteLaw A) (ν : FiniteLaw C) (E : A → C → Prop) :
    μ.average (fun x => ν.probability (E x)) =
      ν.average (fun y => μ.probability (fun x => E x y)) := by
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem random_prime_rank_squared
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (B : Matrix ι ι G) (hB : B.det ≠ 0) (f : (ι → P) → ι → G)
    (M : ℕ) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ p, μ.weight p ≤ α)
    (hsize : ∀ y z : ι → P, ∀ i, gnorm (primeDifference P B y z i) ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ι => μ)
    (ν.average (fun c => ν.probability (fun y =>
      ∀ i, ((c i).val : G) ∣ (B *ᵥ (fun j => ((y j).val : G)) + f c) i))) ^ 2 ≤
        (α * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ι := by
  classical
  dsimp only
  let ν := FiniteLaw.independent (fun _ : ι => μ)
  let E (c y : ι → P) : Prop :=
    ∀ i, ((c i).val : G) ∣ (B *ᵥ (fun j => ((y j).val : G)) + f c) i
  let D (c y z : ι → P) : Prop := ∀ i, ((c i).val : G) ∣ primeDifference P B y z i
  have hd (c y z : ι → P) (hy : E c y) (hz : E c z) : D c y z := by
    intro i
    have h := dvd_sub (hy i) (hz i)
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub, primeDifference, Matrix.mulVec_sub,
      Pi.sub_apply] using h
  have hs := FiniteLaw.two_sample_bound ν ν E D hd
  have hreorder : ν.average (fun c => ν.average (fun y => ν.probability (D c y))) =
      (ν.product ν).average (fun yz => ν.probability (fun c => D c yz.1 yz.2)) := by
    rw [FiniteLaw.average_product, ν.average_comm]
    apply congrArg (ν.average)
    funext y
    exact average_probability_comm ν ν (fun c z => D c y z)
  rw [hreorder] at hs
  let β := α * (Nat.log 2 M : ℝ)
  have hβ : 0 ≤ β := mul_nonneg hα (Nat.cast_nonneg _)
  have hcontrols (y z : ι → P) :
      ν.probability (fun c => D c y z) ≤
        ∏ i, if primeDifference P B y z i = 0 then (1 : ℝ) else β := by
    rw [show ν.probability (fun c => D c y z) =
        ∏ i, μ.probability (fun p => (p.val : G) ∣ primeDifference P B y z i) from
          FiniteLaw.independent_probability_all (fun _ : ι => μ)
            (fun i p => (p.val : G) ∣ primeDifference P B y z i)]
    apply prod_le_prod₀
    · intro i _
      exact μ.probability_nonneg _
    · intro i _
      by_cases hi : primeDifference P B y z i = 0
      · simp [hi, FiniteLaw.probability]
      · rw [ite_eq_right hi]
        apply (FiniteLaw.prime_divisibility_probability P hP μ α hα hatom _ hi).trans
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log_mono_right (hsize y z i)) hα
  have hzero (S : Finset ι) :
      (ν.product ν).average (fun yz =>
        ∏ i ∈ S, if primeDifference P B yz.1 yz.2 i = 0 then (1 : ℝ) else 0) ≤ α ^ S.card := by
    rw [FiniteLaw.average_product, ν.average_comm]
    apply (ν.average_mono (g := fun _ => α ^ S.card) ?_).trans_eq (ν.average_const _)
    intro z
    have heq : ν.average (fun x =>
        ∏ i ∈ S, if primeDifference P B x z i = 0 then (1 : ℝ) else 0) =
        ν.probability (fun x => ∀ i ∈ S, primeDifference P B x z i = 0) := by
      unfold FiniteLaw.probability
      apply congrArg ν.average
      funext x
      by_cases hx : ∀ i ∈ S, primeDifference P B x z i = 0 <;>
        simp [Finset.prod_boole, hx]
    rw [heq]
    have hv : Function.Injective (fun p : P => (p.val : G)) := by
      intro p q hpq
      apply Subtype.ext
      exact hpq
    exact FiniteLaw.zero_rows_probability (fun _ : ι => μ)
      (fun p : P => (p.val : G)) hv
      B hB S z α hα (fun _ => hatom)
  calc
    _ ≤ (ν.product ν).average (fun yz => ν.probability (fun c => D c yz.1 yz.2)) := hs
    _ ≤ (ν.product ν).average (fun yz =>
        ∏ i, if primeDifference P B yz.1 yz.2 i = 0 then (1 : ℝ) else β) :=
      (ν.product ν).average_mono (fun yz => hcontrols yz.1 yz.2)
    _ ≤ (α + β) ^ Fintype.card ι :=
      FiniteLaw.zero_set_product_bound (ν.product ν) (fun yz => primeDifference P B yz.1 yz.2)
        α β hβ hzero
    _ = _ := by congr 1; dsimp [β]; ring

theorem random_prime_rank_bound
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (B : Matrix ι ι G) (hB : B.det ≠ 0) (f : (ι → P) → ι → G)
    (M : ℕ) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ p, μ.weight p ≤ α)
    (hsize : ∀ y z : ι → P, ∀ i, gnorm (primeDifference P B y z i) ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ι => μ)
    ν.average (fun c => ν.probability (fun y =>
      ∀ i, ((c i).val : G) ∣ (B *ᵥ (fun j => ((y j).val : G)) + f c) i)) ≤
        Real.sqrt ((α * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ι) := by
  exact Real.le_sqrt_of_sq_le (random_prime_rank_squared P hP μ B hB f M α hα hatom hsize)

end MBoundsRandomPrimeRank
