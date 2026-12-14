import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Attach
import Conjectures.Goldbach.Ogp00ElliottAll.Trace21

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

section MWalksRetainedWitnessProbability

open Finset
open scoped Classical

noncomputable def freshWitnessCoordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → G) (S : Finset ι) (word : Fin n → List SignedStep) : Finset ι :=
  univ.filter (fun i => i ∉ S ∧ ∃ j, p i ∈ wordDivisorPrimeSupport (word j))

def RetainedWitnessTests {ι : Type*} {n : ℕ} [DecidableEq ι]
    (p : ι → G) (S : Finset ι) (h : G) (B : ℕ) (word : Fin n → List SignedStep)
    (attachment : Fin n → G) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ (j : Fin n) (k : Fin (word j).length),
    p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
      (resDigit (p i) ((x i).val)) =
        -(gModMk (p i) ((attachment j + wordDisplacement h ((word j).take k.val) : G)))

theorem retained_witness_probability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B : ℕ) (h : G) (p : ι → G) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → G) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
      (RetainedWitnessTests p S h B word attachment) ≤
      ∏ i ∈ freshWitnessCoordinates p S word, (gnorm (p i) : ℝ)⁻¹ := by
  let E (i : ι) (v : Fin B) : Prop := i ∉ S →
    ∀ (j : Fin n) (k : Fin (word j).length),
      p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
        (resDigit (p i) (v.val)) =
          -(gModMk (p i) ((attachment j + wordDisplacement h ((word j).take k.val) : G)))
  change (FiniteLaw.independent _).probability (fun x => ∀ i, E i (x i)) ≤ _
  rw [FiniteLaw.independent_probability_all]
  unfold freshWitnessCoordinates
  rw [prod_filter]
  apply prod_le_prod₀
  · intro i _
    exact FiniteLaw.probability_nonneg _ _
  · intro i _
    by_cases hi : i ∉ S ∧ ∃ j, p i ∈ wordDivisorPrimeSupport (word j)
    · rw [ite_eq_left hi]
      obtain ⟨j, hj⟩ := hi.2
      obtain ⟨k, hk⟩ := (mem_wordDivisorPrimeSupport (word j) (p i)).mp hj
      exact ((uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i)).probability_mono_of_imp
        (fun v hv => hv hi.1 j k hk)).trans_eq (uniformResidueLaw_mod_eq B (p i) (hp i) (hpB i) _)
    · rw [ite_eq_right hi]
      exact FiniteLaw.probability_le_one _ _

end MWalksRetainedWitnessProbability

section MWalksWitnessReciprocalUnion

open Finset
open scoped Classical

lemma reciprocal_union_split {ι : Type*} [DecidableEq ι] (M W : Finset ι) (weight : ι → ℝ) :
    (∏ i ∈ M, weight i) * (∏ i ∈ W \ M, weight i) = ∏ i ∈ M ∪ W, weight i := by
  have hd : Disjoint M (W \ M) := by
    apply disjoint_left.mpr
    intro i hi hwi
    exact (mem_sdiff.mp hwi).2 hi
  rw [← prod_union hd]
  congr 1
  ext i
  simp only [mem_union, mem_sdiff]
  tauto

lemma freshWitnessCoordinates_eq_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → G) (S : Finset ι) (word : Fin n → List SignedStep) :
    freshWitnessCoordinates p S word =
      (univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (word j))) \ S := by
  ext i
  simp only [freshWitnessCoordinates, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto

theorem main_witness_reciprocal_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → G) (S : Finset ι) (word : Fin n → List SignedStep) :
    (∏ i ∈ S, (gnorm (p i) : ℝ)⁻¹) *
        (∏ i ∈ freshWitnessCoordinates p S word, (gnorm (p i) : ℝ)⁻¹) =
      ∏ i ∈ S ∪ univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (word j)),
        (gnorm (p i) : ℝ)⁻¹ := by
  rw [freshWitnessCoordinates_eq_diff]
  exact reciprocal_union_split _ _ _

end MWalksWitnessReciprocalUnion
