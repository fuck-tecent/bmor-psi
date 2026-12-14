import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Residues
import Conjectures.Goldbach.Ogp05DiskAll.Forbidden
import Conjectures.Goldbach.Ogp05DiskAll.Witness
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

section MBoundsPositiveWordProbability
def wordDivisorPrimeSupport (w : List SignedStep) : Finset G :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)

lemma mem_wordDivisorPrimeSupport (w : List SignedStep) (p : G) :
    p ∈ wordDivisorPrimeSupport w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get

def ResiduePositiveWord {ι : Type*} (p : ι → G) (h : G) (w : List SignedStep)
    (r : ∀ i, GMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -(gModMk (p i) ((wordDisplacement h (w.take k.val) : G)))

theorem residuePositiveWord_iff {ι : Type*} (p : ι → G) (h : G)
    (w : List SignedStep) (r : ∀ i, GMod (p i)) (n : G)
    (hn : ∀ i, (gModMk (p i) (n)) = r i)
    (hsq : ∀ a ∈ w, Canonical (a.padding * a.tuple))
    (hcover : ∀ q ∈ wordDivisorPrimeSupport w, ∃ i, p i = q) :
    ResiduePositiveWord p h w r ↔ PositiveWord h n w := by
  rw [positiveWord_iff_prime_tests h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ wordDivisorPrimeSupport w :=
      (mem_wordDivisorPrimeSupport w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (residue_offset_divisibility (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (residue_offset_divisibility (r i) n _ (hn i)).mp (hn' k (p i) hi)

end MBoundsPositiveWordProbability
section MBoundsPaddingResidueEvent

open Finset
open scoped Classical

noncomputable def paddingPrimeSupport {R : ℕ} (q : Fin R → G) : Finset G :=
  univ.biUnion (fun i => (q i).primeFactors)

end MBoundsPaddingResidueEvent

section MBoundsResidueWordDependence

open Finset
open scoped Classical

def AttachedResiduePositiveWord {ι : Type*} (p : ι → G) (h : G)
    (w : List SignedStep) (attachment : G) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      (resDigit (p i) ((x i).val)) =
        -(gModMk (p i) ((attachment + wordDisplacement h (w.take k.val) : G)))

lemma divisor_prime_in_word_support (w : List SignedStep) (p : G) (hp : IsPrimaryPrime p)
    (hsq : ∀ t ∈ w, Canonical t.tuple) (hpad : ∀ t ∈ w, ¬p ∣ t.padding)
    (k : Fin w.length) (hk : p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
    p ∈ wordPrimeSupport w := by
  have ht : w.get k ∈ w := List.get_mem w k
  have hd := (mem_primeFactors.mp hk).2.1
  have hdt : p ∣ (w.get k).tuple := (hp.2.dvd_or_dvd hd).resolve_left (hpad _ ht)
  exact (mem_wordPrimeSupport p w).mpr
    ⟨w.get k, ht, mem_primeFactors.mpr ⟨hp, hdt, (hsq _ ht).ne_zero⟩⟩

lemma attached_residue_test_depends {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ι → G) (h : G) (B : ℕ) (w : List SignedStep) (attachment : G)
    (hsq : ∀ t ∈ w, Canonical t.tuple)
    (hprime : ∀ i ∈ S, IsPrimaryPrime (p i)) (hpad : ∀ i ∈ S, ∀ t ∈ w, ¬p i ∣ t.padding)
    (outside : {i // i ∉ S} → Fin B) :
    DependsOn (wordCoordinateSupport (fun i : S => p i) w)
      (fun z : S → Fin B => decide (AttachedResiduePositiveWord p h w attachment B
        (joinCoordinates S z outside))) := by
  intro z z' hzz
  apply decide_eq_decide.mpr
  have he (k : Fin w.length) (i : ι)
      (hi : p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
      joinCoordinates S z outside i = joinCoordinates S z' outside i := by
    by_cases his : i ∈ S
    · have hpw := divisor_prime_in_word_support w (p i) (hprime i his) hsq (hpad i his) k hi
      have hz := hzz ⟨i, his⟩ (mem_filter.mpr ⟨mem_univ _, hpw⟩)
      simpa only [joinCoordinates, his, dite_true] using hz
    · simp only [joinCoordinates, his, dite_false]
  constructor
  · intro hz k i hi
    rw [← he k i hi]
    exact hz k i hi
  · intro hz k i hi
    rw [he k i hi]
    exact hz k i hi

end MBoundsResidueWordDependence

section MWalksAttachedResidueLift

open scoped Classical

theorem attached_residue_words_common_origin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B : ℕ) (h : G) (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i)) (hinj : Function.Injective p)
    (x : ι → Fin B) (word : Fin n → List SignedStep) (attachment : Fin n → G)
    (hsq : ∀ j t, t ∈ word j → Canonical (t.padding * t.tuple))
    (hcover : ∀ j q, q ∈ wordDivisorPrimeSupport (word j) → ∃ i, p i = q)
    (htest : ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B x) :
    ∃ origin : G, ∀ j, PositiveWord h (origin + attachment j) (word j) := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => IsCoprime (p i) (p j)) := by
    intro i j hij
    exact (coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let r (i : ι) : GMod (p i) := (resDigit (p i) ((x i).val))
  obtain ⟨origin, horigin⟩ := exists_common_integer_residue p hcop r
  refine ⟨origin, ?_⟩
  intro j
  let rj (i : ι) : GMod (p i) := r i + (gModMk (p i) (attachment j))
  have hj : ∀ i, (gModMk (p i) ((origin + attachment j : G))) = rj i := by
    intro i
    simp only [map_add, horigin, rj]
  apply (residuePositiveWord_iff p h (word j) rj (origin + attachment j)
    hj (hsq j) (hcover j)).mp
  intro k i hi
  have ht := htest j k i hi
  change r i = -(gModMk (p i) ((attachment j + wordDisplacement h ((word j).take k.val) : G))) at ht
  rw [map_add] at ht
  change r i + (gModMk (p i) (attachment j)) = _
  rw [ht]
  ring

end MWalksAttachedResidueLift
