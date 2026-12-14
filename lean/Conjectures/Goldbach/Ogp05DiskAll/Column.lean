import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.RankEvent
import Conjectures.Goldbach.Ogp05DiskAll.Holes
import Conjectures.Goldbach.Ogp00ElliottAll.Trace19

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

section MBoundsFixedColumnWords

structure ColumnWordPattern (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → G
  otherColumns : ℕ → G

namespace ColumnWordPattern

variable {α : Type*}

def step (w : ColumnWordPattern α) (value : α → G) (j : ℕ) : SignedStep where
  forward := w.forward j
  tuple := value (w.label j) * w.otherColumns j
  padding := w.padding j

def word (w : ColumnWordPattern α) (value : α → G) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)

def coefficient (w : ColumnWordPattern α) (h : G) (j : ℕ) : G :=
  (if w.forward j then 1 else -1) * (h : G) * w.padding j * w.otherColumns j

@[simp] lemma word_length (w : ColumnWordPattern α) (value : α → G) :
    (w.word value).length = w.length := by simp [word]

lemma displacement (w : ColumnWordPattern α) (h : G) (value : α → G)
    (j : ℕ) (hj : j < w.length) :
    wordStepDisplacement h (w.word value) j = w.coefficient h j * value (w.label j) := by
  rw [wordStepDisplacement_getElem h (w.word value) j (by simpa using hj)]
  simp only [word, List.getElem_ofFn, step, SignedStep.displacement, coefficient]
  ring

lemma coefficient_abs (w : ColumnWordPattern α) (h : G) (j : ℕ) :
    gnorm (w.coefficient h j) = gnorm h * gnorm (w.padding j) * gnorm (w.otherColumns j) := by
  cases hb : w.forward j <;> simp [coefficient, hb, gnorm_mul, gnorm_neg, gnorm_one]

lemma coefficient_bound (w : ColumnWordPattern α) (h : G) (Q D : ℕ)
    (hq : ∀ j < w.length, gnorm (w.padding j) ≤ Q)
    (hd : ∀ j < w.length, gnorm (w.otherColumns j) ≤ D) :
    ∀ j < w.length, gs (w.coefficient h j) ≤ ((gnorm h * Q * D : ℕ) : ℝ) := by
  intro j hj
  apply gs_le
  rw [coefficient_abs]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hq j hj)) (hd j hj)

theorem high_rank_event_bound [Fintype α] [DecidableEq α]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : ColumnWordPattern α) (h : G) (Q D B : ℕ)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (hbound : ∀ p ∈ P, gnorm p ≤ B)
    (hq : ∀ j < w.length, gnorm (w.padding j) ≤ Q)
    (hd : ∀ j < w.length, gnorm (w.otherColumns j) ≤ D)
    (left right : ρ → ℕ) (control : ρ → α)
    (hl : ∀ i, left i ≤ w.length) (hr : ∀ i, right i ≤ w.length)
    (hind : LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture w.label (fun j => (w.coefficient h j : ℂ)) (left i) -
        formalDeparture w.label (fun j => (w.coefficient h j : ℂ)) (right i))
      (fun i => Pi.basisFun ℂ α (control i))))
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (base : (α → P) → G) (E : (α → P) → Prop)
    (hlit : ∀ x, E x → ∀ i, ((x (control i)).val : G) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (left i)))
    (hrit : ∀ x, E x → ∀ i, ((x (control i)).val : G) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (right i))) :
    (FiniteLaw.independent (fun _ : α => μ)).probability E ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (rankProduct (2 * w.length * (gnorm h * Q * D) * B)) : ℝ))) ^ Fintype.card ρ) := by
  apply high_rank_column_event_bound P hP μ w.label (w.coefficient h) left right control
    hind w.length (gnorm h * Q * D) B hl hr (w.coefficient_bound h Q D hq hd) hbound a ha hatom
    h (fun x => w.word (fun z => (x z).val)) base E
  · intro x _ j hj
    exact w.displacement h _ j (by simpa using hj)
  · intro x _ i
    simpa using hl i
  · intro x _ i
    simpa using hr i
  · exact hlit
  · exact hrit

end ColumnWordPattern

end MBoundsFixedColumnWords

section MBoundsReciprocalColumnRank
namespace ColumnWordPattern

open Finset
open scoped Classical

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

theorem reciprocal_high_rank_bound
    (w : ColumnWordPattern α) (h : G) (Q D B H : ℕ)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p)
    (hV : 0 < primeHarmonicMass P) (hH : 0 < H)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hbound : ∀ p ∈ P, gnorm p ≤ B)
    (hq : ∀ j < w.length, gnorm (w.padding j) ≤ Q)
    (hd : ∀ j < w.length, gnorm (w.otherColumns j) ≤ D)
    (left right : ρ → ℕ) (control : ρ → α)
    (hl : ∀ i, left i ≤ w.length) (hr : ∀ i, right i ≤ w.length)
    (hind : LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture w.label (fun j => (w.coefficient h j : ℂ)) (left i) -
        formalDeparture w.label (fun j => (w.coefficient h j : ℂ)) (right i))
      (fun i => Pi.basisFun ℂ α (control i))))
    (base : (α → P) → G) (E : (α → P) → Prop)
    (hlit : ∀ x, E x → ∀ i, ((x (control i)).val : G) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (left i)))
    (hrit : ∀ x, E x → ∀ i, ((x (control i)).val : G) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (right i))) :
    (∑ x : α → P, if E x then ∏ z, (gnorm (x z).val : ℝ)⁻¹ else 0) ≤
      primeHarmonicMass P ^ Fintype.card α *
        Real.sqrt (((primeHarmonicMass P * H)⁻¹ *
          (1 + (Nat.log 2 (rankProduct (2 * w.length * (gnorm h * Q * D) * B)) : ℝ))) ^ Fintype.card ρ) := by
  apply primeReciprocalLaw_restore_bound P hV E
  exact w.high_rank_event_bound h Q D B P hP (primeReciprocalLaw P hV)
    hbound hq hd left right control hl hr hind (primeHarmonicMass P * H)⁻¹
    (by positivity) (primeReciprocalLaw_atom_le P hV H hH hlo) base E hlit hrit

end ColumnWordPattern
end MBoundsReciprocalColumnRank

section MWalksColumnWordGeometry

open Finset

namespace ColumnWordPattern

variable {α : Type*}

lemma constant_run_coefficient_ne_zero (w : ColumnWordPattern α) (h : G)
    (value : α → G) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (z : α)
    (hconst : ∀ t ∈ Ico a b, w.label t = z)
    (hnonzero : wordDisplacement h (wordSlice (w.word value) a b) ≠ 0) :
    (∑ t ∈ Ico a b, w.coefficient h t) ≠ 0 := by
  intro hz
  apply hnonzero
  rw [wordSlice_displacement h (w.word value) hab]
  change (∑ t ∈ Ico a b, wordStepDisplacement h (w.word value) t) = 0
  calc
    _ = ∑ t ∈ Ico a b, w.coefficient h t * (value z : G) := by
      apply sum_congr rfl
      intro t ht
      rw [w.displacement h value t ((mem_Ico.mp ht).2.trans_le hb), hconst t ht]
    _ = (∑ t ∈ Ico a b, w.coefficient h t) * (value z : G) := (sum_mul _ _ _).symm
    _ = 0 := by rw [hz, zero_mul]

lemma constant_run_real_coefficient_ne_zero (w : ColumnWordPattern α) (h : G)
    (value : α → G) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (z : α)
    (hconst : ∀ t ∈ Ico a b, w.label t = z)
    (hnonzero : wordDisplacement h (wordSlice (w.word value) a b) ≠ 0) :
    (∑ t ∈ Ico a b, (w.coefficient h t : ℂ)) ≠ 0 := by
  have hn := w.constant_run_coefficient_ne_zero h value a b hab hb z hconst hnonzero
  rw [← map_sum]
  exact mt GaussianInt.toComplex_eq_zero.mp hn

end ColumnWordPattern

end MWalksColumnWordGeometry

section MWalksColumnBlockGeometry
namespace ColumnWordPattern

open Finset

variable {α : Type*}

theorem label_intervals_of_prime_intervals (w : ColumnWordPattern α) (value : α → G)
    (hvalue : Function.Injective value) (hprime : ∀ z, IsPrimaryPrime (value z))
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    (hinterval : TuplePrimeIntervals (w.word value)) :
    ∀ i j k : Fin w.length, i ≤ j → j ≤ k → w.label i = w.label k → w.label j = w.label i := by
  have hmem (i : Fin w.length) : TuplePrimeAt (w.word value) (value (w.label i)) i := by
    apply (tuplePrimeAt_iff_getElem _ _ i (by simp)).mpr
    refine ⟨hprime _, ?_⟩
    simp [word, step]
  intro i j k hij hjk heq
  have hpk : TuplePrimeAt (w.word value) (value (w.label i)) k := by
    simpa only [heq] using hmem k
  have hpj := hinterval (value (w.label i)) i j k hij hjk (by simp) (hmem i) hpk
  have hdiv := ((tuplePrimeAt_iff_getElem _ _ j (by simp)).mp hpj).2
  simp only [word, List.getElem_ofFn, step] at hdiv
  have hval : value (w.label i) ∣ value (w.label j) :=
    ((hprime _).2.dvd_or_dvd hdiv).resolve_right (hother _ j j.isLt)
  have he : value (w.label i) = value (w.label j) :=
    (prime_dvd_prime_iff_eq (hprime _) (hprime _)).mp hval
  exact hvalue he.symm

theorem positive_block_geometry (w : ColumnWordPattern α) (value : α → G)
    (hvalue : Function.Injective value) (hprime : ∀ z, IsPrimaryPrime (value z))
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h : G} {s J : ℕ} {supply : G → G → Prop} {x : G}
    (hw : PositiveWord h x (w.word value)) (hh : h ≠ 0)
    (hlen : w.length ≤ s)
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, a.padding ≠ 0)
    (hsq : ∀ a ∈ w.word value, Canonical a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : (w.word value).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y) :
    (∀ i j k : Fin w.length, i ≤ j → j ≤ k → w.label i = w.label k → w.label j = w.label i) ∧
      ∀ a b z, a < b → b ≤ w.length →
        (∀ t ∈ Ico a b, w.label t = z) →
        (∑ t ∈ Ico a b, (w.coefficient h t : ℂ)) ≠ 0 := by
  have hg := hw.block_geometry hh (by simpa using hlen) heligible hq hsq hcard hchain hsupport hsurvive
  refine ⟨w.label_intervals_of_prime_intervals value hvalue hprime hother hg.1, ?_⟩
  intro a b z hab hb hconst
  exact w.constant_run_real_coefficient_ne_zero h value a b hab.le hb z hconst
    (hg.2 a b hab (by simpa using hb))

end ColumnWordPattern
end MWalksColumnBlockGeometry

section MWalksColumnWordSlices
namespace ColumnWordPattern

open Finset

variable {α : Type*}

def slice (w : ColumnWordPattern α) (start len : ℕ) : ColumnWordPattern α where
  length := len
  label := fun t => w.label (start + t)
  forward := fun t => w.forward (start + t)
  padding := fun t => w.padding (start + t)
  otherColumns := fun t => w.otherColumns (start + t)

theorem slice_word (w : ColumnWordPattern α) (value : α → G) (start len : ℕ)
    (h : start + len ≤ w.length) :
    (w.slice start len).word value = wordSlice (w.word value) start (start + len) := by
  apply List.ext_getElem
  · rw [word_length, wordSlice_length _ (by omega) (by simpa using h)]
    simp only [slice, Nat.add_sub_cancel_left]
  · intro i hi hj
    simp only [word, List.getElem_ofFn, wordSlice, List.getElem_take, List.getElem_drop,
      slice, step]

theorem slice_coefficient (w : ColumnWordPattern α) (h : G) (start len t : ℕ) :
    (w.slice start len).coefficient h t = w.coefficient h (start + t) := rfl

theorem block_geometry_of_slice (w : ColumnWordPattern α) (value : α → G)
    (hvalue : Function.Injective value) (hprime : ∀ z, IsPrimaryPrime (value z))
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h : G} {s J : ℕ} {supply : G → G → Prop} {x : G} (start len : ℕ)
    (hend : start + len ≤ w.length) (hshort : len ≤ s)
    (hw : PositiveWord h x (wordSlice (w.word value) start (start + len))) (hh : h ≠ 0)
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, a.padding ≠ 0)
    (hsq : ∀ a ∈ w.word value, Canonical a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : (wordSlice (w.word value) start (start + len)).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (wordSlice (w.word value) start (start + len)) y →
      ¬ProhibitedSite h s supply y) :
    (∀ i j k : Fin len, i ≤ j → j ≤ k →
      w.label (start + i) = w.label (start + k) → w.label (start + j) = w.label (start + i)) ∧
    (∀ a b z, start ≤ a → a < b → b ≤ start + len →
      (∀ t ∈ Ico a b, w.label t = z) → (∑ t ∈ Ico a b, (w.coefficient h t : ℂ)) ≠ 0) := by
  let u := w.slice start len
  have he : u.word value = wordSlice (w.word value) start (start + len) := w.slice_word value start len hend
  have hsub := (wordSlice_infix (w.word value) start (start + len)).subset
  have hg := u.positive_block_geometry value hvalue hprime
    (fun z t ht => hother z (start + t) (by change t < len at ht; omega))
    (by simpa only [he] using hw) hh hshort
    (fun a ha => heligible a (hsub (he ▸ ha)))
    (fun a ha => hq a (hsub (he ▸ ha)))
    (fun a ha => hsq a (hsub (he ▸ ha)))
    (fun a ha => hcard a (hsub (he ▸ ha)))
    (by rw [he]; exact hchain)
    (by
      intro p j hp
      have hj : j < len := by simpa only [word_length, u, slice] using hp.index_lt
      have hp' : TuplePrimeAt (w.word value) p (start + j) := by
        apply (tuplePrimeAt_slice _ start (start + len) p j (by omega)).mp
        rwa [he] at hp
      have hd := hsupport p (start + j) hp'
      exact ⟨hd.1, fun a ha => hd.2 a (hsub (he ▸ ha))⟩)
    (by simpa only [he] using hsurvive)
  refine ⟨hg.1, ?_⟩
  intro a b z ha hab hb hc
  have hn := hg.2 (a - start) (b - start) z (by omega) (by change b - start ≤ len; omega) (by
    intro t ht
    apply hc
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht
    exact mem_Ico.mpr ⟨by omega, by omega⟩)
  have heq := sum_Ico_add (fun t => (w.coefficient h t : ℂ)) (a - start) (b - start) start
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : start ≤ b)] at heq
  simpa only [u, slice_coefficient, heq] using hn

end ColumnWordPattern
end MWalksColumnWordSlices
