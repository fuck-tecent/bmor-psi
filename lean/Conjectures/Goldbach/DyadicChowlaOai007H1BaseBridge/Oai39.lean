import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai16
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai37
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai38

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai39: 10 source units.
-/

namespace DyadicChowlaOai007

section MWalksPartialTupleProfiles
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def tuplePartialProfile {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      ((∏ i : I, (x i).val : ℕ) : ℂ)⁻¹ *
        (natDivisibilityIndicator (q * ∏ j : {j // j ∉ I}, (x j).val) n *
          (progressionSequence liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
            liouville (n + h * (q * ∏ j, (x j).val))))
    else 0

lemma tuplePartialProfile_reindex {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tuplePartialProfile P I q eligible l b h n =
      ∑ y : (j : {j // j ∉ I}) → P j,
        partialLiouvilleProfile l b (q * ∏ j, (y j).val)
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h n := by
  let F : ℕ → ℕ → ℂ := fun t z =>
    if eligible (t * z) q then (z : ℂ)⁻¹ *
      (natDivisibilityIndicator (q * t) n *
        (progressionSequence liouville l (b * ((q * t * z : ℕ) : ZMod l)) n *
          liouville (n + h * (q * t * z)))) else 0
  have hs := primeTupleSlice_split_sum P I hprime hdisjoint F
  have hleft : tuplePartialProfile P I q eligible l b h n =
      ∑ x : (j : Fin J) → P j,
        F (∏ j : {j // j ∉ I}, (x j).val) (∏ i : I, (x i).val) := by
    apply sum_congr rfl
    intro x _
    have he : (∏ j : {j // j ∉ I}, (x j).val) * (∏ i : I, (x i).val) =
        ∏ j, (x j).val := by
      have hI := prod_coe_sort I (fun j : Fin J => (x j).val)
      have hIc := (prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) (fun j : Fin J => (x j).val)).symm
      rw [hI, hIc, ← prod_union sdiff_disjoint, sdiff_union_of_subset (subset_univ I)]
    dsimp only [F]
    simp only [mul_assoc, he]
  rw [hleft, hs]
  apply sum_congr rfl
  intro y _
  rw [partialLiouvilleProfile, mul_sum, sum_filter]
  apply sum_congr rfl
  intro z _
  dsimp only [F]
  split_ifs
  · simp only [mul_assoc]
    ring
  · simp

lemma tuplePartialProfile_prefix {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (hq : 0 < q) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ)
    (hunit : ∀ y : (j : {j // j ∉ I}) → P j,
      IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l)) :
    positivePrefix (tuplePartialProfile P I q eligible l b h) X =
      ∑ y : (j : {j // j ∉ I}) → P j,
        positivePrefix (residueScaledRoughProfile l b
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
          (X / (q * ∏ j, (y j).val)) := by
  simp only [positivePrefix, tuplePartialProfile_reindex P hprime hdisjoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact partialLiouvilleProfile_prefix l b _ _ h X
    (Nat.mul_pos hq (prod_pos fun j _ => (hprime j _ (y j).property).pos)) (hunit y)

lemma tuplePartialProfile_empty {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l]
    (b : ZMod l) (h n : ℕ) :
    tuplePartialProfile P ∅ q eligible l b h n =
      ∑ x : (j : Fin J) → P j,
        if eligible (∏ j, (x j).val) q then
          natDivisibilityIndicator (q * ∏ j, (x j).val) n *
            (progressionSequence liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
              liouville (n + h * (q * ∏ j, (x j).val)))
        else 0 := by
  unfold tuplePartialProfile
  apply sum_congr rfl
  intro x _
  have he : (∏ j : {j // j ∉ (∅ : Finset (Fin J))}, (x j).val) =
      ∏ j, (x j).val := (prod_subtype univ (by simp) (fun j => (x j).val)).symm
  simp only [Fintype.prod_empty, Nat.cast_one, inv_one, one_mul, he]

end TwoPointCorrelations
end MWalksPartialTupleProfiles

section MBoundsCenteredTupleProfiles
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma tuple_center_padding_expansion {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (q n : ℕ) (hcop : ∀ j, q.Coprime (p j)) (F : ℂ) :
    natDivisibilityIndicator q n *
        (∏ j, (natDivisibilityIndicator (p j) n - 1 / (p j : ℂ))) * F =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        ((-1 : ℂ) ^ I.card / ((∏ i : I, p i : ℕ) : ℂ)) *
          natDivisibilityIndicator (q * ∏ j : {j // j ∉ I}, p j) n * F := by
  rw [tupleCenter_expansion p hprime hinj n, mul_sum, sum_mul]
  apply sum_congr rfl
  intro I _
  have hc : q.Coprime (∏ j : {j // j ∉ I}, p j) :=
    Nat.coprime_prod_right_iff.mpr (fun j _ => hcop j)
  rw [← natDivisibilityIndicator_mul q _ n hc]
  ring

noncomputable def tupleCenteredProfile {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l]
    (b : ZMod l) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      natDivisibilityIndicator q n *
        (centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) : ℂ) *
        (progressionSequence liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
          liouville (n + h * (q * ∏ j, (x j).val)))
    else 0

lemma tupleCenteredProfile_expansion {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tupleCenteredProfile P q eligible l b h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        (-1 : ℂ) ^ I.card * tuplePartialProfile P I q eligible l b h n := by
  simp only [tupleCenteredProfile, tuplePartialProfile, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : eligible (∏ j, (x j).val) q
  · simp only [he, ite_true]
    rw [centeredTuple_nat_eq P hprime hdisjoint]
    have hx := tuple_center_padding_expansion (fun j => (x j).val)
      (fun j => hprime j _ (x j).property) (selectedPrimeValues_injective x hdisjoint)
      q n (fun j => hcop j _ (x j).property)
      (progressionSequence liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
        liouville (n + h * (q * ∏ j, (x j).val)))
    apply hx.trans
    apply sum_congr rfl
    intro I _
    ring
  · simp only [he, ite_false, mul_zero, sum_const_zero]

lemma tupleCenteredProfile_nonraw {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    tupleCenteredProfile P q eligible l b h n - tuplePartialProfile P ∅ q eligible l b h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card * tuplePartialProfile P I q eligible l b h n := by
  rw [tupleCenteredProfile_expansion P hprime hdisjoint q hcop eligible l b h n]
  let F : Finset (Fin J) → ℂ := fun I =>
    (-1 : ℂ) ^ I.card * tuplePartialProfile P I q eligible l b h n
  have he : (univ : Finset (Fin J)).powerset.filter Finset.Nonempty =
      (univ : Finset (Fin J)).powerset.erase ∅ := by
    ext I
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [he]
  change (∑ I ∈ (univ : Finset (Fin J)).powerset, F I) - _ =
    ∑ I ∈ (univ : Finset (Fin J)).powerset.erase ∅, F I
  rw [← sum_erase_add _ F (empty_mem_powerset _)]
  simp only [F, card_empty, pow_zero, one_mul, add_sub_cancel_right]

end TwoPointCorrelations
end MBoundsCenteredTupleProfiles

section MBoundsPartialCenteringSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrefix_sum_finite {α : Type*} (S : Finset α) (F : α → ℕ → ℂ) (X : ℕ) :
    positivePrefix (fun n => ∑ a ∈ S, F a n) X =
      ∑ a ∈ S, positivePrefix (F a) X := by
  unfold positivePrefix
  exact sum_comm

lemma tupleCenteredProfile_nonraw_prefix {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ) :
    (positivePrefix (tupleCenteredProfile P q eligible l b h) X -
      positivePrefix (tuplePartialProfile P ∅ q eligible l b h) X) / (X : ℂ) =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card *
          (positivePrefix (tuplePartialProfile P I q eligible l b h) X / (X : ℂ)) := by
  have hp : positivePrefix (fun n => tupleCenteredProfile P q eligible l b h n -
      tuplePartialProfile P ∅ q eligible l b h n) X =
      positivePrefix (tupleCenteredProfile P q eligible l b h) X -
        positivePrefix (tuplePartialProfile P ∅ q eligible l b h) X := by
    simp only [positivePrefix, sum_sub_distrib]
  rw [← hp]
  simp_rw [tupleCenteredProfile_nonraw P hprime hdisjoint q hcop eligible l b h]
  rw [positivePrefix_sum_finite, sum_div]
  apply sum_congr rfl
  intro I _
  rw [positivePrefix_const_mul]
  ring

lemma complement_product_le {J : ℕ} (V : Fin J → ℝ) (hV : ∀ j, 1 ≤ V j)
    (I : Finset (Fin J)) : (∏ j : {j // j ∉ I}, V j) ≤ ∏ j, V j := by
  rw [← prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) V]
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
    (fun j _ => zero_le_one.trans (hV j)) (fun j _ _ => hV j)

lemma partial_centering_sum_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (hmass : ∀ j, 1 ≤ primeHarmonicMass (P j))
    (Q : Finset ℕ) (weight : ℕ → ℝ) (hweight : ∀ q ∈ Q, 0 ≤ weight q)
    (hcop : ∀ q ∈ Q, ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ)
    (E : ℝ) (hE : 0 ≤ E)
    (hbound : ∀ q ∈ Q, ∀ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
      ‖positivePrefix (tuplePartialProfile P I q eligible l b h) X / (X : ℂ)‖ ≤
        E * ((1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, primeHarmonicMass (P j))) :
    ‖∑ q ∈ Q, (weight q : ℂ) *
      ((positivePrefix (tupleCenteredProfile P q eligible l b h) X -
        positivePrefix (tuplePartialProfile P ∅ q eligible l b h) X) / (X : ℂ))‖ ≤
      E * (2 : ℝ) ^ J * (∑ q ∈ Q, weight q / (q : ℝ)) *
        ∏ j, primeHarmonicMass (P j) := by
  let V := ∏ j, primeHarmonicMass (P j)
  have hV : 0 ≤ V := prod_nonneg fun j _ => zero_le_one.trans (hmass j)
  have hc : (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
      (2 : ℝ) ^ J := by
    have hn := card_le_card (filter_subset (s := (univ : Finset (Fin J)).powerset)
      (p := Finset.Nonempty))
    simpa only [card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (show (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
        ((univ : Finset (Fin J)).powerset.card : ℝ) by exact_mod_cast hn)
  calc
    _ ≤ ∑ q ∈ Q, ‖(weight q : ℂ) *
        ((positivePrefix (tupleCenteredProfile P q eligible l b h) X -
          positivePrefix (tuplePartialProfile P ∅ q eligible l b h) X) / (X : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, weight q * ((2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V)) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight q hq),
        tupleCenteredProfile_nonraw_prefix P hprime hdisjoint q (hcop q hq)]
      apply mul_le_mul_of_nonneg_left _ (hweight q hq)
      calc
        _ ≤ ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            ‖(-1 : ℂ) ^ I.card *
              (positivePrefix (tuplePartialProfile P I q eligible l b h) X / (X : ℂ))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            E * (1 / (q : ℝ)) * V := by
          apply sum_le_sum
          intro I hI
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          apply (hbound q hq I hI).trans
          have hv := complement_product_le (fun j => primeHarmonicMass (P j)) hmass I
          dsimp only [V]
          calc
            _ = (E * (1 / (q : ℝ))) * ∏ j : {j // j ∉ I}, primeHarmonicMass (P j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
        _ ≤ (2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro q _
      dsimp only [V]
      ring

end TwoPointCorrelations
end MBoundsPartialCenteringSum

section MBoundsQuantitativeTupleBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma indexed_rescaled_prefix_bound {α : Type*} [Fintype α]
    (u : α → ℕ) (F : α → ℕ → ℂ) (X : ℕ) (E : ℝ)
    (hX : 0 < X) (hE : 0 ≤ E) (hu : ∀ a, 0 < u a)
    (hF : ∀ a, ‖positivePrefix (F a) (X / u a) / ((X / u a : ℕ) : ℂ)‖ ≤ E) :
    ‖(∑ a, positivePrefix (F a) (X / u a)) / (X : ℂ)‖ ≤
      E * ∑ a, 1 / (u a : ℝ) := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  rw [sum_div]
  calc
    _ ≤ ∑ a, ‖positivePrefix (F a) (X / u a) / (X : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a, E * (1 / (u a : ℝ)) := by
      apply sum_le_sum
      intro a _
      have hup : (0 : ℝ) < u a := by exact_mod_cast hu a
      have hb := prefix_norm_of_average_bound (F a) (X / u a) E (hF a)
      have hratio : ((X / u a : ℕ) : ℝ) ≤ (X : ℝ) / u a := Nat.cast_div_le
      have hp := hb.trans (mul_le_mul_of_nonneg_right hratio hE)
      rw [norm_div, Complex.norm_natCast]
      calc
        _ ≤ (((X : ℝ) / u a) * E) / X := div_le_div_of_nonneg_right hp hXp.le
        _ = _ := by field_simp
    _ = _ := by rw [mul_sum]

lemma retained_tuple_reciprocal_sum {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (q : ℕ) :
    (∑ y : (j : {j // j ∉ I}) → P j,
      1 / ((q : ℝ) * ∏ j, ((y j).val : ℝ))) =
      (1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, primeHarmonicMass (P j) := by
  calc
    _ = (1 / (q : ℝ)) *
        ∑ y : (j : {j // j ∉ I}) → P j, ∏ j, ((y j).val : ℝ)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [one_div, mul_inv_rev, prod_inv_distrib]
      ring
    _ = _ := by
      congr 1
      exact (Fintype.prod_sum (fun j : {j // j ∉ I} =>
        fun p : P j => (p.val : ℝ)⁻¹)).symm

theorem quantitative_partial_tuple_bin (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      ∀ (I : Finset (Fin J)) (q X l : ℕ) [NeZero l],
      0 < q → 0 < X →
      ∀ (eligible : ℕ → ℕ → Prop) (b : ZMod l) (M : ℝ) (τ : ℝ),
      0 < τ → τ < 2 →
      (∀ y : (j : {j // j ∉ I}) → P j,
        IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l)) →
      (∀ y : (j : {j // j ∉ I}) → P j,
        Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤
          ((X / (q * ∏ j, (y j).val) : ℕ) : ℝ)) →
      (∀ y : (j : {j // j ∉ I}) → P j, ∀ z ∈ primeTupleSlice P I,
        eligible ((∏ j, (y j).val) * z) q →
          M / (q * ∏ j, ((y j).val : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ τ * (M / (q * ∏ j, ((y j).val : ℝ))) ∧
          Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖positivePrefix (tuplePartialProfile P I q eligible l b h) X / (X : ℂ)‖ ≤
        ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, primeHarmonicMass (P j)) := by
  obtain ⟨C, hC, hb⟩ := quantitative_residue_bin hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro J P hp hd I q X l _ hq hX eligible b M τ hτ hτtwo hunit hY hZ
  rw [tuplePartialProfile_prefix P hp hd I q hq eligible l b h X hunit]
  have hu (y : (j : {j // j ∉ I}) → P j) : 0 < q * ∏ j, (y j).val :=
    Nat.mul_pos hq (prod_pos fun j _ => (hp j _ (y j).property).pos)
  have he := indexed_rescaled_prefix_bound
    (fun y : (j : {j // j ∉ I}) → P j => q * ∏ j, (y j).val)
    (fun y => residueScaledRoughProfile l b
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
    X ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) hX (by positivity) hu
    (fun y => hb _ l (hY y) b (M / (q * ∏ j, ((y j).val : ℝ))) τ hτ hτtwo _
      (fun z hz => hZ y z (mem_filter.mp hz).1 (mem_filter.mp hz).2))
  simpa only [Nat.cast_mul, Nat.cast_prod, retained_tuple_reciprocal_sum] using he

end TwoPointCorrelations
end MBoundsQuantitativeTupleBins

section MBoundsUncutCenteredProfile
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma uncutNumericalEdge_progression (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h l b d q n : ℕ) [NeZero l] (hh : 0 < h) (hd : 0 < d) (hq : 0 < q)
    (hqR : q ∈ R) :
    uncutNumericalEdge R eligible h (progressionEdgeGate h l b) d q n
      ((n : ℤ) + (h * q * d : ℕ)) =
      if eligible d q then
        (actualPaddingCoefficient q : ℂ) * natDivisibilityIndicator q n *
          (centeredTuple d.primeFactors (n : ℤ) : ℂ) *
          (progressionSequence liouville l ((b : ZMod l) * ((q * d : ℕ) : ZMod l)) n *
            liouville (n + h * (q * d)))
      else 0 := by
  have hg : progressionEdgeGate h l b d (n : ℤ) ((n : ℤ) + (h * q * d : ℕ)) ↔
      (n : ZMod l) = (b : ZMod l) * ((q * d : ℕ) : ZMod l) := by
    rw [progressionEdgeGate_on_edge h l b d q hh hd hq]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]
  have hm : (n : ℤ) + (h * q * d : ℕ) = ((n + h * (q * d) : ℕ) : ℤ) := by
    push_cast
    ring
  simp only [uncutNumericalEdge, hqR, and_true, hm, integerLiouville_natCast,
    Int.natCast_dvd_natCast, Complex.ofReal_mul]
  unfold natDivisibilityIndicator progressionSequence
  split_ifs <;> simp_all
  ring

lemma uncutPrimePrefix_centered {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (hR : ∀ q ∈ R, 0 < q) (eligible : ℕ → ℕ → Prop)
    (h l b N : ℕ) [NeZero l] (hh : 0 < h) :
    uncutPrimePrefix P R eligible h (progressionEdgeGate h l b) N =
      positivePrefix (fun n => ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        tupleCenteredProfile P q eligible l (b : ZMod l) h n) N / (N : ℂ) := by
  unfold uncutPrimePrefix
  congr 2
  funext n
  rw [primeTupleDivisors, sum_image]
  · rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    simp only [tupleCenteredProfile, mul_sum]
    apply sum_congr rfl
    intro x _
    have hd : 0 < ∏ j, (x j).val := prod_pos (fun j _ => (hprime j _ (x j).property).pos)
    rw [uncutNumericalEdge_progression R eligible h l b _ q n hh hd (hR q hq) hq]
    by_cases he : eligible (∏ j, (x j).val) q
    · simp only [he, ite_true]
      ring
    · simp only [he, ite_false, mul_zero]
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

end TwoPointCorrelations
end MBoundsUncutCenteredProfile

section MBoundsFullTupleBinIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrefix_ite_const (p : Prop) (f : ℕ → ℂ) (N : ℕ) :
    positivePrefix (fun n => if p then f n else 0) N =
      if p then positivePrefix f N else 0 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false, positivePrefix, sum_const_zero]

lemma fullNumericalBin_tuple {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) :
    fullNumericalBin (primeTupleDivisors P) R L η j l b h T =
      ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        (positivePrefix (tuplePartialProfile P ∅ q (numericalBinEligible L η j) l b h) ⌊T⌋₊ /
          (T : ℂ)) := by
  simp only [fullNumericalBin, numericalBinPairs, sum_filter, sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [primeTupleDivisors, sum_image]
  · have hf : tuplePartialProfile P ∅ q (numericalBinEligible L η j) l b h =
        fun n => ∑ x : (i : Fin J) → P i,
          if numericalBinEligible L η j (∏ i, (x i).val) q then
            fullLiouvilleProfile l b (q * ∏ i, (x i).val) h n else 0 := by
      funext n
      exact tuplePartialProfile_empty P q (numericalBinEligible L η j) l b h n
    rw [hf, positivePrefix_sum_finite, sum_div, mul_sum]
    simp_rw [positivePrefix_ite_const]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all only [zero_div, mul_zero]
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

end TwoPointCorrelations
end MBoundsFullTupleBinIdentity

section MWalksCanonicalPartialCentering
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def tupleNonrawBin {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ q ∈ R, (weight q : ℂ) *
    ((positivePrefix (tupleCenteredProfile P q eligible l b h) ⌊T⌋₊ -
      positivePrefix (tuplePartialProfile P ∅ q eligible l b h) ⌊T⌋₊) / (T : ℂ))

lemma tupleNonrawBin_real_denominator {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    ‖tupleNonrawBin P R weight eligible l b h T‖ ≤
      ‖∑ q ∈ R, (weight q : ℂ) *
        ((positivePrefix (tupleCenteredProfile P q eligible l b h) ⌊T⌋₊ -
          positivePrefix (tuplePartialProfile P ∅ q eligible l b h) ⌊T⌋₊) / (⌊T⌋₊ : ℂ))‖ := by
  let F : ℕ → ℂ := fun q => (weight q : ℂ) *
    (positivePrefix (tupleCenteredProfile P q eligible l b h) ⌊T⌋₊ -
      positivePrefix (tuplePartialProfile P ∅ q eligible l b h) ⌊T⌋₊)
  have hN : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hT
  have he (c : ℂ) : (∑ q ∈ R, (weight q : ℂ) *
      ((positivePrefix (tupleCenteredProfile P q eligible l b h) ⌊T⌋₊ -
        positivePrefix (tuplePartialProfile P ∅ q eligible l b h) ⌊T⌋₊) / c)) =
        (∑ q ∈ R, F q) / c := by simp only [F, mul_div_assoc, sum_div]
  rw [tupleNonrawBin, he, he, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T), Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hN (Nat.floor_le (by linarith))

theorem quantitative_canonical_nonraw_bin (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (hMRT : MRTLiouvilleShortInput)
    (h : ℕ) (hh : 0 < h) (l : ℕ) [NeZero l] (E : Finset ℕ)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (T : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ T →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (j : ℤ) (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → actualPaddingBin η (Real.log d) j q) →
      ∀ b : ZMod l,
      ‖tupleNonrawBin P R actualPaddingCoefficient eligible l b h T‖ ≤
        C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hquant⟩ := quantitative_partial_tuple_bin hM hMRT h hh
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  refine ⟨(l : ℝ) * C, mul_pos hl hC, ?_⟩
  filter_upwards [hquant, hP.eventually_canonical_tuple_slices E W hW,
    hP.eventually_partial_extracted_windows E W hW,
    hP.eventually_actual_pool_masses E W hW, eventually_ge_atTop (1000 : ℝ)]
      with L hquant hs hw hm hL
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  have hLp : 0 < L := by linarith
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg hLp.le _) (by linarith)
  have hmass : ∀ i, 1 ≤ primeHarmonicMass (P i) := fun i => (hm.2.1 i).1
  intro T hT η hη hηlog j eligible helig b
  have hTone : 1 ≤ T := (Real.one_le_exp (by positivity)).trans hT
  have hN : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr hTone
  have hqprime (q : ℕ) (hq : q ∈ R) : q ∈ retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqb (q : ℕ) (hq : q ∈ R) : 0 < q :=
    retainedPrimeDivisor_pos Q (fun _ hp => paddingPrimeSupply_prime hp) (hqprime q hq)
  have hbound (q : ℕ) (hq : q ∈ R)
      (I : Finset (Fin J)) (hI : I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty) :
      ‖positivePrefix (tuplePartialProfile P I q eligible l b h) ⌊T⌋₊ / (⌊T⌋₊ : ℂ)‖ ≤
        ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
    apply hquant J P hp hd I q ⌊T⌋₊ l (hqb q hq) hN eligible b
      (Real.exp ((j : ℝ) * η)) (Real.exp η) (Real.exp_pos _)
      (by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hηlog)
      (fun y => partial_tuple_unit E _ W L J l hEl I (hqprime q hq) y)
      (fun y => hw I q hq y T hT)
    intro y z hz he
    have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzp := primeTupleSlice_pos P I hp hz
    have hwin := partial_bin_window q _ z (hqb q hq) htp hzp η j (helig _ _ he)
    have hr := hs.2 I (mem_filter.mp hI).2 z hz
    exact ⟨by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.1,
      by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.2, hr.1, hr.2.1, hr.2.2⟩
  have hb := partial_centering_sum_bound P hp hd hmass R actualPaddingCoefficient
    (fun _ _ => by unfold actualPaddingCoefficient; positivity)
    (fun q hq i p hp => paddingPrimeDivisor_coprime_centered E _ W L J (hqprime q hq) i hp)
    eligible l b h ⌊T⌋₊ ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) (by positivity) hbound
  have hS : (∑ q ∈ R, actualPaddingCoefficient q / (q : ℝ)) ≤ paddingTiltNormalizer Q := by
    rw [paddingTiltNormalizer_eq_divisor_sum Q (fun _ hp => paddingPrimeSupply_prime hp)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
      unfold actualPaddingCoefficient; positivity)
  apply (tupleNonrawBin_real_denominator P R actualPaddingCoefficient eligible l b h T hTone).trans
  apply hb.trans
  gcongr
  exact prod_nonneg fun i _ => zero_le_one.trans (hmass i)

end TwoPointCorrelations
end MWalksCanonicalPartialCentering

section MBoundsCenteredBinIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma prefix_scalar_real_denominator (f : ℕ → ℂ) (N : ℕ) (T : ℝ) :
    ((N : ℂ) / (T : ℂ)) * (positivePrefix f N / (N : ℂ)) =
      positivePrefix f N / (T : ℂ) := by
  by_cases hN : N = 0
  · subst N
    simp only [positivePrefix, range_zero, sum_empty, Nat.cast_zero, zero_div, mul_zero]
  · have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    field_simp

lemma weighted_uncut_sub_full_bin {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (hR : ∀ q ∈ R, 0 < q) (L η : ℝ) (j : ℤ)
    (h l b : ℕ) [NeZero l] (hh : 0 < h) (T : ℝ) :
    ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
        uncutPrimePrefix P R (numericalBinEligible L η j) h (progressionEdgeGate h l b) ⌊T⌋₊ -
      fullNumericalBin (primeTupleDivisors P) R L η j l (b : ZMod l) h T =
        tupleNonrawBin P R actualPaddingCoefficient (numericalBinEligible L η j)
          l (b : ZMod l) h T := by
  rw [uncutPrimePrefix_centered P hprime hdisjoint R hR _ h l b _ hh,
    prefix_scalar_real_denominator, fullNumericalBin_tuple P hprime hdisjoint]
  rw [positivePrefix_sum_finite, sum_div]
  simp only [positivePrefix_const_mul, tupleNonrawBin, mul_div_assoc]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  ring

end TwoPointCorrelations
end MBoundsCenteredBinIdentity

section MWalksCanonicalCenteringBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma bin_cutoff_ge (L η X : ℝ) (hη : 0 < η) (hX : 0 ≤ X)
    (j : ℤ) (hj : j ∈ paddingBinIndices L η) :
    X ≤ X * Real.exp ((j : ℝ) * η) := by
  have hj0 : (0 : ℝ) ≤ j := by
    exact_mod_cast ((mem_paddingBinIndices_iff L η j hη).mp hj).1
  have he : 1 ≤ Real.exp ((j : ℝ) * η) := Real.one_le_exp (mul_nonneg hj0 hη.le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hX

lemma bin_partial_error_sum_bound (L η C S V : ℝ) (J : ℕ)
    (hL : 1 ≤ L) (hη : 0 < η) (hηone : η ≤ 1)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (F : ℤ → ℂ)
    (hF : ∀ j ∈ paddingBinIndices L η,
      ‖F j‖ ≤ C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V) :
    ∑ j ∈ paddingBinIndices L η, ‖F j‖ ≤
      (101 * C) * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * S * V := by
  have hLp : 0 < L := by linarith
  calc
    _ ≤ ∑ _j ∈ paddingBinIndices L η,
        C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V :=
      sum_le_sum hF
    _ = ((paddingBinIndices L η).card : ℝ) *
        (C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (101 * L / η) *
        (C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V) :=
      mul_le_mul_of_nonneg_right (paddingBinIndices_card_linear L η hL hη hηone)
        (by positivity)
    _ = _ := by
      have hp : L * L ^ (-21 / 20 : ℝ) = L ^ (-1 / 20 : ℝ) := by
        calc
          _ = L ^ (1 : ℝ) * L ^ (-21 / 20 : ℝ) := by rw [Real.rpow_one]
          _ = L ^ ((1 : ℝ) + (-21 / 20)) := (Real.rpow_add hLp _ _).symm
          _ = _ := by norm_num
      calc
        _ = (101 * C) * η⁻¹ * (2 : ℝ) ^ J *
            (L * L ^ (-21 / 20 : ℝ)) * S * V := by ring
        _ = _ := by rw [hp]

theorem quantitative_canonical_centering_bins (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (hMRT : MRTLiouvilleShortInput)
    (h : ℕ) (hh : 0 < h) (l : ℕ) [NeZero l] (E : Finset ℕ)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ b : ZMod l,
      ∑ j ∈ paddingBinIndices L η,
        ‖tupleNonrawBin P R actualPaddingCoefficient (eligible j) l b h
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hb⟩ := quantitative_canonical_nonraw_bin hP hM hMRT h hh l E hEl W hW
  refine ⟨101 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  dsimp only
  intro X hX η hη hηlog eligible helig b
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hηone : η ≤ 1 := hηlog.le.trans hlog.le
  apply bin_partial_error_sum_bound L η C _ _ _ hL hη hηone hC.le
    (paddingTiltNormalizer_pos _).le (prod_nonneg fun i _ => by unfold primeHarmonicMass; positivity)
  intro j hj
  exact hb (X * Real.exp ((j : ℝ) * η))
    (hX.trans (bin_cutoff_ge L η X hη hXp.le j hj)) η hη hηlog j
      (eligible j) (helig j) b

end TwoPointCorrelations
end MWalksCanonicalCenteringBins

section MBoundsQuantitativeFinalWindows
namespace TwoPointCorrelations

open Filter

lemma exp_neg_nat_lt_log_two (J : ℕ) (hJ : 1 ≤ J) :
    Real.exp (-(J : ℝ)) < Real.log 2 := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have he : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hi : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    linarith
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    linarith
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ < (1 / 2 : ℝ) := by simpa only [Real.exp_neg] using hi
    _ ≤ _ := hl

lemma floor_exp_half_bound (Y T : ℝ) (hY : 2 ≤ Y) (hT : Real.exp Y ≤ T) :
    Real.exp (Y / 2) ≤ (⌊T⌋₊ : ℝ) := by
  let E := Real.exp (Y / 2)
  have hE : 2 ≤ E := by
    have he := Real.add_one_le_exp (Y / 2)
    dsimp only [E]
    linarith
  have hsq : E * E ≤ T := by
    calc
      _ = Real.exp Y := by
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ T := hT
  have hf := Nat.lt_floor_add_one T
  change E ≤ _
  nlinarith

lemma final_bin_windows (L X η : ℝ) (A : ℕ) (hL : 2 ≤ L)
    (hA : 1000 ≤ A) (hX : Real.exp (L ^ A) ≤ X) (hη : 0 < η)
    (j : ℤ) (hj : j ∈ paddingBinIndices L η) :
    Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
      Real.exp (L ^ A / 2) ≤ (⌊X * Real.exp ((j : ℝ) * η)⌋₊ : ℝ) := by
  have hLone : 1 ≤ L := by linarith
  have hAp : A ≠ 0 := by omega
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  have hY : 2 ≤ L ^ A := hL.trans (le_self_pow₀ hLone hAp)
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  exact ⟨(Real.exp_le_exp.mpr hpow).trans hX,
    floor_exp_half_bound _ _ hY
      (hX.trans (bin_cutoff_ge L η X hη hXp.le j hj))⟩

theorem eventually_quantitative_final_windows (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ 1 ≤ primeSupplyCount W L ∧
      0 < Real.exp (-(primeSupplyCount W L : ℝ)) ∧
      Real.exp (-(primeSupplyCount W L : ℝ)) < Real.log 2 ∧
      ∀ (A : ℕ), 1000 ≤ A → ∀ (X : ℝ), Real.exp (L ^ A) ≤ X →
        Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
        ∀ j ∈ paddingBinIndices L (Real.exp (-(primeSupplyCount W L : ℝ))),
          Real.exp (L ^ A / 2) ≤
            (⌊X * Real.exp ((j : ℝ) * Real.exp (-(primeSupplyCount W L : ℝ)))⌋₊ : ℝ) := by
  filter_upwards [eventually_primeSupplyCount_pos W hW, eventually_ge_atTop (2 : ℝ)]
    with L hJ hL
  refine ⟨hL, hJ, Real.exp_pos _, exp_neg_nat_lt_log_two _ hJ, ?_⟩
  intro A hA X hX
  have hLone : 1 ≤ L := by linarith
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  refine ⟨(Real.exp_le_exp.mpr hpow).trans hX, ?_⟩
  intro j hj
  exact (final_bin_windows L X _ A hL hA hX (Real.exp_pos _) j hj).2

lemma final_log_scale_exact (X : ℝ) (A : ℕ) (hX : 1 ≤ X) (hA : A ≠ 0) :
    Real.exp (((Real.log X) ^ (1 / (A : ℝ))) ^ A) = X := by
  have hp : ((Real.log X) ^ (1 / (A : ℝ))) ^ A = Real.log X := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (Real.log_nonneg hX) hA
  rw [hp, Real.exp_log (zero_lt_one.trans_le hX)]

lemma final_log_scale_tendsto (A : ℕ) (hA : 0 < A) :
    Tendsto (fun X : ℝ => (Real.log X) ^ (1 / (A : ℝ))) atTop atTop := by
  have hAp : (0 : ℝ) < A := by exact_mod_cast hA
  exact (tendsto_rpow_atTop (one_div_pos.mpr hAp)).comp Real.tendsto_log_atTop

end TwoPointCorrelations
end MBoundsQuantitativeFinalWindows

end DyadicChowlaOai007
