import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.TraceWord
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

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

section MWalksColumnPaddingBridge

open Finset
open scoped Classical

def columnTupleAtNat {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (i : ℕ) : G :=
  if hi : i < R then columnTuple w ⟨i, hi⟩ else 1

def columnForwardAtNat {R : ℕ} (forward : Fin R → Bool) (i : ℕ) : Bool :=
  if hi : i < R then forward ⟨i, hi⟩ else false

def actualColumnNext {J R : ℕ} {P : Fin J → Finset G}
    (h : G) (forward : Fin R → Bool) (w : ColumnPrimeAssignment J R P)
    (i : ℕ) (n : G) (q : G) : G :=
  n + (SignedStep.mk (columnForwardAtNat forward i) (columnTupleAtNat w i) q).displacement h

lemma columnTupleAtNat_val {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) :
    columnTupleAtNat w i.val = columnTuple w i := by
  simp only [columnTupleAtNat, i.isLt, dite_true, Fin.eta]

lemma columnForwardAtNat_val {R : ℕ} (forward : Fin R → Bool) (i : Fin R) :
    columnForwardAtNat forward i.val = forward i := by
  simp only [columnForwardAtNat, i.isLt, dite_true, Fin.eta]

theorem retained_word_le_column {J k : ℕ} {P : Fin J → Finset G}
    (Q : Finset G) (u : G → ℝ) (eligible : G → G → Prop) (g : G → ℝ)
    (L K : ℝ) (extra : G → G → Prop) (h : G)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (w : ColumnPrimeAssignment J (2 * k) P) (forward : Fin (2 * k) → Bool)
    (q : Fin (2 * k) → Q) (n : G) :
    scalarWalkProduct h
      (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
      n (columnTupleWord w forward (fun i => (q i).val)) ≤
      retainedColumnPaddingWeight Q u (fun w i => eligible (columnTupleAtNat w i)) g L K
        (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) n w q := by
  rw [retainedColumnPaddingWeight_eq_departure_product Q u _ g L K _ _ h n w forward q]
  · unfold columnTupleWord
    rw [scalarWalkProduct_ofFn]
    apply prod_le_prod₀
    · intro i _
      exact retainedEdgeDeparture_nonneg Q u _ g L K _ h hL hu _ _
    · intro i _
      simp only [columnTupleAtNat_val]
      exact retainedEdgeDeparture_le_atom Q u _ g L K _ h hL hu _ _
  · intro i z
    simp only [actualColumnNext, columnForwardAtNat_val, columnTupleAtNat_val]

noncomputable def columnCrudeCap {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (L : ℝ) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) : ℝ :=
  ∏ i, L * crudePaddingWeight (a.2 i).val

lemma columnCrudeCap_nonneg {J R : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (L : ℝ) (hL : 0 ≤ L) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    0 ≤ columnCrudeCap L a := by
  unfold columnCrudeCap crudePaddingWeight
  positivity

theorem columnCrudeCap_small {J R S T : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (L : ℝ) (hL : 0 ≤ L) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) (hST : S ≤ T) :
    columnCrudeCap L a * 2 ^ S ≤ crudeTraceWeight R T (fun i => (a.2 i).val) L 1 := by
  unfold crudeTraceWeight
  rw [one_mul, mul_comm (2 ^ T)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hST) (columnCrudeCap_nonneg L hL a)

theorem columnCrudeCap_exp {J R S : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (L Cs : ℝ) (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hR : (R : ℝ) ≤ 2 * L)
    (hS : (S : ℝ) ≤ Cs * L * Real.log L)
    (hq : ∀ i, (((a.2 i).val).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    columnCrudeCap L a * 2 ^ S ≤ Real.exp ((Cs + 402) * L * (Real.log L) ^ 2) := by
  have hb := crudeTraceWeight_exp_bound R S (fun i => (a.2 i).val) L 1 0 Cs
    hL hlog hR hS (by norm_num) (by simp) hq
  simpa only [crudeTraceWeight, columnCrudeCap, one_mul, zero_add, mul_comm] using hb

end MWalksColumnPaddingBridge

section MWalksProhibitedWeightIndependence

open Finset
open scoped Classical

lemma squarefree_divisor_congr (Qp : Finset G) (q : G) (hq : Canonical q)
    (hpool : q.primeFactors ⊆ Qp) (n m : G)
    (hnm : ∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) :
    (q : G) ∣ n ↔ (q : G) ∣ m := by
  rw [squarefree_divisor_iff q hq n, squarefree_divisor_iff q hq m]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← gModMk_eq_zero_iff, ← gModMk_eq_zero_iff,
    hnm p (hpool hp)]

lemma paddingDensity_eq_of_prime_residues (Qp Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g : G → ℝ)
    (hsq : ∀ q ∈ Q, Canonical q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (n m : G) (hnm : ∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) (hg : g n = g m) :
    paddingDensity Q u eligible g n = paddingDensity Q u eligible g m := by
  unfold paddingDensity
  rw [hg]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [squarefree_divisor_congr Qp q (hsq q hq) (hpool q hq) n m hnm]

lemma retainedEdgeDeparture_eq_of_prime_residues (Qp Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (h : G)
    (hsq : ∀ q ∈ Q, Canonical q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : G, (∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) →
      (extra t n ↔ extra t m))
    (t : SignedStep) (n m : G)
    (hnm : ∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) :
    retainedEdgeDeparture Q u eligible g L K extra h t n =
      retainedEdgeDeparture Q u eligible g L K extra h t m := by
  by_cases hq : t.padding ∈ Q
  · have hdiv := squarefree_divisor_congr Qp t.padding (hsq _ hq) (hpool _ hq) n m hnm
    have hshift : ∀ p ∈ Qp, (gModMk p ((n + t.displacement h : G))) =
        (gModMk p ((m + t.displacement h : G))) := by
      intro p hp
      simp only [map_add, hnm p hp]
    have hkeep (n m : G) (hnm : ∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) :
        integerEdgeKeep Q u (eligible t) g L K (extra t) n ↔
          integerEdgeKeep Q u (eligible t) g L K (extra t) m := by
      unfold integerEdgeKeep
      rw [paddingDensity_eq_of_prime_residues Qp Q u (eligible t) g hsq hpool n m hnm
        (hg n m hnm), hextra t n m hnm]
    unfold retainedEdgeDeparture
    simp only [hdiv, hkeep n m hnm, hkeep _ _ hshift, hg n m hnm]
  · simp only [retainedEdgeDeparture, hq, false_and, ite_false]

theorem retained_word_eq_of_prime_residues {R : ℕ}
    (Qp Q : Finset G) (u : G → ℝ) (eligible : SignedStep → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : SignedStep → G → Prop) (h : G)
    (hsq : ∀ q ∈ Q, Canonical q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : G, (∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) →
      (extra t n ↔ extra t m))
    (step : Fin R → SignedStep) (n m : G)
    (hnm : ∀ p ∈ Qp, (gModMk p (n)) = (gModMk p (m))) :
    scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step) =
      scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) m (List.ofFn step) := by
  rw [scalarWalkProduct_ofFn, scalarWalkProduct_ofFn]
  apply prod_congr rfl
  intro i _
  apply retainedEdgeDeparture_eq_of_prime_residues Qp Q u eligible g L K extra h hsq hpool hg hextra
  intro p hp
  simp only [map_add, hnm p hp]

theorem lifted_retained_word_independent_tuple {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (step : Fin R → SignedStep)
    (hsq : ∀ q ∈ Q, Canonical q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : G, (∀ p ∈ data.Q, (gModMk p (n)) = (gModMk p (m))) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ data.Q, (gModMk p (n)) = (gModMk p (m))) →
      (extra t n ↔ extra t m))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) x =
    data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) y := by
  apply data.residueValue_independent_tuple label hlabel _ _ x y hxy
  exact retained_word_eq_of_prime_residues data.Q Q u eligible g L K extra h hsq hpool hg hextra step

end MWalksProhibitedWeightIndependence

section MBoundsActualPaddingWeights

open Finset
open scoped Classical

noncomputable def actualPaddingDegree (Q : Finset G) (n : G) : ℕ :=
  (Q.filter (fun p : G => (p : G) ∣ n)).card

noncomputable def actualPaddingWeight (Q : Finset G) (n : G) : ℝ :=
  (5 : ℝ) ^ actualPaddingDegree Q n

noncomputable def actualPaddingVertex (Q : Finset G) (n : G) : ℝ :=
  Real.sqrt (actualPaddingWeight Q n)

noncomputable def actualPaddingCoefficient (q : G) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card

lemma actualPaddingCoefficient_nonneg (q : G) : 0 ≤ actualPaddingCoefficient q := by
  unfold actualPaddingCoefficient
  positivity

lemma actualPaddingWeight_one_le (Q : Finset G) (n : G) : 1 ≤ actualPaddingWeight Q n :=
  one_le_pow₀ (by norm_num)

lemma actualPaddingVertex_one_le (Q : Finset G) (n : G) : 1 ≤ actualPaddingVertex Q n := by
  simpa only [actualPaddingVertex, Real.sqrt_one] using
    Real.sqrt_le_sqrt (actualPaddingWeight_one_le Q n)

lemma actualPaddingVertex_pos (Q : Finset G) (n : G) : 0 < actualPaddingVertex Q n :=
  zero_lt_one.trans_le (actualPaddingVertex_one_le Q n)

lemma actualPaddingVertex_ne_zero (Q : Finset G) (n : G) : actualPaddingVertex Q n ≠ 0 :=
  (actualPaddingVertex_pos Q n).ne'

lemma actualPaddingVertex_sq (Q : Finset G) (n : G) :
    actualPaddingVertex Q n ^ 2 = actualPaddingWeight Q n :=
  Real.sq_sqrt (zero_le_one.trans (actualPaddingWeight_one_le Q n))

lemma actualPaddingDegree_residue_congr (Q : Finset G) (n m : G)
    (hnm : ∀ p ∈ Q, (gModMk p (n)) = (gModMk p (m))) :
    actualPaddingDegree Q n = actualPaddingDegree Q m := by
  unfold actualPaddingDegree
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  rw [← gModMk_eq_zero_iff, ← gModMk_eq_zero_iff, hnm p hp]

lemma actualPaddingWeight_residue_congr (Q : Finset G) (n m : G)
    (hnm : ∀ p ∈ Q, (gModMk p (n)) = (gModMk p (m))) :
    actualPaddingWeight Q n = actualPaddingWeight Q m := by
  unfold actualPaddingWeight
  rw [actualPaddingDegree_residue_congr Q n m hnm]

lemma actualPaddingVertex_residue_congr (Q : Finset G) (n m : G)
    (hnm : ∀ p ∈ Q, (gModMk p (n)) = (gModMk p (m))) :
    actualPaddingVertex Q n = actualPaddingVertex Q m := by
  unfold actualPaddingVertex
  rw [actualPaddingWeight_residue_congr Q n m hnm]

noncomputable def actualPaddingDegreeCut (Q : Finset G) (L : ℝ) (n : G) : Prop :=
  (actualPaddingDegree Q n : ℝ) ≤ 400 * Real.log L

lemma actualPaddingDegreeCut_residue_congr (Q : Finset G) (L : ℝ) (n m : G)
    (hnm : ∀ p ∈ Q, (gModMk p (n)) = (gModMk p (m))) :
    actualPaddingDegreeCut Q L n ↔ actualPaddingDegreeCut Q L m := by
  unfold actualPaddingDegreeCut
  rw [actualPaddingDegree_residue_congr Q n m hnm]

end MBoundsActualPaddingWeights

section MBoundsPaddingActiveState

open Finset
open scoped Classical

noncomputable def paddingActiveState {m : ℕ} (Q : Finset G) (e : Fin m ≃ Q)
    (n : G) : Finset (Fin m) :=
  activeState (fun i => decide (((e i).val : G) ∣ n))

lemma paddingActiveState_image {m : ℕ} (Q : Finset G) (e : Fin m ≃ Q) (n : G) :
    (paddingActiveState Q e n).image (fun i => (e i).val) =
      Q.filter (fun p : G => (p : G) ∣ n) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(e i).property, by simpa [paddingActiveState, activeState] using hi⟩
  · intro hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hpQ⟩
    apply mem_image.mpr
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [paddingActiveState, activeState, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    simpa only [hi] using hd

lemma paddingActiveState_card {m : ℕ} (Q : Finset G) (e : Fin m ≃ Q) (n : G) :
    (paddingActiveState Q e n).card = actualPaddingDegree Q n := by
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hh := congrArg Finset.card (paddingActiveState_image Q e n)
  rw [card_image_of_injective _ hi] at hh
  exact hh

lemma actualPaddingVertex_sq_activeState {m : ℕ} (Q : Finset G) (e : Fin m ≃ Q) (n : G) :
    (actualPaddingVertex Q n) ^ 2 = (5 : ℝ) ^ (paddingActiveState Q e n).card := by
  rw [actualPaddingVertex_sq, actualPaddingWeight, paddingActiveState_card]

def retainedPrimeDivisors (S : Finset G) : Finset G :=
  S.powerset.image (fun U => ∏ p ∈ U, p)

lemma retainedPrimeDivisor_factors (S : Finset G) (hS : ∀ p ∈ S, IsPrimaryPrime p)
    (q : G) (hq : q ∈ retainedPrimeDivisors S) :
    Canonical q ∧ q.primeFactors ⊆ S := by
  obtain ⟨U, hu, rfl⟩ := mem_image.mp hq
  have hsub := mem_powerset.mp hu
  have hp : ∀ p ∈ U, IsPrimaryPrime p := fun p h => hS p (hsub h)
  exact ⟨canonical_prod hp, by rw [Zsqrtd.primeFactors, gPrimeFactors_prod_of_primaryPrimes hp]; exact hsub⟩

lemma retainedPadding_dvd_iff_activeState {m : ℕ} (Q : Finset G)
    (hQ : ∀ p ∈ Q, IsPrimaryPrime p) (e : Fin m ≃ Q) (q : G)
    (hq : q ∈ retainedPrimeDivisors Q) (n : G) :
    (q : G) ∣ n ↔ q.primeFactors ⊆
      (paddingActiveState Q e n).image (fun i => (e i).val) := by
  have hh := retainedPrimeDivisor_factors Q hQ q hq
  rw [paddingActiveState_image, squarefree_divisor_iff q hh.1 n]
  exact ⟨fun h _ hp => mem_filter.mpr ⟨hh.2 hp, h _ hp⟩, fun h _ hp => (mem_filter.mp (h hp)).2⟩

end MBoundsPaddingActiveState

section MBoundsPaddingStateWeights

open Finset
open scoped Classical

noncomputable def paddingStateDensity {m : ℕ} (Qp Q : Finset G) (e : Fin m ≃ Qp)
    (eligible : G → Prop) (S : Finset (Fin m)) : ℝ :=
  (∑ q ∈ Q, if eligible q ∧ q.primeFactors ⊆ S.image (fun i => (e i).val)
    then actualPaddingCoefficient q else 0) / (5 : ℝ) ^ S.card

noncomputable def paddingStateKeep {m : ℕ} (Qp Q : Finset G) (e : Fin m ≃ Qp)
    (eligible : G → Prop) (L K : ℝ) (S : Finset (Fin m)) : Prop :=
  paddingStateDensity Qp Q e eligible S ≤ K / L ∧ (S.card : ℝ) ≤ 400 * Real.log L

noncomputable def paddingStateDeparture {m : ℕ} (Qp Q : Finset G) (e : Fin m ≃ Qp)
    (eligible : SignedStep → G → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧
      t.padding.primeFactors ⊆ S.image (fun i => (e i).val) ∧
      paddingStateKeep Qp Q e (eligible t) L K S ∧
      paddingStateKeep Qp Q e (eligible t) L K T
    then L * actualPaddingCoefficient t.padding / (5 : ℝ) ^ S.card else 0

lemma paddingDensity_eq_state {m : ℕ} (Qp Q : Finset G)
    (hQp : ∀ p ∈ Qp, IsPrimaryPrime p) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : G → Prop) (n : G) :
    paddingDensity Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) n =
      paddingStateDensity Qp Q e eligible (paddingActiveState Qp e n) := by
  unfold paddingDensity paddingStateDensity
  rw [actualPaddingVertex_sq_activeState Qp e n]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [retainedPadding_dvd_iff_activeState Qp hQp e q (hQ hq) n]

lemma integerEdgeKeep_eq_state {m : ℕ} (Qp Q : Finset G)
    (hQp : ∀ p ∈ Qp, IsPrimaryPrime p) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : G → Prop) (L K : ℝ) (n : G) :
    integerEdgeKeep Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (actualPaddingDegreeCut Qp L) n ↔
      paddingStateKeep Qp Q e eligible L K (paddingActiveState Qp e n) := by
  simp only [integerEdgeKeep, paddingStateKeep, paddingDensity_eq_state Qp Q hQp hQ e,
    actualPaddingDegreeCut, paddingActiveState_card]

lemma retainedEdgeDeparture_eq_state {m : ℕ} (Qp Q : Finset G)
    (hQp : ∀ p ∈ Qp, IsPrimaryPrime p) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop) (L K : ℝ)
    (h : G) (t : SignedStep) (n : G) :
    retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (fun _ => actualPaddingDegreeCut Qp L) h t n =
      paddingStateDeparture Qp Q e eligible L K t
        (paddingActiveState Qp e n) (paddingActiveState Qp e (n + t.displacement h)) := by
  unfold retainedEdgeDeparture paddingStateDeparture
  by_cases hq : t.padding ∈ Q
  · simp only [retainedPadding_dvd_iff_activeState Qp hQp e t.padding (hQ hq) n,
      integerEdgeKeep_eq_state Qp Q hQp hQ e,
      actualPaddingVertex_sq_activeState Qp e n]
  · simp only [hq, false_and, ite_false]

lemma paddingStateDeparture_nonneg {m : ℕ} (Qp Q : Finset G) (e : Fin m ≃ Qp)
    (eligible : SignedStep → G → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    0 ≤ paddingStateDeparture Qp Q e eligible L K t S T := by
  unfold paddingStateDeparture
  split_ifs
  · exact div_nonneg (mul_nonneg hL (actualPaddingCoefficient_nonneg _)) (by positivity)
  · exact le_rfl

lemma paddingStateDeparture_le {m : ℕ} (Qp Q : Finset G) (e : Fin m ≃ Qp)
    (eligible : SignedStep → G → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    paddingStateDeparture Qp Q e eligible L K t S T ≤ L * actualPaddingCoefficient t.padding := by
  unfold paddingStateDeparture
  split_ifs
  · exact div_le_self (mul_nonneg hL (actualPaddingCoefficient_nonneg _))
      (one_le_pow₀ (by norm_num))
  · exact mul_nonneg hL (actualPaddingCoefficient_nonneg _)

end MBoundsPaddingStateWeights
