import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Harmonic
import Conjectures.Goldbach.Ogp00ElliottAll.Trace11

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

section MBoundsPrimeRelations

open Finset

structure PrimeMonomial (ι : Type*) where
  coefficient : G
  labels : Finset ι

namespace PrimeMonomial

variable {ι : Type*} [DecidableEq ι]

def eval (m : PrimeMonomial ι) (x : ι → G) : G :=
  m.coefficient * ∏ j ∈ m.labels, x j

def coefficientAt (m : PrimeMonomial ι) (i : ι) (x : ι → G) : G :=
  if i ∈ m.labels then m.coefficient * ∏ j ∈ m.labels.erase i, x j else 0

def constantAt (m : PrimeMonomial ι) (i : ι) (x : ι → G) : G :=
  if i ∈ m.labels then 0 else m.eval x

lemma eval_affine (m : PrimeMonomial ι) (i : ι) (x : ι → G) :
    m.eval x = x i * m.coefficientAt i x + m.constantAt i x := by
  by_cases hi : i ∈ m.labels
  · simp only [eval, coefficientAt, constantAt, hi, ite_true, add_zero]
    rw [← Finset.mul_prod_erase m.labels x hi]
    ring
  · simp only [coefficientAt, constantAt, hi, ite_false, mul_zero, zero_add]

lemma eval_update_of_not_mem (m : PrimeMonomial ι) (i : ι) (x : ι → G) (a : G)
    (hi : i ∉ m.labels) : m.eval (Function.update x i a) = m.eval x := by
  unfold eval
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [hji]

lemma coefficientAt_update_self (m : PrimeMonomial ι) (i : ι) (x : ι → G) (a : G) :
    m.coefficientAt i (Function.update x i a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  · rfl

lemma constantAt_update_self (m : PrimeMonomial ι) (i : ι) (x : ι → G) (a : G) :
    m.constantAt i (Function.update x i a) = m.constantAt i x := by
  unfold constantAt
  split
  · rfl
  · exact m.eval_update_of_not_mem i x a ‹i ∉ m.labels›

lemma coefficientAt_update_of_not_mem (m : PrimeMonomial ι) (i j : ι)
    (x : ι → G) (a : G) (hj : j ∉ m.labels) :
    m.coefficientAt i (Function.update x j a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro k hk
    have hkj : k ≠ j := fun h => hj (h ▸ (mem_erase.mp hk).2)
    simp [hkj]
  · rfl

end PrimeMonomial

variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]

def primeRelationEval (m : τ → PrimeMonomial ι) (x : ι → G) : G := ∑ t, (m t).eval x

def primeRelationCoefficient (m : τ → PrimeMonomial ι) (i : ι) (x : ι → G) : G :=
  ∑ t, (m t).coefficientAt i x

def primeRelationConstant (m : τ → PrimeMonomial ι) (i : ι) (x : ι → G) : G :=
  ∑ t, (m t).constantAt i x

def primeRelationContribution (m : τ → PrimeMonomial ι) (i : ι) (x : ι → G) : G :=
  ∑ t, if i ∈ (m t).labels then (m t).eval x else 0

def primeRelationSupport (m : τ → PrimeMonomial ι) : Finset ι := univ.biUnion (fun t => (m t).labels)

lemma primeRelation_affine (m : τ → PrimeMonomial ι) (i : ι) (x : ι → G) :
    primeRelationEval m x = x i * primeRelationCoefficient m i x + primeRelationConstant m i x := by
  unfold primeRelationEval primeRelationCoefficient primeRelationConstant
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact (m t).eval_affine i x

lemma primeRelation_contribution_eq (m : τ → PrimeMonomial ι) (i : ι) (x : ι → G) :
    primeRelationContribution m i x = x i * primeRelationCoefficient m i x := by
  unfold primeRelationContribution primeRelationCoefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hi : i ∈ (m t).labels
  · rw [ite_eq_left hi, (m t).eval_affine i x]
    simp only [PrimeMonomial.constantAt, hi, ite_true, add_zero]
  · simp only [hi, ite_false, PrimeMonomial.coefficientAt, mul_zero]

lemma primeRelation_coefficient_update_self (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → G) (a : G) :
    primeRelationCoefficient m i (Function.update x i a) = primeRelationCoefficient m i x := by
  unfold primeRelationCoefficient
  exact sum_congr rfl (fun t _ => (m t).coefficientAt_update_self i x a)

lemma primeRelation_constant_update_self (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → G) (a : G) :
    primeRelationConstant m i (Function.update x i a) = primeRelationConstant m i x := by
  unfold primeRelationConstant
  exact sum_congr rfl (fun t _ => (m t).constantAt_update_self i x a)

lemma primeRelation_update_affine (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → G) (a : G) :
    primeRelationEval m (Function.update x i a) =
      a * primeRelationCoefficient m i x + primeRelationConstant m i x := by
  rw [primeRelation_affine m i, Function.update_self,
    primeRelation_coefficient_update_self, primeRelation_constant_update_self]

lemma primeRelation_update_of_not_mem (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → G) (a : G) (hi : i ∉ primeRelationSupport m) :
    primeRelationEval m (Function.update x i a) = primeRelationEval m x := by
  unfold primeRelationEval
  apply sum_congr rfl
  intro t _
  apply (m t).eval_update_of_not_mem
  exact fun hit => hi (mem_biUnion.mpr ⟨t, mem_univ _, hit⟩)

lemma primeRelation_coefficient_update_of_not_mem (m : τ → PrimeMonomial ι)
    (i j : ι) (x : ι → G) (a : G) (hj : j ∉ primeRelationSupport m) :
    primeRelationCoefficient m i (Function.update x j a) = primeRelationCoefficient m i x := by
  unfold primeRelationCoefficient
  apply sum_congr rfl
  intro t _
  apply (m t).coefficientAt_update_of_not_mem
  exact fun hjt => hj (mem_biUnion.mpr ⟨t, mem_univ _, hjt⟩)

lemma primeRelation_coefficient_nondegenerate (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → G) (p : G)
    (hnonzero : ¬p ∣ primeRelationContribution m i x) :
    ¬p ∣ primeRelationCoefficient m i x := by
  intro hd
  apply hnonzero
  rw [primeRelation_contribution_eq]
  exact hd.mul_left (x i)

def primeRelationEvent (m : τ → PrimeMonomial ι) (selected control : ι) (x : ι → G) : Prop :=
  x control ∣ primeRelationEval m x ∧ ¬x control ∣ primeRelationCoefficient m selected x

lemma primeRelationEvent_update (m : τ → PrimeMonomial ι) (selected control j : ι)
    (x : ι → G) (a : G) (hj : j ∉ primeRelationSupport m) (hjc : control ≠ j) :
    primeRelationEvent m selected control (Function.update x j a) ↔
      primeRelationEvent m selected control x := by
  unfold primeRelationEvent
  rw [Function.update_of_ne hjc, primeRelation_update_of_not_mem m j x a hj,
    primeRelation_coefficient_update_of_not_mem m selected j x a hj]

end MBoundsPrimeRelations

section MBoundsReciprocalSampling

open Finset

namespace FiniteLaw
open DyadicChowlaOai007.TwoPointCorrelations.FiniteLaw

variable {A : Type*} [Fintype A]

theorem reciprocal_probability_bound (μ : FiniteLaw A) (value : A → G)
    (hinj : Function.Injective value) (H N : ℕ) (p : G) (C D : G)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : IsPrimaryPrime p) (hpH : H ≤ gnorm p) (hC : ¬(p : G) ∣ C)
    (hlo : ∀ a, H ≤ gnorm (value a)) (hhi : ∀ a, gnorm (value a) ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (gnorm (value a) : ℝ)⁻¹)
    (E : A → Prop) (hE : ∀ a, E a → (p : G) ∣ C * value a + D) :
    μ.probability E ≤ 141 * (1 + Real.log N) / (H : ℝ) := by
  classical
  let S : Finset A := univ.filter E
  let T : Finset G := S.image value
  have hprob : μ.probability E = ∑ a ∈ S, μ.weight a := by
    simp only [probability, average, S, sum_filter, mul_ite, mul_one, mul_zero]
  have himage : (∑ a ∈ S, (gnorm (value a) : ℝ)⁻¹) = ∑ x ∈ T, (gnorm x : ℝ)⁻¹ := by
    dsimp [T]
    rw [sum_image (fun a _ b _ hab => hinj hab)]
  rw [hprob]
  apply (sum_le_sum (fun a _ => hweight a)).trans
  rw [himage]
  apply GaussDisk.reciprocal_linear_congruence_sum T H N p C D hH hN hp hC hpH
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hlo a
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hhi a
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hE a (mem_filter.mp ha).2

theorem nondegenerate_reciprocal_probability_bound (μ : FiniteLaw A) (value : A → G)
    (hinj : Function.Injective value) (H N : ℕ) (p : G) (C D : G)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : IsPrimaryPrime p) (hpH : H ≤ gnorm p)
    (hlo : ∀ a, H ≤ gnorm (value a)) (hhi : ∀ a, gnorm (value a) ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (gnorm (value a) : ℝ)⁻¹) :
    μ.probability (fun a => (p : G) ∣ C * value a + D ∧ ¬(p : G) ∣ C) ≤
      141 * (1 + Real.log N) / (H : ℝ) := by
  by_cases hC : (p : G) ∣ C
  · have hzero : μ.probability (fun a => (p : G) ∣ C * value a + D ∧ ¬(p : G) ∣ C) = 0 := by
      simp [probability, average, hC]
    rw [hzero]
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · exact reciprocal_probability_bound μ value hinj H N p C D hH hN hp hpH hC hlo hhi hweight
      _ (fun _ ha => ha.1)

end FiniteLaw

variable {ι A : Type*} [DecidableEq ι]

def integerPrimeAssignment (value : A → G) (x : ι → A) : ι → G := fun i => value (x i)

lemma integerPrimeAssignment_update (value : A → G) (x : ι → A) (i : ι) (a : A) :
    integerPrimeAssignment value (Function.update x i a) =
      Function.update (integerPrimeAssignment value x) i (value a) := by
  funext j
  by_cases hji : j = i <;> simp [integerPrimeAssignment, hji]

lemma primeRelationEvent_update_selected {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control : ι) (hne : control ≠ selected)
    (value : A → G) (x : ι → A) (a : A) :
    primeRelationEvent m selected control
        (integerPrimeAssignment value (Function.update x selected a)) ↔
      (value (x control) : G) ∣
          primeRelationCoefficient m selected (integerPrimeAssignment value x) * value a +
          primeRelationConstant m selected (integerPrimeAssignment value x) ∧
        ¬(value (x control) : G) ∣
          primeRelationCoefficient m selected (integerPrimeAssignment value x) := by
  rw [integerPrimeAssignment_update]
  unfold primeRelationEvent
  rw [Function.update_of_ne hne, primeRelation_update_affine,
    primeRelation_coefficient_update_self]
  simp only [integerPrimeAssignment]
  rw [mul_comm (value a : G)]

lemma primeRelationEvent_update_irrelevant {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control j : ι)
    (value : A → G) (x : ι → A) (a : A)
    (hj : j ∉ primeRelationSupport m) (hjc : control ≠ j) :
    primeRelationEvent m selected control (integerPrimeAssignment value (Function.update x j a)) ↔
      primeRelationEvent m selected control (integerPrimeAssignment value x) := by
  rw [integerPrimeAssignment_update]
  exact primeRelationEvent_update m selected control j _ _ hj hjc

namespace FiniteLaw
open DyadicChowlaOai007.TwoPointCorrelations.FiniteLaw

end FiniteLaw

end MBoundsReciprocalSampling

section MBoundsOrderedElimination

open Finset

namespace FiniteLaw
open DyadicChowlaOai007.TwoPointCorrelations.FiniteLaw

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem ordered_prime_relation_probability {κ : Type*} [LinearOrder κ]
    (τ : κ → Type*) [∀ i, Fintype (τ i)]
    [Nonempty A] (μ : ι → FiniteLaw A) (value : A → G)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, IsPrimaryPrime (value a)) (hlo : ∀ a, H ≤ gnorm (value a))
    (hhi : ∀ a, gnorm (value a) ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (gnorm (value a) : ℝ)⁻¹)
    (m : (i : κ) → τ i → PrimeMonomial ι) (selected control : κ → ι) (R : Finset κ)
    (hcontrol : ∀ i ∈ R, control i ≠ selected i)
    (htriangular : ∀ i ∈ R, ∀ j ∈ R, i < j →
      selected j ∉ primeRelationSupport (m i) ∧ control i ≠ selected j) :
    (independent μ).probability (fun x => ∀ i ∈ R,
      primeRelationEvent (m i) (selected i) (control i) (integerPrimeAssignment value x)) ≤
        (141 * (1 + Real.log N) / (H : ℝ)) ^ R.card := by
  classical
  let E : κ → (ι → A) → Prop := fun i x =>
    primeRelationEvent (m i) (selected i) (control i) (integerPrimeAssignment value x)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  apply ordered_coordinate_probability_bound selected μ E _ (by positivity) R ?_ ?_
  · intro i hi j hj hij x a
    exact primeRelationEvent_update_irrelevant (m i) (selected i) (control i) (selected j)
      value x a (htriangular i hi j hj hij).1 (htriangular i hi j hj hij).2
  · intro i hi x
    have hlinear := nondegenerate_reciprocal_probability_bound (μ (selected i)) value hinj
      H N (value (x (control i)))
      (primeRelationCoefficient (m i) (selected i) (integerPrimeAssignment value x))
      (primeRelationConstant (m i) (selected i) (integerPrimeAssignment value x))
      hH hN (hprime _) (hlo _) hlo hhi (hweight (selected i))
    have hevent : (fun a => E i (Function.update x (selected i) a)) =
        (fun a => (value (x (control i)) : G) ∣
          primeRelationCoefficient (m i) (selected i) (integerPrimeAssignment value x) * value a +
          primeRelationConstant (m i) (selected i) (integerPrimeAssignment value x) ∧
          ¬(value (x (control i)) : G) ∣
            primeRelationCoefficient (m i) (selected i) (integerPrimeAssignment value x)) := by
      funext a
      exact propext (primeRelationEvent_update_selected (m i) (selected i) (control i)
        (hcontrol i hi) value x a)
    rw [hevent]
    exact hlinear

end FiniteLaw

end MBoundsOrderedElimination

section MBoundsOrderedPrimeSystems

open Finset
open scoped Classical

structure OrderedPrimeSystem (ι : Type*) [DecidableEq ι] where
  Index : Type
  [indexFintype : Fintype Index]
  [indexOrder : LinearOrder Index]
  Term : Index → Type
  [termFintype : ∀ i, Fintype (Term i)]
  relation : (i : Index) → Term i → PrimeMonomial ι
  selected : Index → ι
  control : Index → ι
  control_ne : ∀ i, control i ≠ selected i
  triangular : ∀ i j, i < j →
    selected j ∉ primeRelationSupport (relation i) ∧ control i ≠ selected j

instance {ι : Type*} [DecidableEq ι] (S : OrderedPrimeSystem ι) : Fintype S.Index := S.indexFintype
instance {ι : Type*} [DecidableEq ι] (S : OrderedPrimeSystem ι) : LinearOrder S.Index := S.indexOrder
instance {ι : Type*} [DecidableEq ι] (S : OrderedPrimeSystem ι) (i : S.Index) : Fintype (S.Term i) := S.termFintype i

namespace OrderedPrimeSystem

variable {ι : Type*} [DecidableEq ι]

def size (S : OrderedPrimeSystem ι) : ℕ := Fintype.card S.Index

def Holds (S : OrderedPrimeSystem ι) (x : ι → G) : Prop :=
  ∀ i, primeRelationEvent (S.relation i) (S.selected i) (S.control i) x

theorem probability_bound [Fintype ι] {A : Type*} [Fintype A] [Nonempty A]
    (S : OrderedPrimeSystem ι) (μ : ι → FiniteLaw A) (value : A → G)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, IsPrimaryPrime (value a)) (hlo : ∀ a, H ≤ gnorm (value a))
    (hhi : ∀ a, gnorm (value a) ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (gnorm (value a) : ℝ)⁻¹) :
    (FiniteLaw.independent μ).probability (fun x => S.Holds (integerPrimeAssignment value x)) ≤
      (141 * (1 + Real.log N) / (H : ℝ)) ^ S.size := by
  simpa only [Holds, Finset.mem_univ, forall_true_left, card_univ, size] using
    FiniteLaw.ordered_prime_relation_probability S.Term μ value hinj H N hH hN hprime
      hlo hhi hweight S.relation S.selected S.control univ
      (fun i _ => S.control_ne i) (fun i _ j _ hij => S.triangular i j hij)

theorem reciprocal_sum_bound [Fintype ι] (S : OrderedPrimeSystem ι)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ N) :
    (∑ x : ι → P, if S.Holds (integerPrimeAssignment Subtype.val x)
      then ∏ z, (gnorm (x z).val : ℝ)⁻¹ else 0) ≤
      primeHarmonicMass P ^ Fintype.card ι *
        (141 * (1 + Real.log N) / (H : ℝ)) ^ S.size := by
  classical
  have hVp : 0 < primeHarmonicMass P := lt_of_lt_of_le zero_lt_one hV
  have hPnonempty : Nonempty P := by
    have hPn : P.Nonempty := by
      by_contra hn
      have hpempty : P = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hz : primeHarmonicMass P = 0 := by
        subst P
        simp [primeHarmonicMass]
      linarith
    obtain ⟨p, hp⟩ := hPn
    exact ⟨⟨p, hp⟩⟩
  have : Nonempty P := hPnonempty
  apply primeReciprocalLaw_restore_bound P hVp _ _
  apply S.probability_bound (fun _ => primeReciprocalLaw P hVp) Subtype.val
    Subtype.val_injective H N hH hN (fun p => hP p.val p.property)
    (fun p => hlo p.val p.property) (fun p => hhi p.val p.property)
  intro i p
  change (gnorm p.val : ℝ)⁻¹ / primeHarmonicMass P ≤ (gnorm p.val : ℝ)⁻¹
  exact div_le_self (by positivity) hV

end OrderedPrimeSystem

end MBoundsOrderedPrimeSystems
