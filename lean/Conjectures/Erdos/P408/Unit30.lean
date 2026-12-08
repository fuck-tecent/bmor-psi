import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit25
import Conjectures.Erdos.P408.Unit26
import Conjectures.Erdos.P408.Unit27
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Star
import Mathlib.Data.ZMod.QuotientRing

section
noncomputable section
open scoped BigOperators
open Filter
open Erdos821.Blueprint.Graph
open scoped Classical
namespace Erdos821.P3Core
lemma integerPrimePathFactor_active_as_allowed_sum {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (z : ℤ) :
    integerPrimePathFactor n q h active p.val z =
      ∑ r ∈ activeAllowedResidues n h active p,
        (if (p.val : ℤ) ∣ z - (r.val : ℤ) then
          residuePathDamping n q h active p r else 0) := by
  rw [integerPrimePathFactor_as_residue_sum]
  simp_rw [residuePrimePathFactor_as_allowed_sum]
  have hsplit (r : Fin p.val) :
      (if (p.val : ℤ) ∣ z - (r.val : ℤ) then
        ∑ r' ∈ activeAllowedResidues n h active p,
          if r = r' then residuePathDamping n q h active p r' else 0
       else 0) =
        ∑ r' ∈ activeAllowedResidues n h active p,
          if (p.val : ℤ) ∣ z - (r.val : ℤ) then
            (if r = r' then residuePathDamping n q h active p r' else 0)
          else 0 := by
    by_cases hc : (p.val : ℤ) ∣ z - (r.val : ℤ) <;> simp [hc]
  calc
    (∑ r : Fin p.val,
      (if (p.val : ℤ) ∣ z - (r.val : ℤ) then
        ∑ r' ∈ activeAllowedResidues n h active p,
          if r = r' then residuePathDamping n q h active p r' else 0
       else 0)) =
        ∑ r : Fin p.val, ∑ r' ∈ activeAllowedResidues n h active p,
          if (p.val : ℤ) ∣ z - (r.val : ℤ) then
            (if r = r' then residuePathDamping n q h active p r' else 0)
          else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hsplit r
    _ = ∑ r' ∈ activeAllowedResidues n h active p,
          ∑ r : Fin p.val,
            if (p.val : ℤ) ∣ z - (r.val : ℤ) then
              (if r = r' then residuePathDamping n q h active p r' else 0)
            else 0 := by
              rw [Finset.sum_comm]
    _ = ∑ r' ∈ activeAllowedResidues n h active p,
          (if (p.val : ℤ) ∣ z - (r'.val : ℤ) then
            residuePathDamping n q h active p r' else 0) := by
              apply Finset.sum_congr rfl
              intro r' hr'
              rw [Finset.sum_eq_single r']
              · simp
              · intro r hr hne
                simp [hne]
              · simp
def activeAssignmentHits {P: PrimeGroups} (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ)
    (a : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val) : Prop :=
  ∀ p : {p // p ∈ activeGroupPrimes (P := P) n active},
    (p.val.val : ℤ) ∣ z - (a p.val p.property).val
def activeAssignmentWeight {P: PrimeGroups} (n: ℕ) (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (a : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val) : ℝ :=
  ∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
    residuePathDamping n q h active p.val (a p.val p.property)
lemma activeAssignment_indicator_product {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ)
    (a : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val) :
    (∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
      (if (p.val.val : ℤ) ∣ z - (a p.val p.property).val then
        residuePathDamping n q h active p.val (a p.val p.property) else 0)) =
      (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
        activeAssignmentWeight n q h active a := by
  classical
  by_cases hh : activeAssignmentHits n active z a
  · have hprod :
        (∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
          (if (p.val.val : ℤ) ∣ z - (a p.val p.property).val then
            residuePathDamping n q h active p.val (a p.val p.property) else 0)) =
          ∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
            residuePathDamping n q h active p.val (a p.val p.property) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [hh p]
    rw [ite_eq_left hh, hprod, activeAssignmentWeight]
    simp
  · have hbad : ∃ p : {p // p ∈ activeGroupPrimes (P := P) n active},
        ¬ ((p.val.val : ℤ) ∣ z - (a p.val p.property).val) := by
      simpa [activeAssignmentHits] using hh
    obtain ⟨p, hdiv⟩ := hbad
    rw [ite_eq_right hh]
    simp only [zero_mul]
    have hpAttach : p ∈ (activeGroupPrimes (P := P) n active).attach := by simp
    apply Finset.prod_eq_zero hpAttach
    simp [hdiv]
lemma prod_ite_zero_eq_indicator_mul_prod {ι: Type*} [DecidableEq ι]
    (s : Finset ι) (cond : ι → Prop) [DecidablePred cond] (w : ι → ℝ) :
    (∏ i ∈ s, if cond i then w i else 0) =
      (if ∀ i ∈ s, cond i then (1 : ℝ) else 0) * ∏ i ∈ s, w i := by
  classical
  by_cases hall : ∀ i ∈ s, cond i
  · have hprod : (∏ i ∈ s, if cond i then w i else 0) = ∏ i ∈ s, w i := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [hall i hi]
    rw [hprod, ite_eq_left hall]
    simp
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i, hi, hcond⟩ := hall
    rw [Finset.prod_eq_zero hi]
    · simp
    · simp [hcond]
def integerMissValue {P: PrimeGroups} (n: ℕ) (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (p : P.GroupPrime) (z : ℤ) : ℝ :=
  ∑ r ∈ (Finset.univ : Finset (Fin p.val)),
    if (p.val : ℤ) ∣ z - (r.val : ℤ) then residueMissCoefficient n q h p r else 0
lemma integerMissValue_bounds {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (p : P.GroupPrime) (z : ℤ) :
    0 ≤ integerMissValue n q h p z ∧ integerMissValue n q h p z ≤ 1 := by
  classical
  let S := Finset.univ.filter fun r : Fin p.val =>
    (p.val : ℤ) ∣ z - (r.val : ℤ)
  have hp : 0 < p.val := (groupPrime_prime p).pos
  have hS_eq : S = Finset.univ.filter fun r : Fin p.val =>
      (p.val : ℤ) ∣ (r.val : ℤ) + (-z) := by
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hd
      have hneg : (p.val : ℤ) ∣ -(z - (r.val : ℤ)) := dvd_neg.mpr hd
      convert hneg using 1; ring
    · intro hd
      have hneg : (p.val : ℤ) ∣ -((r.val : ℤ) - z) := dvd_neg.mpr hd
      convert hneg using 1; ring
  have hS_card : S.card ≤ 1 := by
    rw [hS_eq]
    exact card_fin_residue_divisibility_le_one p.val hp (-z)
  have hsum : integerMissValue n q h p z =
      ∑ r ∈ S, residueMissCoefficient n q h p r := by
    simp [integerMissValue, S, Finset.sum_filter]
  constructor
  · unfold integerMissValue
    apply Finset.sum_nonneg
    intro r hr
    split_ifs with hdiv
    · exact residueMissCoefficient_nonneg n q h hq p r
    · norm_num
  · rw [hsum]
    calc
      (∑ r ∈ S, residueMissCoefficient n q h p r) ≤ ∑ _r ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact residueMissCoefficient_le_one n q h hq p r
      _ = (S.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hS_card
def inactiveResidueAssignmentHits {P: PrimeGroups} (U: Finset P.GroupPrime)
    (z : ℤ) (a : ∀ p : P.GroupPrime, p ∈ U → Fin p.val) : Prop :=
  ∀ p : {p // p ∈ U}, (p.val.val : ℤ) ∣ z - (a p.val p.property).val
def inactiveResidueAssignmentWeight {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (U : Finset P.GroupPrime) (a : ∀ p : P.GroupPrime, p ∈ U → Fin p.val) : ℝ :=
  ∏ p ∈ U.attach, residueMissCoefficient n q h p.val (a p.val p.property)
lemma integerMissProduct_expansion {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (U : Finset P.GroupPrime) (z : ℤ) :
    (∏ p ∈ U, integerMissValue n q h p z) =
      ∑ a ∈ U.pi (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val))),
        (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0) *
          inactiveResidueAssignmentWeight n q h U a := by
  classical
  simp_rw [integerMissValue]
  rw [Finset.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simpa [inactiveResidueAssignmentHits, inactiveResidueAssignmentWeight] using
    (prod_ite_zero_eq_indicator_mul_prod
      (s := U.attach)
      (cond := fun p : {p // p ∈ U} =>
        (p.val.val : ℤ) ∣ z - (a p.val p.property).val)
      (w := fun p : {p // p ∈ U} =>
        residueMissCoefficient n q h p.val (a p.val p.property)))
lemma inactiveResidueAssignmentWeight_sum {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ) (U : Finset P.GroupPrime) :
    (∑ a ∈ U.pi (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val))),
      inactiveResidueAssignmentWeight n q h U a) =
      ∏ p ∈ U, ∑ r : Fin p.val, residueMissCoefficient n q h p r := by
  classical
  simpa [inactiveResidueAssignmentWeight] using
    (Finset.prod_sum U
      (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))
      (fun p r => residueMissCoefficient n q h p r)).symm
lemma active_inactive_assignment_class_average_error {P: PrimeGroups}
    (n : ℕ) (active : Fin (n + 1) → Finset ℕ) (U : Finset P.GroupPrime)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (rU : ∀ p : P.GroupPrime, p ∈ U → Fin p.val)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            (if inactiveResidueAssignmentHits U z rU then 1 else 0) -
      (∏ i : {p // p ∈ activeGroupPrimes (P := P) n active ∪ U},
          (i.val.val : ℝ))⁻¹) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ := by
  classical
  let A := activeGroupPrimes (P := P) n active
  let S := A ∪ U
  let rA' : (p : {p // p ∈ A}) → Fin p.val.val := fun p => rA p.val p.property
  let rU' : (p : {p // p ∈ U}) → Fin p.val.val := fun p => rU p.val p.property
  let rS : (p : {p // p ∈ S}) → Fin p.val.val :=
    fun p => combineGroupPrimeResidues A U rA' rU' p
  have hcombine := combineGroupPrimeResidues_hits_iff A U hdisj rA' rU'
  have hfilter :
      {z ∈ Finset.Ico lo hi |
        activeAssignmentHits n active z rA ∧ inactiveResidueAssignmentHits U z rU} =
      {z ∈ Finset.Ico lo hi | ∀ p : {p // p ∈ S},
        (p.val.val : ℤ) ∣ z - (rS p).val} := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hA, hU⟩
      refine ⟨hz, ?_⟩
      apply (hcombine z).mpr
      exact ⟨by simpa [activeAssignmentHits, rA'] using hA,
        by simpa [inactiveResidueAssignmentHits, rU'] using hU⟩
    · rintro ⟨hz, hS⟩
      rcases (hcombine z).mp hS with ⟨hA, hU⟩
      exact ⟨hz, by simpa [activeAssignmentHits, rA'] using hA,
        by simpa [inactiveResidueAssignmentHits, rU'] using hU⟩
  have hsum :
      (∑ z ∈ Finset.Ico lo hi,
        (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
          (if inactiveResidueAssignmentHits U z rU then 1 else 0)) =
        ({z ∈ Finset.Ico lo hi |
          activeAssignmentHits n active z rA ∧ inactiveResidueAssignmentHits U z rU}.card : ℝ) := by
    calc
      _ = ∑ z ∈ Finset.Ico lo hi,
            (if activeAssignmentHits n active z rA ∧
                inactiveResidueAssignmentHits U z rU then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro z hz
              by_cases hA : activeAssignmentHits n active z rA <;>
                by_cases hU : inactiveResidueAssignmentHits U z rU <;> simp [hA, hU]
      _ = _ := by simp
  rw [hsum, hfilter]
  exact interval_crt_groupPrime_average_error S rS lo hi hlohi hcard
lemma activeIntegerProduct_expansion {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) :
    (∏ p ∈ activeGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z) =
      ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
          (fun p : P.GroupPrime => activeAllowedResidues n h active p),
        ∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
          (if (p.val.val : ℤ) ∣ z - (a p.val p.property).val then
            residuePathDamping n q h active p.val (a p.val p.property) else 0) := by
  classical
  have hlocal : ∀ p ∈ activeGroupPrimes (P := P) n active,
      integerPrimePathFactor n q h active p.val z =
        ∑ r ∈ activeAllowedResidues n h active p,
          (if (p.val : ℤ) ∣ z - (r.val : ℤ) then
            residuePathDamping n q h active p r else 0) := by
    intro p hp
    exact integerPrimePathFactor_active_as_allowed_sum n q h active p z
  rw [Finset.prod_congr rfl hlocal]
  rw [Finset.prod_sum]
lemma activeIntegerProduct_as_hit_sum {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) :
    (∏ p ∈ activeGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z) =
      ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
          (fun p : P.GroupPrime => activeAllowedResidues n h active p),
        (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
          activeAssignmentWeight n q h active a := by
  rw [activeIntegerProduct_expansion]
  apply Finset.sum_congr rfl
  intro a ha
  exact activeAssignment_indicator_product n q h active z a
lemma inactiveIntegerProduct_eq_miss_product {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) :
    (∏ p ∈ inactiveGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z) =
      ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        (1 - ∑ r : Fin p.val,
          (if (p.val : ℤ) ∣ z - (r.val : ℤ) then
            residueMissCoefficient n q h p r else 0)) := by
  apply Finset.prod_congr rfl
  intro p hp
  have hnot : p.val ∉ activePrimeSet n active := (Finset.mem_filter.mp hp).2
  have hactive : ∀ i, p.val ∉ active i := by
    intro i hi
    exact hnot ((mem_activePrimeSet_iff n active p.val).2 ⟨i, hi⟩)
  linarith [integerPrimePathFactor_one_sub_eq_miss_sum n q h active p z hactive]
lemma pathFactor_as_active_assignment_sum {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) :
    P.pathFactor n q h active z =
      ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
          (fun p : P.GroupPrime => activeAllowedResidues n h active p),
        ((if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
          activeAssignmentWeight n q h active a) *
          ∏ p ∈ inactiveGroupPrimes (P := P) n active,
            (1 - ∑ r : Fin p.val,
              (if (p.val : ℤ) ∣ z - (r.val : ℤ) then
                residueMissCoefficient n q h p r else 0)) := by
  rw [pathFactor_active_inactive_product, activeIntegerProduct_as_hit_sum,
    inactiveIntegerProduct_eq_miss_product, Finset.sum_mul]
def activeModulusReal {P: PrimeGroups} (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) : ℝ :=
  ∏ p ∈ activeGroupPrimes (P := P) n active, (p.val : ℝ)
lemma activeModulusReal_le_exp_of_card {P: PrimeGroups} (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) (K : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (hcard : (activeGroupPrimes (P := P) n active).card ≤ K)
    (hprime : ∀ p ∈ activeGroupPrimes (P := P) n active, (p.val : ℝ) ≤ Real.exp y) :
    activeModulusReal (P := P) n active ≤ Real.exp ((K : ℝ) * y) := by
  classical
  let Aset := activeGroupPrimes (P := P) n active
  have hM1 : 1 ≤ Real.exp y := by
    calc
      1 ≤ 1 + y := by linarith
      _ ≤ Real.exp y := by simpa [add_comm] using Real.add_one_le_exp y
  have hprod :
      (∏ p ∈ Aset, (p.val : ℝ)) ≤ (Real.exp y) ^ Aset.card := by
    calc
      (∏ p ∈ Aset, (p.val : ℝ)) ≤ ∏ p ∈ Aset, Real.exp y := by
        apply Finset.prod_le_prod₀
        · intro p hp
          positivity
        · intro p hp
          exact hprime p hp
      _ = (Real.exp y) ^ Aset.card := by simp
  have hpow : (Real.exp y) ^ Aset.card ≤ (Real.exp y) ^ K := by
    gcongr
  have hexp := exp_nat_pow_eq y K
  calc
    activeModulusReal (P := P) n active = ∏ p ∈ Aset, (p.val : ℝ) := rfl
    _ ≤ (Real.exp y) ^ Aset.card := hprod
    _ ≤ (Real.exp y) ^ K := hpow
    _ = Real.exp ((K : ℝ) * y) := hexp
lemma activeIndependentMass_eq_modulus_inv_weight_sum {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) :
    (∏ p ∈ activeGroupPrimes (P := P) n active,
      (p.val : ℝ)⁻¹ *
        ∑ r ∈ activeAllowedResidues n h active p,
          residuePathDamping n q h active p r) =
      (activeModulusReal (P := P) n active)⁻¹ *
        ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
            (fun p : P.GroupPrime => activeAllowedResidues n h active p),
          activeAssignmentWeight n q h active a := by
  classical
  calc
    (∏ p ∈ activeGroupPrimes (P := P) n active,
        (p.val : ℝ)⁻¹ *
          ∑ r ∈ activeAllowedResidues n h active p,
            residuePathDamping n q h active p r) =
        (∏ p ∈ activeGroupPrimes (P := P) n active, (p.val : ℝ)⁻¹) *
          ∏ p ∈ activeGroupPrimes (P := P) n active,
            ∑ r ∈ activeAllowedResidues n h active p,
              residuePathDamping n q h active p r := by
          rw [Finset.prod_mul_distrib]
    _ = (activeModulusReal (P := P) n active)⁻¹ *
          ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
            (fun p : P.GroupPrime => activeAllowedResidues n h active p),
            activeAssignmentWeight n q h active a := by
          rw [Finset.prod_inv_distrib, Finset.prod_sum]
          rfl
lemma reciprocal_allPrimes_sum_le {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) :
    (∑ p ∈ P.allPrimes, (p : ℝ)⁻¹) ≤ (P.count : ℝ) * F.vMax := by
  classical
  rcases hP with ⟨_, _, _, _, hV, _⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P.Group)) P.primes := by
    intro g hg k hk hne
    exact P.disjoint g k hne
  calc
    (∑ p ∈ P.allPrimes, (p : ℝ)⁻¹) =
        ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ)⁻¹ := by
      simpa [PrimeGroups.allPrimes] using
        (Finset.sum_biUnion hdisj (f := fun p : ℕ => (p : ℝ)⁻¹))
    _ ≤ ∑ _g : P.Group, F.vMax :=
      Finset.sum_le_sum fun g hg => (hV g).2
    _ = (P.count : ℝ) * F.vMax := by simp [mul_comm]
lemma residueMissMean_sum_le {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ p : P.GroupPrime, residueMissMean n q h p) ≤
      ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) * F.vMax := by
  calc
    (∑ p : P.GroupPrime, residueMissMean n q h p) ≤
        ∑ p : P.GroupPrime, ((n + 1 : ℝ) / (p.val : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact (residueMissMean_bounds n q h hq p).2
    _ = ((n + 1 : ℝ) * ∑ p : P.GroupPrime, (p.val : ℝ)⁻¹) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.mul_sum]
    _ = ((n + 1 : ℝ) * ∑ p ∈ P.allPrimes, (p : ℝ)⁻¹) := by
      congr 1
      exact groupPrime_sum_eq_allPrimes (fun p => (p : ℝ)⁻¹)
    _ ≤ ((n + 1 : ℝ) * ((P.count : ℝ) * F.vMax)) :=
      mul_le_mul_of_nonneg_left (reciprocal_allPrimes_sum_le hP) (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) * F.vMax := by
      push_cast
      ring
lemma groupPrime_lower_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (hL : 1 ≤ L x) (p : P.GroupPrime) :
    Real.exp ((L x) ^ F.a) ≤ (p.val : ℝ) := by
  have hmem : p.val ∈ Finset.univ.biUnion P.primes := by
    simpa [PrimeGroups.allPrimes] using p.property
  rcases Finset.mem_biUnion.mp hmem with ⟨g, hg, hpg⟩
  rcases hP with ⟨_, _, _, _, _, hprime⟩
  have hp := hprime g p.val hpg
  cases hb : P.big g with
  | false =>
      simp [hb] at hp
      exact hp.1
  | true =>
      have hac : F.a ≤ F.c := le_of_lt (lt_trans F.ab F.bc)
      have hpow : (L x) ^ F.a ≤ (L x) ^ F.c :=
        Real.rpow_le_rpow_of_exponent_le hL hac
      simp [hb] at hp
      exact (Real.exp_le_exp.mpr hpow).trans hp.1
lemma N_add_one_le_five_L {x: ℝ} (hL: 1 ≤ L x) :
    ((N x + 1 : ℕ) : ℝ) ≤ 5 * L x := by
  have hpow : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL
      (show (52 : ℝ) / 100 ≤ (1 : ℝ) by norm_num)
  have hceil : (R x : ℝ) < (L x) ^ ((52 : ℝ) / 100) + 1 := by
    dsimp [R]
    exact Nat.ceil_lt_add_one (by positivity)
  have hN : ((N x + 1 : ℕ) : ℝ) = 2 * (R x : ℝ) + 1 := by
    simp [N]
  rw [hN]
  nlinarith [hpow, hceil]
lemma N_add_one_le_five_Lpow52 {x: ℝ} (hL: 1 ≤ L x) :
    ((N x + 1 : ℕ) : ℝ) ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by
  have hy : (1 : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL
      (show (0 : ℝ) ≤ (52 : ℝ) / 100 by norm_num)
    simpa using h
  have hceil : (R x : ℝ) < (L x) ^ ((52 : ℝ) / 100) + 1 := by
    dsimp [R]
    exact Nat.ceil_lt_add_one (by positivity)
  have hN : ((N x + 1 : ℕ) : ℝ) = 2 * (R x : ℝ) + 1 := by simp [N]
  rw [hN]
  nlinarith [hceil, hy]
lemma eventually_N_add_one_div_exp_a_lt_half (F: FixedData) :
    ∀ᶠ x : ℝ in atTop,
      ((N x + 1 : ℕ) : ℝ) / Real.exp ((L x) ^ F.a) < 1 / 2 := by
  have hlog : Tendsto L atTop atTop := by
    change Tendsto Real.log atTop atTop
    exact Real.tendsto_log_atTop
  have hpow : Tendsto (fun x : ℝ => (L x) ^ F.a) atTop atTop :=
    (tendsto_rpow_atTop F.a_pos).comp hlog
  have hdecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero F.a⁻¹ (1 : ℝ) (by norm_num)).comp hpow
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ((L x) ^ F.a) ^ F.a⁻¹ * Real.exp (-((L x) ^ F.a)) < 1 / 10 :=
    by
      simpa [one_mul] using
        hdecay.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := hlog.eventually_ge_atTop 1
  filter_upwards [hsmall, hLlarge] with x hsmallx hLx
  have hpowEq : ((L x) ^ F.a) ^ F.a⁻¹ = L x :=
    Real.rpow_rpow_inv (le_trans (by norm_num) hLx) F.a_pos.ne'
  have hN := N_add_one_le_five_L hLx
  have hratio : ((N x + 1 : ℕ) : ℝ) / Real.exp ((L x) ^ F.a) =
      ((N x + 1 : ℕ) : ℝ) * Real.exp (-((L x) ^ F.a)) := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
  rw [hratio]
  calc
    ((N x + 1 : ℕ) : ℝ) * Real.exp (-((L x) ^ F.a)) ≤
        (5 * L x) * Real.exp (-((L x) ^ F.a)) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ = 5 * (((L x) ^ F.a) ^ F.a⁻¹ * Real.exp (-((L x) ^ F.a))) := by
      rw [hpowEq]
      ring
    _ < 1 / 2 := by nlinarith
lemma residueMissMean_le_half_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (hLx : 1 ≤ L x)
    (hsmall : ((N x + 1 : ℕ) : ℝ) / Real.exp ((L x) ^ F.a) < 1 / 2)
    (n : ℕ) (hn : n ≤ N x) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (p : P.GroupPrime) :
    residueMissMean n q h p ≤ 1 / 2 := by
  have hpLower := groupPrime_lower_of_admissible hP hLx p
  have hNumerator : 0 ≤ ((N x + 1 : ℕ) : ℝ) := by positivity
  have hExp : 0 < Real.exp ((L x) ^ F.a) := Real.exp_pos _
  have hnR : (n + 1 : ℝ) ≤ ((N x + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hn 1
  calc
    residueMissMean n q h p ≤ (n + 1 : ℝ) / (p.val : ℝ) :=
      (residueMissMean_bounds n q h hq p).2
    _ ≤ ((N x + 1 : ℕ) : ℝ) / (p.val : ℝ) := by
      exact div_le_div_of_nonneg_right hnR (by positivity)
    _ ≤ ((N x + 1 : ℕ) : ℝ) / Real.exp ((L x) ^ F.a) :=
      div_le_div_of_nonneg_left hNumerator hExp hpLower
    _ ≤ 1 / 2 := le_of_lt hsmall
lemma residuePrimePathFactor_eq_one_sub_miss {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (r : Fin p.val)
    (hactive : ∀ i, p.val ∉ active i) :
    residuePrimePathFactor n q h active p r =
      1 - residueMissCoefficient n q h p r := by
  simp [residuePrimePathFactor, residueMissCoefficient, hactive]
lemma residuePrimeExpectationFactor_eq_one_sub_missMean {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime)
    (hactive : ∀ i, p.val ∉ active i) :
    (p.val : ℝ)⁻¹ *
        ∑ r : Fin p.val, residuePrimePathFactor n q h active p r =
      1 - residueMissMean n q h p := by
  rw [Finset.sum_congr rfl (fun r hr => residuePrimePathFactor_eq_one_sub_miss n q h active p r hactive)]
  rw [Finset.sum_sub_distrib]
  have hcard : (∑ _r : Fin p.val, (1 : ℝ)) = (p.val : ℝ) := by simp
  rw [hcard]
  dsimp [residueMissMean]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (groupPrime_prime p).ne_zero
  field_simp [hp]
lemma residuePrimeExpectationFactor_active_split {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) :
    (p.val : ℝ)⁻¹ *
        ∑ r : Fin p.val, residuePrimePathFactor n q h active p r =
      if p.val ∈ activePrimeSet n active then
        (p.val : ℝ)⁻¹ *
          ∑ r ∈ activeAllowedResidues n h active p, residuePathDamping n q h active p r
      else 1 - residueMissMean n q h p := by
  by_cases hp : p.val ∈ activePrimeSet n active
  · simpa [hp] using residuePrimePathExpectationFactor_as_allowed_sum n q h active p
  · have hnone : ∀ i, p.val ∉ active i := by
      intro i hi
      exact hp ((mem_activePrimeSet_iff n active p.val).2 ⟨i, hi⟩)
    simpa [hp] using residuePrimeExpectationFactor_eq_one_sub_missMean n q h active p hnone
lemma residueExpectation_active_inactive_factorization {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) :
    P.residueExpectation n q h active =
      (∏ p ∈ activeGroupPrimes (P := P) n active,
        (p.val : ℝ)⁻¹ *
          ∑ r ∈ activeAllowedResidues n h active p,
            residuePathDamping n q h active p r) *
      ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        (1 - residueMissMean n q h p) := by
  classical
  rw [residueExpectation_factorization]
  rw [← Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset P.GroupPrime))
    (p := fun p => p.val ∈ activePrimeSet n active)
    (f := fun p => (p.val : ℝ)⁻¹ *
      ∑ r : Fin p.val, residuePrimePathFactor n q h active p r)]
  simp only [activeGroupPrimes, inactiveGroupPrimes]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    simpa [(Finset.mem_filter.mp hp).2] using
      residuePrimeExpectationFactor_active_split n q h active p
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot : p.val ∉ activePrimeSet n active := (Finset.mem_filter.mp hp).2
    simpa [hnot] using residuePrimeExpectationFactor_active_split n q h active p
lemma inactiveResidueAssignmentWeight_bounds {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (U : Finset P.GroupPrime)
    (a : ∀ p : P.GroupPrime, p ∈ U → Fin p.val) :
    0 ≤ inactiveResidueAssignmentWeight n q h U a ∧
      inactiveResidueAssignmentWeight n q h U a ≤ 1 := by
  classical
  constructor
  · simp only [inactiveResidueAssignmentWeight]
    apply Finset.prod_nonneg
    intro p hp
    exact residueMissCoefficient_nonneg n q h hq p.val (a p.val p.property)
  · simp only [inactiveResidueAssignmentWeight]
    apply Finset.prod_le_one₀
    · intro p hp
      exact residueMissCoefficient_nonneg n q h hq p.val (a p.val p.property)
    · intro p hp
      exact residueMissCoefficient_le_one n q h hq p.val (a p.val p.property)
lemma inactiveResidueAssignment_card {P: PrimeGroups} (U: Finset P.GroupPrime) :
    (U.pi (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))).card =
      ∏ p ∈ U, p.val := by
  simp
lemma active_inactive_miss_monomial_average_error {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ) (U : Finset P.GroupPrime)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            ∏ p ∈ U, integerMissValue n q h p z -
      (activeModulusReal (P := P) n active)⁻¹ *
        ∏ p ∈ U, residueMissMean n q h p) ≤
      ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∏ p ∈ U, (p.val : ℝ) := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := (I.card : ℝ)
  let A := activeGroupPrimes (P := P) n active
  let S := A ∪ U
  let B := U.pi (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))
  have hM : 0 < M := by
    dsimp [M, I]
    exact_mod_cast hcard
  have hM0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  have hmodA : 0 < activeModulusReal (P := P) n active := by
    unfold activeModulusReal
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (groupPrime_prime p).pos
  have hmodU : 0 < ∏ p ∈ U, (p.val : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (groupPrime_prime p).pos
  have hmodSub :
      (∏ i : {p // p ∈ S}, (i.val.val : ℝ)) =
        activeModulusReal (P := P) n active * ∏ p ∈ U, (p.val : ℝ) := by
    calc
      (∏ i : {p // p ∈ S}, (i.val.val : ℝ)) =
          ∏ p ∈ S, (p.val : ℝ) := by
            simpa using (Finset.prod_coe_sort S (fun p : P.GroupPrime => (p.val : ℝ)))
      _ = (∏ p ∈ A, (p.val : ℝ)) * ∏ p ∈ U, (p.val : ℝ) := by
            rw [Finset.prod_union hdisj]
      _ = activeModulusReal (P := P) n active * ∏ p ∈ U, (p.val : ℝ) := by
            rfl
  have hmodInv :
      (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ =
        (activeModulusReal (P := P) n active)⁻¹ *
          ∏ p ∈ U, (p.val : ℝ)⁻¹ := by
    rw [hmodSub, mul_inv]
    rw [Finset.prod_inv_distrib]
  have hprodMeans :
      ∏ p ∈ U, residueMissMean n q h p =
        (∏ p ∈ U, (p.val : ℝ)⁻¹) *
          ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a := by
    rw [inactiveResidueAssignmentWeight_sum]
    simp_rw [residueMissMean]
    rw [Finset.prod_mul_distrib]
  have hmeanExpand :
      (activeModulusReal (P := P) n active)⁻¹ *
          ∏ p ∈ U, residueMissMean n q h p =
        ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
          (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ := by
    rw [hprodMeans, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← hmodInv]
    ring
  have hactualExpand :
      M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            ∏ p ∈ U, integerMissValue n q h p z =
        ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
          (M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) := by
    have hsum :
        ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              ∏ p ∈ U, integerMissValue n q h p z =
          ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
            ∑ z ∈ I,
              (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0) := by
      calc
        _ = ∑ z ∈ I, ∑ a ∈ B,
              ((if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) *
                  inactiveResidueAssignmentWeight n q h U a := by
              apply Finset.sum_congr rfl
              intro z hz
              rw [integerMissProduct_expansion, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a ha
              ring
        _ = ∑ a ∈ B, ∑ z ∈ I,
              ((if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) *
                  inactiveResidueAssignmentWeight n q h U a := by
              rw [Finset.sum_comm]
        _ = _ := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z hz
              ring
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hdiff :
      abs (∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
          ((M⁻¹ * ∑ z ∈ I,
              (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) -
            (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹)) ≤
        M⁻¹ * (B.card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ B,
            abs (inactiveResidueAssignmentWeight n q h U a *
              ((M⁻¹ * ∑ z ∈ I,
                  (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                    (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) -
                (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹)) := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ B, M⁻¹ := by
            apply Finset.sum_le_sum
            intro a ha
            rw [abs_mul]
            have hweight := inactiveResidueAssignmentWeight_bounds n q h hq U a
            have herr := active_inactive_assignment_class_average_error n active U hdisj
              rA a lo hi hlohi hcard
            calc
              |inactiveResidueAssignmentWeight n q h U a| *
                    |M⁻¹ * ∑ z ∈ I,
                      (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                        (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0) -
                      (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹| ≤
                  1 * M⁻¹ := by
                    calc
                      _ ≤ 1 *
                          |M⁻¹ * ∑ z ∈ I,
                            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                              (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0) -
                            (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹| :=
                          mul_le_mul_of_nonneg_right
                            (abs_le.mpr ⟨by linarith [hweight.1], hweight.2⟩)
                            (abs_nonneg _)
                      _ ≤ 1 * M⁻¹ :=
                          mul_le_mul_of_nonneg_left herr (by norm_num)
              _ = M⁻¹ := by ring
      _ = M⁻¹ * (B.card : ℝ) := by simp [mul_comm]
  have hcardB : (B.card : ℝ) = ∏ p ∈ U, (p.val : ℝ) := by
    exact_mod_cast (inactiveResidueAssignment_card U)
  have htarget :
      (activeModulusReal (P := P) n active)⁻¹ *
          ∏ p ∈ U, residueMissMean n q h p =
        ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
          (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ := hmeanExpand
  rw [show (Finset.Ico lo hi : Finset ℤ) = I by rfl,
    show ((Finset.Ico lo hi).card : ℝ)⁻¹ = M⁻¹ by rfl,
    hactualExpand, htarget]
  have hrewrite :
      (∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
          (M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0))) -
        ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
          (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ =
      ∑ a ∈ B, inactiveResidueAssignmentWeight n q h U a *
        ((M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) -
          (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹) := by
    symm
    calc
      _ = ∑ a ∈ B,
            (inactiveResidueAssignmentWeight n q h U a *
                (M⁻¹ * ∑ z ∈ I,
                  (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                    (if inactiveResidueAssignmentHits U z a then (1 : ℝ) else 0)) -
              inactiveResidueAssignmentWeight n q h U a *
                (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [hrewrite]
  simpa [I, M, hcardB, mul_comm] using hdiff
lemma active_inactive_miss_elementary_average_error {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ) (U : Finset P.GroupPrime)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (k : ℕ) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            elementarySymmetric (fun p => integerMissValue n q h p z) U k -
      (activeModulusReal (P := P) n active)⁻¹ *
        elementarySymmetric (fun p => residueMissMean n q h p) U k) ≤
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
        elementarySymmetric (fun p => (p.val : ℝ)) U k := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := (I.card : ℝ)
  let A := activeGroupPrimes (P := P) n active
  let V := U.powersetCard k
  have hM : 0 < M := by
    dsimp [M, I]
    exact_mod_cast hcard
  have hM0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  have hsumActual :
      ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            elementarySymmetric (fun p => integerMissValue n q h p z) U k =
        ∑ v ∈ V, ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            ∏ p ∈ v, integerMissValue n q h p z := by
    calc
      _ = ∑ z ∈ I, ∑ v ∈ V,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              ∏ p ∈ v, integerMissValue n q h p z := by
              apply Finset.sum_congr rfl
              intro z hz
              simp only [elementarySymmetric]
              rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  have hactualExpand :
      M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            elementarySymmetric (fun p => integerMissValue n q h p z) U k =
        ∑ v ∈ V, M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            ∏ p ∈ v, integerMissValue n q h p z := by
    rw [hsumActual, Finset.mul_sum]
  have hmeanExpand :
      (activeModulusReal (P := P) n active)⁻¹ *
          elementarySymmetric (fun p => residueMissMean n q h p) U k =
        ∑ v ∈ V, (activeModulusReal (P := P) n active)⁻¹ *
          ∏ p ∈ v, residueMissMean n q h p := by
    simp only [elementarySymmetric]
    rw [Finset.mul_sum]
  have herrorSum :
      abs (∑ v ∈ V,
        ((M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              ∏ p ∈ v, integerMissValue n q h p z) -
          (activeModulusReal (P := P) n active)⁻¹ *
            ∏ p ∈ v, residueMissMean n q h p)) ≤
        M⁻¹ * ∑ v ∈ V, ∏ p ∈ v, (p.val : ℝ) := by
    calc
      _ ≤ ∑ v ∈ V,
          abs ((M⁻¹ * ∑ z ∈ I,
              (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                ∏ p ∈ v, integerMissValue n q h p z) -
            (activeModulusReal (P := P) n active)⁻¹ *
              ∏ p ∈ v, residueMissMean n q h p) := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ V, M⁻¹ * ∏ p ∈ v, (p.val : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            have hvsub : v ⊆ U := (Finset.mem_powersetCard.mp hv).1
            have hdv : Disjoint A v := hdisj.mono_right hvsub
            simpa [I, M] using
              active_inactive_miss_monomial_average_error n q h hq active v hdv rA
                lo hi hlohi hcard
      _ = M⁻¹ * ∑ v ∈ V, ∏ p ∈ v, (p.val : ℝ) := by
            rw [Finset.mul_sum]
  rw [show (Finset.Ico lo hi : Finset ℤ) = I by rfl,
    show ((Finset.Ico lo hi).card : ℝ)⁻¹ = M⁻¹ by rfl,
    hactualExpand, hmeanExpand]
  have hsumDiff :
      (∑ v ∈ V,
        M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            ∏ p ∈ v, integerMissValue n q h p z) -
        ∑ v ∈ V,
          (activeModulusReal (P := P) n active)⁻¹ *
            ∏ p ∈ v, residueMissMean n q h p =
      ∑ v ∈ V,
        ((M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              ∏ p ∈ v, integerMissValue n q h p z) -
          (activeModulusReal (P := P) n active)⁻¹ *
            ∏ p ∈ v, residueMissMean n q h p) := by
    symm
    calc
      _ = ∑ v ∈ V,
            (M⁻¹ * ∑ z ∈ I,
                (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                  ∏ p ∈ v, integerMissValue n q h p z -
              (activeModulusReal (P := P) n active)⁻¹ *
                ∏ p ∈ v, residueMissMean n q h p) := by
              apply Finset.sum_congr rfl
              intro v hv
              ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [hsumDiff]
  simpa [I, M, elementarySymmetric] using herrorSum
lemma active_inactive_miss_truncation_average_error {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ) (U : Finset P.GroupPrime)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H : ℕ) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            inclusionTruncation (fun p => integerMissValue n q h p z) U H -
      (activeModulusReal (P := P) n active)⁻¹ *
        inclusionTruncation (fun p => residueMissMean n q h p) U H) ≤
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (H + 1),
          elementarySymmetric (fun p => (p.val : ℝ)) U k := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := (I.card : ℝ)
  let K := Finset.range (H + 1)
  have hsumActual :
      ∑ z ∈ I,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            inclusionTruncation (fun p => integerMissValue n q h p z) U H =
        ∑ k ∈ K, (-1 : ℝ) ^ k *
          ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              elementarySymmetric (fun p => integerMissValue n q h p z) U k := by
    calc
      _ = ∑ z ∈ I, ∑ k ∈ K,
            (-1 : ℝ) ^ k *
              ((if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                elementarySymmetric (fun p => integerMissValue n q h p z) U k) := by
              apply Finset.sum_congr rfl
              intro z hz
              simp only [inclusionTruncation]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k hk
              ring
      _ = ∑ k ∈ K, ∑ z ∈ I,
            (-1 : ℝ) ^ k *
              ((if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                elementarySymmetric (fun p => integerMissValue n q h p z) U k) := by
              rw [Finset.sum_comm]
      _ = _ := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.mul_sum]
  have hactualExpand :
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ z ∈ I,
            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
              inclusionTruncation (fun p => integerMissValue n q h p z) U H =
        ∑ k ∈ K, (-1 : ℝ) ^ k *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ z ∈ I,
              (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                elementarySymmetric (fun p => integerMissValue n q h p z) U k) := by
    rw [hsumActual, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hmeanExpand :
      (activeModulusReal (P := P) n active)⁻¹ *
          inclusionTruncation (fun p => residueMissMean n q h p) U H =
        ∑ k ∈ K, (-1 : ℝ) ^ k *
          ((activeModulusReal (P := P) n active)⁻¹ *
            elementarySymmetric (fun p => residueMissMean n q h p) U k) := by
    simp only [inclusionTruncation]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [show (Finset.Ico lo hi : Finset ℤ) = I by rfl,
    hactualExpand, hmeanExpand]
  have hterm : ∀ k ∈ K,
      abs (((-1 : ℝ) ^ k) *
            (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ z ∈ I,
                (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                  elementarySymmetric (fun p => integerMissValue n q h p z) U k) -
            ((-1 : ℝ) ^ k) *
              ((activeModulusReal (P := P) n active)⁻¹ *
                elementarySymmetric (fun p => residueMissMean n q h p) U k)) ≤
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          elementarySymmetric (fun p => (p.val : ℝ)) U k := by
    intro k hk
    rw [← mul_sub, abs_mul]
    have hbase := active_inactive_miss_elementary_average_error n q h hq active U
      hdisj rA lo hi hlohi hcard k
    have hsign : |(-1 : ℝ) ^ k| = 1 := by simp
    rw [hsign, one_mul]
    simpa [I] using hbase
  have hsumDiff :
      (∑ k ∈ K, (-1 : ℝ) ^ k *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ z ∈ I,
              (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                elementarySymmetric (fun p => integerMissValue n q h p z) U k)) -
        ∑ k ∈ K, (-1 : ℝ) ^ k *
          ((activeModulusReal (P := P) n active)⁻¹ *
            elementarySymmetric (fun p => residueMissMean n q h p) U k) =
      ∑ k ∈ K,
        (((-1 : ℝ) ^ k) *
            (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ z ∈ I,
                (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                  elementarySymmetric (fun p => integerMissValue n q h p z) U k) -
          ((-1 : ℝ) ^ k) *
            ((activeModulusReal (P := P) n active)⁻¹ *
              elementarySymmetric (fun p => residueMissMean n q h p) U k)) := by
    symm
    rw [Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ K,
          abs (((-1 : ℝ) ^ k) *
              (((Finset.Ico lo hi).card : ℝ)⁻¹ *
                ∑ z ∈ I,
                  (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                    elementarySymmetric (fun p => integerMissValue n q h p z) U k) -
              ((-1 : ℝ) ^ k) *
                ((activeModulusReal (P := P) n active)⁻¹ *
                  elementarySymmetric (fun p => residueMissMean n q h p) U k)) := by
          rw [hsumDiff]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ K, elementarySymmetric (fun p => (p.val : ℝ)) U k := by
          calc
            _ ≤ ∑ k ∈ K,
                ((Finset.Ico lo hi).card : ℝ)⁻¹ *
                  elementarySymmetric (fun p => (p.val : ℝ)) U k :=
              Finset.sum_le_sum fun k hk => hterm k hk
            _ = _ := by rw [Finset.mul_sum]
lemma active_inactive_miss_product_average_error {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ) (U : Finset P.GroupPrime)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (hμ : ∀ p ∈ U, 0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ 1)
    (lambdaTot : ℝ) (hlambdaTot : 0 ≤ lambdaTot)
    (hlambdaTotsum : (∑ p ∈ U, residueMissMean n q h p) ≤ lambdaTot)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H : ℕ) (hHeven : H % 2 = 0) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi,
          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
            ∏ p ∈ U, (1 - integerMissValue n q h p z) -
      (activeModulusReal (P := P) n active)⁻¹ *
        ∏ p ∈ U, (1 - residueMissMean n q h p)) ≤
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 1),
            elementarySymmetric (fun p => (p.val : ℝ)) U k +
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 2),
            elementarySymmetric (fun p => (p.val : ℝ)) U k +
        (activeModulusReal (P := P) n active)⁻¹ *
          (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := (I.card : ℝ)
  let X : P.GroupPrime → ℤ → ℝ := fun p z => integerMissValue n q h p z
  let Xz (z : ℤ) : P.GroupPrime → ℝ := fun p => X p z
  let μ : P.GroupPrime → ℝ := fun p => residueMissMean n q h p
  let ind : ℤ → ℝ := fun z => if activeAssignmentHits n active z rA then 1 else 0
  have hMpos : 0 < M := by
    dsimp [M, I]
    exact_mod_cast hcard
  have hM0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
  have hQpos : 0 < activeModulusReal (P := P) n active := by
    unfold activeModulusReal
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (groupPrime_prime p).pos
  have hQ0 : 0 ≤ (activeModulusReal (P := P) n active)⁻¹ :=
    inv_nonneg.mpr hQpos.le
  have hX : ∀ p ∈ U, ∀ z, 0 ≤ X p z ∧ X p z ≤ 1 := by
    intro p hp z
    exact integerMissValue_bounds n q h hq p z
  have hμ' : ∀ p ∈ U, 0 ≤ μ p ∧ μ p ≤ 1 := by
    simpa [μ] using hμ
  have hHsuccEven : (H + 1) % 2 = 1 := by omega
  have hstep : inclusionTruncation μ U H - inclusionTruncation μ U (H + 1) =
      elementarySymmetric μ U (H + 1) := by
    have hdiv : H = 2 * (H / 2) := by omega
    have hHone : H + 1 = 2 * (H / 2) + 1 := congrArg (fun t : ℕ => t + 1) hdiv
    have hsign : (-1 : ℝ) ^ (H + 1) = -1 := by
      calc
        (-1 : ℝ) ^ (H + 1) = (-1 : ℝ) ^ (2 * (H / 2) + 1) :=
          congrArg (fun t : ℕ => (-1 : ℝ) ^ t) hHone
        _ = (-1 : ℝ) ^ (2 * (H / 2)) * (-1 : ℝ) := by rw [pow_succ]
        _ = ((-1 : ℝ) ^ 2) ^ (H / 2) * (-1 : ℝ) := by rw [← pow_mul]
        _ = -1 := by norm_num
    rw [inclusionTruncation_succ, hsign]
    ring
  have hμsumNonneg : 0 ≤ ∑ p ∈ U, μ p :=
    Finset.sum_nonneg fun p hp => (hμ' p hp).1
  have htailElem :
      elementarySymmetric μ U (H + 1) ≤
        lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) := by
    have hbound := elementarySymmetric_bound μ U
      (fun p hp => (hμ' p hp).1) (H + 1)
    calc
      elementarySymmetric μ U (H + 1) ≤
          (∑ p ∈ U, μ p) ^ (H + 1) / ((H + 1).factorial : ℝ) := hbound
      _ ≤ lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ hμsumNonneg hlambdaTotsum (H + 1)
  have htail0 : 0 ≤ lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) := by positivity
  have hXupper (z : ℤ) :
      ∏ p ∈ U, (1 - X p z) ≤ inclusionTruncation (Xz z) U H := by
    apply (inclusionTruncation_bonferroni (Xz z) U (fun p hp => hX p hp z) H).1
    exact hHeven
  have hXlower (z : ℤ) :
      inclusionTruncation (Xz z) U (H + 1) ≤ ∏ p ∈ U, (1 - X p z) := by
    apply (inclusionTruncation_bonferroni (Xz z) U (fun p hp => hX p hp z) (H + 1)).2
    exact hHsuccEven
  have hμupper : ∏ p ∈ U, (1 - μ p) ≤ inclusionTruncation μ U H := by
    apply (inclusionTruncation_bonferroni μ U hμ' H).1
    exact hHeven
  have hμlower : inclusionTruncation μ U (H + 1) ≤ ∏ p ∈ U, (1 - μ p) := by
    apply (inclusionTruncation_bonferroni μ U hμ' (H + 1)).2
    exact hHsuccEven
  let avgProd : ℝ := M⁻¹ * ∑ z ∈ I, ind z * ∏ p ∈ U, (1 - X p z)
  let avgHigh : ℝ := M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (Xz z) U H
  let avgLow : ℝ := M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (Xz z) U (H + 1)
  let meanProd : ℝ := (activeModulusReal (P := P) n active)⁻¹ *
    ∏ p ∈ U, (1 - μ p)
  let meanHigh : ℝ := (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation μ U H
  let meanLow : ℝ := (activeModulusReal (P := P) n active)⁻¹ *
    inclusionTruncation μ U (H + 1)
  have havgHigh : avgProd ≤ avgHigh := by
    dsimp [avgProd, avgHigh]
    apply mul_le_mul_of_nonneg_left _ hM0
    apply Finset.sum_le_sum
    intro z hz
    by_cases hzA : activeAssignmentHits n active z rA
    · simpa [ind, hzA, X] using hXupper z
    · simp [ind, hzA]
  have havgLow : avgLow ≤ avgProd := by
    dsimp [avgLow, avgProd]
    apply mul_le_mul_of_nonneg_left _ hM0
    apply Finset.sum_le_sum
    intro z hz
    by_cases hzA : activeAssignmentHits n active z rA
    · simpa [ind, hzA, X] using hXlower z
    · simp [ind, hzA]
  have hmeanLow : meanLow ≤ meanProd := by
    dsimp [meanLow, meanProd]
    exact mul_le_mul_of_nonneg_left hμlower hQ0
  have hmeanHigh : meanProd ≤ meanHigh := by
    dsimp [meanHigh, meanProd]
    exact mul_le_mul_of_nonneg_left hμupper hQ0
  have htail : meanHigh - meanLow ≤
      (activeModulusReal (P := P) n active)⁻¹ *
        (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
    dsimp [meanHigh, meanLow]
    rw [← mul_sub, hstep]
    exact mul_le_mul_of_nonneg_left htailElem hQ0
  have errH :
      |avgHigh - meanHigh| ≤ M⁻¹ *
        ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k := by
    simpa [avgHigh, meanHigh, I, M, ind, X, Xz, μ] using
      active_inactive_miss_truncation_average_error n q h hq active U hdisj rA
        lo hi hlohi hcard H
  have errHsucc :
      |avgLow - meanLow| ≤ M⁻¹ *
        ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k := by
    simpa [avgLow, meanLow, I, M, ind, X, Xz, μ] using
      active_inactive_miss_truncation_average_error n q h hq active U hdisj rA
        lo hi hlohi hcard (H + 1)
  let E0 := M⁻¹ *
    ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k
  let E1 := M⁻¹ *
    ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    apply mul_nonneg hM0
    apply Finset.sum_nonneg
    intro k hk
    unfold elementarySymmetric
    apply Finset.sum_nonneg
    intro v hv
    exact Finset.prod_nonneg fun p hp => by positivity
  have hE1 : 0 ≤ E1 := by
    dsimp [E1]
    apply mul_nonneg hM0
    apply Finset.sum_nonneg
    intro k hk
    unfold elementarySymmetric
    apply Finset.sum_nonneg
    intro v hv
    exact Finset.prod_nonneg fun p hp => by positivity
  have hupper : avgProd - meanProd ≤ E0 + E1 +
      (activeModulusReal (P := P) n active)⁻¹ *
        (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
    have hmain : avgHigh - meanHigh ≤ E0 := by
      dsimp [E0]
      exact (abs_le.mp errH).2
    dsimp [avgProd, meanProd] at havgHigh hmeanLow ⊢
    dsimp [avgHigh, meanLow, E0, E1] at hmain htail ⊢
    calc
      _ ≤ avgHigh - meanLow := by linarith
      _ = (avgHigh - meanHigh) + (meanHigh - meanLow) := by ring
      _ ≤ E0 + E1 +
          (activeModulusReal (P := P) n active)⁻¹ *
            (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
          have hE1' : 0 ≤ E1 := by positivity
          linarith
  have hlower : meanProd - avgProd ≤ E0 + E1 +
      (activeModulusReal (P := P) n active)⁻¹ *
        (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
    have hmain : meanLow - avgLow ≤ E1 := by
      dsimp [E1]
      have h := (abs_le.mp errHsucc).1
      linarith
    dsimp [avgProd, meanProd] at havgLow hmeanHigh ⊢
    dsimp [avgLow, meanHigh, E0, E1] at hmain htail ⊢
    calc
      _ ≤ meanHigh - avgLow := by linarith
      _ = (meanHigh - meanLow) + (meanLow - avgLow) := by ring
      _ ≤ E0 + E1 +
          (activeModulusReal (P := P) n active)⁻¹ *
            (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
          have hE0' : 0 ≤ E0 := by positivity
          linarith
  rw [show (Finset.Ico lo hi : Finset ℤ) = I by rfl,
    show ((Finset.Ico lo hi).card : ℝ)⁻¹ = M⁻¹ by rfl]
  change |avgProd - meanProd| ≤ _
  rw [abs_le]
  constructor <;> linarith
lemma activeAssignmentWeight_nonneg {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (a : ∀ p : P.GroupPrime,
      p ∈ activeGroupPrimes (P := P) n active → Fin p.val) :
    0 ≤ activeAssignmentWeight n q h active a := by
  classical
  unfold activeAssignmentWeight
  apply Finset.prod_nonneg
  intro p hp
  unfold residuePathDamping
  apply Finset.prod_nonneg
  intro i hi
  by_cases hactive : p.val.val ∈ active i
  · simp [hactive]
  · by_cases hdiv : (p.val.val : ℤ) ∣ (a p.val p.property).val + h i
    · simp [hactive, hdiv, (hq i).1]
    · simp [hactive, hdiv]
lemma scaled_errors_to_relative_budget {A S lambdaTot Q errCRT tail prod: ℝ}
    (hQ : 0 < Q) (hprod : Real.exp (-2 * lambdaTot) ≤ prod)
    (hCRT : Q * errCRT ≤ Real.exp (-A * S - 2 * lambdaTot - 4))
    (hTail : tail ≤ Real.exp (-A * S - 2 * lambdaTot - 4)) :
    errCRT + Q⁻¹ * tail ≤ Real.exp (-A * S) * (Q⁻¹ * prod) := by
  have hExp4 : 2 ≤ Real.exp (4 : ℝ) := by
    calc
      2 ≤ 1 + 4 := by norm_num
      _ ≤ Real.exp 4 := by simpa [add_comm] using Real.add_one_le_exp (4 : ℝ)
  have hFactor : 2 * Real.exp (-4 : ℝ) ≤ 1 := by
    rw [Real.exp_neg]
    exact (div_le_one (Real.exp_pos (4 : ℝ))).2 hExp4
  let t : ℝ := -A * S - 2 * lambdaTot
  have hsum : Real.exp (t - 4) + Real.exp (t - 4) ≤ Real.exp t := by
    have hmul : Real.exp (t - 4) = Real.exp t * Real.exp (-4 : ℝ) := by
      rw [show t - 4 = t + (-4) by ring, Real.exp_add]
    calc
      Real.exp (t - 4) + Real.exp (t - 4) =
          Real.exp t * (2 * Real.exp (-4 : ℝ)) := by rw [hmul]; ring
      _ ≤ Real.exp t * 1 := mul_le_mul_of_nonneg_left hFactor (Real.exp_pos _).le
      _ = Real.exp t := by ring
  have hscaled : Q * errCRT + tail ≤ Real.exp (-A * S - 2 * lambdaTot) := by
    calc
      _ ≤ Real.exp (t - 4) + Real.exp (t - 4) := by
          exact add_le_add (by simpa [t] using hCRT) (by simpa [t] using hTail)
      _ ≤ Real.exp t := hsum
      _ = Real.exp (-A * S - 2 * lambdaTot) := by rfl
  have hQinv : 0 ≤ Q⁻¹ := inv_nonneg.mpr hQ.le
  calc
    errCRT + Q⁻¹ * tail = Q⁻¹ * (Q * errCRT + tail) := by
      field_simp [hQ.ne']
    _ ≤ Q⁻¹ * Real.exp (-A * S - 2 * lambdaTot) :=
      mul_le_mul_of_nonneg_left hscaled hQinv
    _ = Real.exp (-A * S) * (Q⁻¹ * Real.exp (-2 * lambdaTot)) := by
      rw [show -A * S - 2 * lambdaTot = (-A * S) + (-2 * lambdaTot) by ring,
        Real.exp_add]
      ring
    _ ≤ Real.exp (-A * S) * (Q⁻¹ * prod) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hprod hQinv
      · positivity
lemma uniform_residue_replacement_of_error_budget {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ)
    (hμ : ∀ p ∈ inactiveGroupPrimes (P := P) n active,
      0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ 1)
    (lambdaTot : ℝ) (hlambdaTot : 0 ≤ lambdaTot)
    (hlambdaTotsum :
      (∑ p ∈ inactiveGroupPrimes (P := P) n active, residueMissMean n q h p) ≤
        lambdaTot)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H : ℕ) (hHeven : H % 2 = 0)
    (eps : ℝ)
    (herr :
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 1),
            elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ))
              (inactiveGroupPrimes (P := P) n active) k +
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 2),
            elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ))
              (inactiveGroupPrimes (P := P) n active) k +
        (activeModulusReal (P := P) n active)⁻¹ *
          (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) ≤
      eps * (activeModulusReal (P := P) n active)⁻¹ *
        ∏ p ∈ inactiveGroupPrimes (P := P) n active,
          (1 - residueMissMean n q h p)) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi, P.pathFactor n q h active z -
      P.residueExpectation n q h active) ≤
      eps * P.residueExpectation n q h active := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := (I.card : ℝ)
  let Aset := activeGroupPrimes (P := P) n active
  let U := inactiveGroupPrimes (P := P) n active
  let B := Aset.pi (fun p : P.GroupPrime => activeAllowedResidues n h active p)
  let w := fun (a : ∀ p : P.GroupPrime, p ∈ Aset → Fin p.val) =>
    activeAssignmentWeight n q h active a
  let base := (activeModulusReal (P := P) n active)⁻¹ *
    ∏ p ∈ U, (1 - residueMissMean n q h p)
  have hM0 : 0 ≤ M⁻¹ := by
    dsimp [M, I]
    exact inv_nonneg.mpr (by exact_mod_cast hcard.le)
  have hdisj : Disjoint Aset U := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpU
    exact (Finset.mem_filter.mp hpU).2 ((Finset.mem_filter.mp hpA).2)
  have hweight : ∀ a ∈ B, 0 ≤ w a := by
    intro a ha
    exact activeAssignmentWeight_nonneg n q h active hq a
  have hpathExpand :
      M⁻¹ * ∑ z ∈ I, P.pathFactor n q h active z =
        ∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
            ∏ p ∈ U, (1 - integerMissValue n q h p z)) := by
    have hsum :
        ∑ z ∈ I, P.pathFactor n q h active z =
          ∑ a ∈ B, w a * ∑ z ∈ I,
            (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
              ∏ p ∈ U, (1 - integerMissValue n q h p z) := by
      calc
        _ = ∑ z ∈ I, ∑ a ∈ B,
              ((if activeAssignmentHits n active z a then (1 : ℝ) else 0) * w a) *
                ∏ p ∈ U, (1 - integerMissValue n q h p z) := by
              apply Finset.sum_congr rfl
              intro z hz
              rw [pathFactor_as_active_assignment_sum]
              apply Finset.sum_congr rfl
              intro a ha
              by_cases hh : activeAssignmentHits n active z a
              · simp [hh, w, U, integerMissValue]
              · simp [hh, w, U, integerMissValue]
        _ = ∑ a ∈ B, ∑ z ∈ I,
              ((if activeAssignmentHits n active z a then (1 : ℝ) else 0) * w a) *
                ∏ p ∈ U, (1 - integerMissValue n q h p z) := by
              rw [Finset.sum_comm]
        _ = _ := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z hz
              ring
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hmeanExpand : P.residueExpectation n q h active =
      ∑ a ∈ B, w a * base := by
    rw [residueExpectation_active_inactive_factorization]
    rw [activeIndependentMass_eq_modulus_inv_weight_sum]
    calc
      _ = ∑ a ∈ B,
            ((activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ U,
              (1 - residueMissMean n q h p)) * w a := by
              calc
                _ = ((activeModulusReal (P := P) n active)⁻¹ *
                      ∏ p ∈ U, (1 - residueMissMean n q h p)) *
                    ∑ a ∈ B, activeAssignmentWeight n q h active a := by ring
                _ = _ := by rw [Finset.mul_sum]
      _ = _ := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [base, w]
            ring
  have hterm : ∀ a ∈ B,
      abs ((M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
            ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base) ≤
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
          ((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
          (activeModulusReal (P := P) n active)⁻¹ *
            (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
    intro a ha
    have hμ' : ∀ p ∈ U, 0 ≤ residueMissMean n q h p ∧
        residueMissMean n q h p ≤ 1 := by simpa [U] using hμ
    have hprod := active_inactive_miss_product_average_error n q h hq active U hdisj a
      hμ' lambdaTot hlambdaTot hlambdaTotsum lo hi hlohi hcard H hHeven
    simpa [I, M, base] using hprod
  have hweightedErr : ∀ a ∈ B,
      abs (w a *
          ((M⁻¹ * ∑ z ∈ I,
              (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
                ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base)) ≤
        w a *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            ((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            (activeModulusReal (P := P) n active)⁻¹ *
              (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ))) := by
    intro a ha
    rw [abs_mul]
    have hw := hweight a ha
    have hta := hterm a ha
    calc
      |w a| * |(M⁻¹ * ∑ z ∈ I,
          (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
            ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base| ≤
        w a * |(M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
              ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base| :=
          mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨by linarith [hw], by rfl⟩) (abs_nonneg _)
      _ ≤ w a *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            ((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            (activeModulusReal (P := P) n active)⁻¹ *
              (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hta hw
  have hdiff :
      abs (∑ a ∈ B, w a *
          ((M⁻¹ * ∑ z ∈ I,
              (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
                ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base)) ≤
        ∑ a ∈ B, w a *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            ((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            (activeModulusReal (P := P) n active)⁻¹ *
              (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ))) := by
    calc
      _ ≤ ∑ a ∈ B,
          abs (w a *
            ((M⁻¹ * ∑ z ∈ I,
                (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
                  ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base)) :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum hweightedErr
  change |M⁻¹ * ∑ z ∈ I, P.pathFactor n q h active z -
    P.residueExpectation n q h active| ≤ eps * P.residueExpectation n q h active
  rw [hpathExpand, hmeanExpand]
  have hrewrite :
      (∑ a ∈ B, w a *
          (M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
              ∏ p ∈ U, (1 - integerMissValue n q h p z))) -
        ∑ a ∈ B, w a * base =
      ∑ a ∈ B, w a *
        ((M⁻¹ * ∑ z ∈ I,
            (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
              ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base) := by
    symm
    calc
      _ = ∑ a ∈ B,
            (w a * (M⁻¹ * ∑ z ∈ I,
                (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
                  ∏ p ∈ U, (1 - integerMissValue n q h p z)) - w a * base) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [hrewrite]
  have herrorBase :
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 1),
            elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k +
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 2),
            elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k +
        (activeModulusReal (P := P) n active)⁻¹ *
          (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) ≤ eps * base := by
    have herrAssoc :
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ k ∈ Finset.range (H + 1),
              elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k +
          ((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ k ∈ Finset.range (H + 2),
              elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k +
          (activeModulusReal (P := P) n active)⁻¹ *
            (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) ≤
        eps * ((activeModulusReal (P := P) n active)⁻¹ *
          ∏ p ∈ U, (1 - residueMissMean n q h p)) := by
      convert herr using 1; ring
    calc
      _ ≤ eps * ((activeModulusReal (P := P) n active)⁻¹ *
          ∏ p ∈ U, (1 - residueMissMean n q h p)) := herrAssoc
      _ = eps * base := by simp [base]
  have hbudget :
      (∑ a ∈ B, w a *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            ((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            (activeModulusReal (P := P) n active)⁻¹ *
              (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)))) ≤
        ∑ a ∈ B, w a * (eps * base) := by
    apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left herrorBase (hweight a ha)
  have hsumBound :
      abs (∑ a ∈ B, w a *
          ((M⁻¹ * ∑ z ∈ I,
              (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
                ∏ p ∈ U, (1 - integerMissValue n q h p z)) - base)) ≤
        eps * ∑ a ∈ B, w a * base := by
    calc
      _ ≤ ∑ a ∈ B, w a *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            ((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            (activeModulusReal (P := P) n active)⁻¹ *
              (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ))) := hdiff
      _ ≤ ∑ a ∈ B, w a * (eps * base) := hbudget
      _ = eps * ∑ a ∈ B, w a * base := by
            calc
              _ = ∑ a ∈ B, eps * (w a * base) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = _ := by rw [← Finset.mul_sum]
  simpa [hmeanExpand] using hsumBound
set_option maxHeartbeats 1000000 in
theorem uniform_residue_replacement_proof (F: FixedData) (J: ℕ) (A gamma: ℝ)
    (hA : 0 < A) (hgamma : 0 < gamma) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups), P.Admissible F x →
      ∀ (h : Fin (N x + 1) → ℤ) (active : Fin (N x + 1) → Finset ℕ),
      (∀ i, active i ⊆ P.allPrimes ∧
        (active i).card ≤ (J + F.ell) * P.count) →
      ∀ X : ℝ, x ^ gamma ≤ X → X ≤ x ^ gamma⁻¹ →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (N x) (visitQ F.q (N x)) h active z -
          P.residueExpectation (N x) (visitQ F.q (N x)) h active| ≤
        Real.exp (-A * N x * T x) *
          P.residueExpectation (N x) (visitQ F.q (N x)) h active := by
  classical
    let cLambda : ℝ := 4 * F.C₀ * F.vMax
    let Ktr : ℝ := Real.exp 1 * cLambda +
        (A + 2 * cLambda + 1) / Real.log 2 + 1
    let cActive : ℝ := 10 * F.C₀ * ((J + F.ell : ℕ) : ℝ)
    let cCRT : ℝ := cActive + 3 * (10 * Ktr + 3) + 3
    let cScale : ℝ := 5 * (A + 2 * cLambda) + 4
    let delta : ℝ := (48 : ℝ) / 100 - F.d
    have hF_d_pos : 0 < F.d :=
      lt_trans F.a_pos (lt_trans F.ab (lt_trans F.bc F.cd))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdelta : 0 < delta := by dsimp [delta]; linarith [F.d_lt]
    have hcLambda : 0 < cLambda := by
      dsimp [cLambda]
      positivity [F.C₀_pos, F.vMax_pos]
    have hKtr : 0 < Ktr := by
      dsimp [Ktr]
      positivity [hA, hcLambda, hlog2]
    have hcActive : 0 < cActive := by
      dsimp [cActive]
      positivity [F.C₀_pos, F.ell_pos]
    have hcCRT : 0 < cCRT := by
      dsimp [cCRT]
      positivity [hcActive, hKtr]
    have hcScale : 0 < cScale := by
      dsimp [cScale]
      positivity [hA, hcLambda]
    have hLtop : Tendsto L atTop atTop := by
      change Tendsto Real.log atTop atTop
      exact Real.tendsto_log_atTop
    have hTtop : Tendsto T atTop atTop := by
      change Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop
      exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hXpowTop : Tendsto (fun x : ℝ => x ^ gamma) atTop atTop :=
      tendsto_rpow_atTop hgamma
    have hL_event : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := hLtop.eventually_ge_atTop 1
    have hT_event : ∀ᶠ x : ℝ in atTop, 2 ≤ T x := hTtop.eventually_ge_atTop 2
    have hX_event : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ gamma := hXpowTop.eventually_ge_atTop 2
    have hmiss_event := eventually_N_add_one_div_exp_a_lt_half F
    have hprimeExp_event := eventually_const_mul_L_le_exp_Lpow
      (6 * F.C₀) F.d hF_d_pos
    have hdegreeExp_event := eventually_const_mul_L_rpow_le_exp_L_rpow
      (10 * Ktr + 4) 2 F.d hF_d_pos
    have hCRT_ratio_event : ∀ᶠ x : ℝ in atTop,
        T x / (L x) ^ delta < gamma / (4 * cCRT) := by
      have h := tendsto_T_div_L_rpow delta hdelta
      exact h.eventually (Iio_mem_nhds (div_pos hgamma (by positivity [hcCRT])))
    have hScale_ratio_event : ∀ᶠ x : ℝ in atTop,
        T x / (L x) ^ ((48 : ℝ) / 100) < gamma / (4 * cScale) := by
      have h := tendsto_T_div_L_rpow ((48 : ℝ) / 100) (by norm_num)
      exact h.eventually (Iio_mem_nhds (div_pos hgamma (by positivity [hcScale])))
    have hGood : ∀ᶠ x : ℝ in atTop,
        1 ≤ L x ∧ 2 ≤ T x ∧ 2 ≤ x ^ gamma ∧
          ((N x + 1 : ℕ) : ℝ) / Real.exp ((L x) ^ F.a) < 1 / 2 ∧
          6 * F.C₀ * L x ≤ Real.exp ((L x) ^ F.d) ∧
          (10 * Ktr + 4) * (L x) ^ (2 : ℝ) ≤ Real.exp ((L x) ^ F.d) ∧
          T x / (L x) ^ delta < gamma / (4 * cCRT) ∧
          T x / (L x) ^ ((48 : ℝ) / 100) < gamma / (4 * cScale) := by
      filter_upwards [hL_event, hT_event, hX_event, hmiss_event, hprimeExp_event,
        hdegreeExp_event, hCRT_ratio_event, hScale_ratio_event]
        with x hL hT hxPow hmiss hprimeExp hdegreeExp hCRTsmall hScalesmall
      exact ⟨hL, hT, hxPow, hmiss, hprimeExp, hdegreeExp, hCRTsmall, hScalesmall⟩
    obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hGood
    refine ⟨max x0 2, ?_⟩
    intro x hx P hP h active hactive X hXlo hXhi
    have hx0' : x0 ≤ x := le_trans (le_max_left x0 2) hx
    have hxTwo : 2 ≤ x := le_trans (le_max_right x0 2) hx
    obtain ⟨hL, hT, hxPow, hsmallMiss, hPrimeExp, hDegreeExp, hCRTsmall, hScalesmall⟩ :=
      hx0 x hx0'
    let n := N x
    let q : Fin (n + 1) → ℝ := visitQ F.q n
    let NT : ℝ := (n : ℝ) * T x
    let lambdaTot : ℝ := cLambda * NT
    let H : ℕ := 2 * Nat.ceil (Ktr * NT)
    let y : ℝ := (L x) ^ F.d
    let U := inactiveGroupPrimes (P := P) n active
    let Q := activeModulusReal (P := P) n active
    let Kactive : ℕ := (n + 1) * ((J + F.ell) * P.count)
    have hxpos : 0 < x := by linarith
    have hpow52_one : 1 ≤ (L x) ^ ((52 : ℝ) / 100) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le hL
        (show (0 : ℝ) ≤ (52 : ℝ) / 100 by norm_num)
      simpa using hpow
    have hRcast : 1 ≤ (R x : ℝ) := by
      dsimp [R]
      exact le_trans hpow52_one (by exact_mod_cast (Nat.le_ceil ((L x) ^ ((52 : ℝ) / 100))))
    have hNcast : (n : ℝ) = 2 * (R x : ℝ) := by simp [n, N]
    have hnTwo : 2 ≤ (n : ℝ) := by rw [hNcast]; nlinarith [hRcast]
    have hNT0 : 0 ≤ NT := by dsimp [NT]; positivity
    have hNT4 : 4 ≤ NT := by
      dsimp [NT]
      nlinarith [mul_nonneg (sub_nonneg.mpr hnTwo) (sub_nonneg.mpr hT)]
    have hNsharp : ((n + 1 : ℕ) : ℝ) ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by
      simpa [n] using N_add_one_le_five_Lpow52 hL
    have hNle : (n : ℝ) ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by
      dsimp [n]
      exact le_trans (by norm_num : (N x : ℝ) ≤ (N x + 1 : ℕ)) hNsharp
    have hTleL : T x ≤ L x := by
      dsimp [T]
      have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L x)
      linarith
    have hpow52_le_L : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (show (52 : ℝ) / 100 ≤ 1 by norm_num)
    have hNTle5 : NT ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := by
      dsimp [NT]
      exact mul_le_mul_of_nonneg_right hNle (by positivity)
    have hNTleL2 : NT ≤ 5 * (L x) ^ 2 := by
      calc
        NT ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := hNTle5
        _ ≤ 5 * L x * L x := by gcongr
        _ = 5 * (L x) ^ 2 := by rw [pow_two]; ring
    have hLambda0 : 0 ≤ lambdaTot := by dsimp [lambdaTot]; positivity
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := by
      intro i
      exact visitQ_bounds n i
    have hactiveCardVisit : ∀ i, (active i).card ≤ (J + F.ell) * P.count := by
      intro i
      exact (hactive i).2
    have hActiveCard := activeGroupPrimes_card_le_visits n J F.ell active hactiveCardVisit
    have hActiveCard' : (activeGroupPrimes (P := P) n active).card ≤ Kactive := by
      simpa [Kactive] using hActiveCard
    have hKactiveCast : (Kactive : ℝ) ≤ cActive *
        (L x) ^ ((52 : ℝ) / 100) * T x := by
      dsimp [Kactive, cActive]
      push_cast
      have hPcount := group_count_le_two_C0_mul_T hP
      have hJell0 : 0 ≤ (J : ℝ) + (F.ell : ℝ) := by positivity
      have hP0 : 0 ≤ (P.count : ℝ) := by positivity
      have hNsharp' : (n : ℝ) + 1 ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hNsharp
      calc
        _ ≤ 5 * (L x) ^ ((52 : ℝ) / 100) *
            (((J : ℝ) + (F.ell : ℝ)) * (P.count : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hNsharp'
                (mul_nonneg hJell0 hP0)
        _ = 5 * (L x) ^ ((52 : ℝ) / 100) *
            ((J : ℝ) + (F.ell : ℝ)) * (P.count : ℝ) := by ring
        _ ≤ 5 * (L x) ^ ((52 : ℝ) / 100) *
            ((J : ℝ) + (F.ell : ℝ)) * (2 * F.C₀ * T x) := by
              apply mul_le_mul_of_nonneg_left hPcount
              positivity
        _ = _ := by ring
    have hY0 : 0 ≤ y := by dsimp [y]; positivity
    have hYone : 1 ≤ y := by
      dsimp [y]
      have hpow := Real.rpow_le_rpow_of_exponent_le hL
        (show (0 : ℝ) ≤ F.d by exact le_of_lt hF_d_pos)
      simpa using hpow
    have hExpY2 : 2 ≤ Real.exp y := by
      calc
        2 ≤ 1 + y := by linarith
        _ ≤ Real.exp y := by simpa [add_comm] using Real.add_one_le_exp y
    have hExp3Y4 : 4 ≤ Real.exp (3 * y) := by
      calc
        4 ≤ 1 + 3 * y := by nlinarith [hYone]
        _ ≤ Real.exp (3 * y) := by simpa [add_comm] using Real.add_one_le_exp (3 * y)
    have hKactive := activeModulusReal_le_exp_of_card n active Kactive y hY0 hActiveCard'
      (fun p hp => groupPrime_upper_of_admissible hP hL p)
    have hQpos : 0 < Q := by
      dsimp [Q, activeModulusReal]
      apply Finset.prod_pos
      intro p hp
      exact_mod_cast (groupPrime_prime p).pos
    have hQinv : 0 ≤ Q⁻¹ := inv_nonneg.mpr hQpos.le
    have hQ := hKactive
    have hmu0 : ∀ p ∈ U, 0 ≤ residueMissMean n q h p := by
      intro p hp
      exact (residueMissMean_bounds n q h hq p).1
    have hmuHalf : ∀ p ∈ U, residueMissMean n q h p ≤ 1 / 2 := by
      intro p hp
      exact residueMissMean_le_half_of_admissible hP hL hsmallMiss n le_rfl q h hq p
    have hmu : ∀ p ∈ U, 0 ≤ residueMissMean n q h p ∧
        residueMissMean n q h p ≤ 1 := by
      intro p hp
      exact ⟨hmu0 p hp, le_trans (hmuHalf p hp) (by norm_num)⟩
    have hmuSumAll := residueMissMean_sum_le hP n q h hq
    have hmuSumSubset : (∑ p ∈ U, residueMissMean n q h p) ≤
        (∑ p : P.GroupPrime, residueMissMean n q h p) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ
        (by intro p hp hnot; exact (residueMissMean_bounds n q h hq p).1)
    have hn1 : 1 ≤ n := by
      exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith [hnTwo])
    have hNplusNat : n + 1 ≤ 2 * n := by omega
    have hNplusCast : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hNplusNat
    have hPcount := group_count_le_two_C0_mul_T hP
    have hmuSum : (∑ p ∈ U, residueMissMean n q h p) ≤ lambdaTot := by
      calc
        (∑ p ∈ U, residueMissMean n q h p) ≤
            (∑ p : P.GroupPrime, residueMissMean n q h p) := hmuSumSubset
        _ ≤ ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) * F.vMax := hmuSumAll
        _ ≤ 2 * (n : ℝ) * (2 * F.C₀ * T x) * F.vMax := by
          have hNP : ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) ≤
              2 * (n : ℝ) * (2 * F.C₀ * T x) := by
            calc
              _ ≤ 2 * (n : ℝ) * (P.count : ℝ) :=
                mul_le_mul_of_nonneg_right hNplusCast (by positivity)
              _ ≤ 2 * (n : ℝ) * (2 * F.C₀ * T x) :=
                mul_le_mul_of_nonneg_left hPcount (by positivity)
          exact mul_le_mul_of_nonneg_right hNP (F.vMax_pos.le)
        _ = lambdaTot := by dsimp [lambdaTot, cLambda, NT]; ring
    have hprodLower := inactiveMissProduct_lower n q h active hmu0 hmuHalf
    have hNplusExp : ((N x + 1 : ℕ) : ℝ) ≤ 5 * L x := by
      exact N_add_one_le_five_L hL
    have hTcount : (P.count : ℝ) ≤ 2 * F.C₀ * L x := by
      calc
        (P.count : ℝ) ≤ 2 * F.C₀ * T x := hPcount
        _ ≤ 2 * F.C₀ * L x :=
          mul_le_mul_of_nonneg_left hTleL (by positivity [F.C₀_pos])
    have hPcountExp : 3 * (P.count : ℝ) ≤ 6 * F.C₀ * L x := by
      calc
        3 * (P.count : ℝ) ≤ 3 * (2 * F.C₀ * L x) :=
          mul_le_mul_of_nonneg_left hTcount (by norm_num)
        _ = 6 * F.C₀ * L x := by ring
    have hYPrimeExp : 6 * F.C₀ * L x ≤ Real.exp y := by simpa [y] using hPrimeExp
    have hprimeFactor : 3 * (P.count : ℝ) ≤ Real.exp y := hPcountExp.trans hYPrimeExp
    have hSigmaSubset : (∑ p ∈ U, (p.val : ℝ)) ≤
        (∑ p : P.GroupPrime, (p.val : ℝ)) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ
        (by intro p hp hnot; positivity)
    have hSigma : (∑ p ∈ U, (p.val : ℝ)) ≤ Real.exp (3 * y) := by
      calc
        (∑ p ∈ U, (p.val : ℝ)) ≤ (∑ p : P.GroupPrime, (p.val : ℝ)) := hSigmaSubset
        _ = (∑ p ∈ P.allPrimes, (p : ℝ)) := groupPrime_sum_eq_allPrimes (fun p => (p : ℝ))
        _ ≤ 3 * (P.count : ℝ) * Real.exp (2 * y) := by
          simpa [y] using allPrimes_sum_le_exp_bound hP hL
        _ ≤ Real.exp y * Real.exp (2 * y) :=
          mul_le_mul_of_nonneg_right hprimeFactor (Real.exp_pos _).le
        _ = Real.exp (3 * y) := by rw [← Real.exp_add]; congr 1; ring
    have hSigmaExp := hSigma
    have hNpow52 : (n : ℝ) ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by linarith [hNsharp]
    have hNTplus2 : (n : ℝ) * T x ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x :=
      mul_le_mul_of_nonneg_right hNpow52 (by positivity)
    have hNTcoarse : (n : ℝ) * T x ≤ 5 * (L x) ^ 2 := by
      calc
        (n : ℝ) * T x ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := hNTplus2
        _ ≤ 5 * L x * L x := by gcongr
        _ = 5 * (L x) ^ 2 := by rw [pow_two]; ring
    have hTtwo : (L x) ^ ((52 : ℝ) / 100) * T x ≥ 1 := by
      have hTge1 : 1 ≤ T x := by linarith
      calc
        1 = (1 : ℝ) * 1 := by ring
        _ ≤ (L x) ^ ((52 : ℝ) / 100) * T x :=
          mul_le_mul hpow52_one hTge1 (by norm_num) (by linarith)
    have hceilArg : 0 ≤ Ktr * NT := by positivity
    have hceilLower : Ktr * NT ≤ (Nat.ceil (Ktr * NT) : ℝ) := by exact_mod_cast Nat.le_ceil (Ktr * NT)
    have hceilUpper : (Nat.ceil (Ktr * NT) : ℝ) < Ktr * NT + 1 :=
      Nat.ceil_lt_add_one hceilArg
    have hHeven : H % 2 = 0 := by simp [H]
    have hHdegLower : 2 * Ktr * NT ≤ ((H + 1 : ℕ) : ℝ) := by
      dsimp [H]
      push_cast
      have h2ceil : 2 * (Ktr * NT) ≤ 2 * (Nat.ceil (Ktr * NT) : ℝ) :=
        mul_le_mul_of_nonneg_left hceilLower (by norm_num)
      calc
        2 * Ktr * NT = 2 * (Ktr * NT) := by ring
        _ ≤ 2 * (Nat.ceil (Ktr * NT) : ℝ) := h2ceil
        _ ≤ 2 * (Nat.ceil (Ktr * NT) : ℝ) + 1 := by linarith
    have hHdegUpper : ((H + 1 : ℕ) : ℝ) ≤ (10 * Ktr + 3) *
        (L x) ^ ((52 : ℝ) / 100) * T x := by
      dsimp [H]
      push_cast
      let B : ℝ := (L x) ^ ((52 : ℝ) / 100) * T x
      have hB : 1 ≤ B := by simpa [B] using hTtwo
      have hceilUpper' : (Nat.ceil (Ktr * NT) : ℝ) ≤ Ktr * NT + 1 := hceilUpper.le
      have hceilBound : 2 * (Nat.ceil (Ktr * NT) : ℝ) + 1 ≤
          2 * Ktr * NT + 3 := by
        have htwice := mul_le_mul_of_nonneg_left hceilUpper' (by norm_num : 0 ≤ (2 : ℝ))
        nlinarith only [htwice]
      have hNTplusB : NT ≤ 5 * B := by
        calc
          NT = (n : ℝ) * T x := by rfl
          _ ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := hNTplus2
          _ = 5 * B := by dsimp [B]; ring
      have hNTBound : 2 * Ktr * NT ≤ 10 * Ktr * B := by
        calc
          2 * Ktr * NT ≤ 2 * Ktr * (5 * B) :=
            mul_le_mul_of_nonneg_left hNTplusB (by positivity)
          _ = 10 * Ktr * B := by ring
      calc
        2 * (Nat.ceil (Ktr * NT) : ℝ) + 1 ≤ 2 * Ktr * NT + 3 := hceilBound
        _ ≤ 10 * Ktr * B + 3 := by
          simpa [add_comm] using (add_le_add_right hNTBound 3)
        _ ≤ (10 * Ktr + 3) * B := by
          calc
            10 * Ktr * B + 3 = 10 * Ktr * B + 3 * 1 := by ring
            _ ≤ 10 * Ktr * B + 3 * B := by
              simpa [add_comm] using
                (add_le_add_left
                  (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 3))
                  (10 * Ktr * B))
            _ = (10 * Ktr + 3) * B := by ring
        _ = (10 * Ktr + 3) * (L x) ^ ((52 : ℝ) / 100) * T x := by
          dsimp [B]
          ring
    have hHplus2coarse : ((H + 2 : ℕ) : ℝ) ≤
        (10 * Ktr + 4) * (L x) ^ 2 := by
      dsimp [H]
      push_cast
      have hceilUpper' : (Nat.ceil (Ktr * NT) : ℝ) ≤ Ktr * NT + 1 := hceilUpper.le
      have hceilBound : 2 * (Nat.ceil (Ktr * NT) : ℝ) + 2 ≤ 2 * Ktr * NT + 4 := by
        have htwice := mul_le_mul_of_nonneg_left hceilUpper' (by norm_num : 0 ≤ (2 : ℝ))
        nlinarith only [htwice]
      have hLsq : 1 ≤ (L x) ^ 2 := by
        exact one_le_pow₀ hL
      have hNTbound' : 2 * Ktr * NT ≤ 10 * Ktr * (L x) ^ 2 := by
        calc
          2 * Ktr * NT ≤ 2 * Ktr * (5 * (L x) ^ 2) :=
            mul_le_mul_of_nonneg_left hNTcoarse (by positivity)
          _ = 10 * Ktr * (L x) ^ 2 := by ring
      calc
        2 * (Nat.ceil (Ktr * NT) : ℝ) + 2 ≤ 2 * Ktr * NT + 4 := hceilBound
        _ ≤ 10 * Ktr * (L x) ^ 2 + 4 := by
          simpa [add_comm] using (add_le_add_right hNTbound' 4)
        _ ≤ (10 * Ktr + 4) * (L x) ^ 2 := by
          calc
            10 * Ktr * (L x) ^ 2 + 4 =
                10 * Ktr * (L x) ^ 2 + 4 * 1 := by ring
            _ ≤ 10 * Ktr * (L x) ^ 2 + 4 * (L x) ^ 2 := by gcongr
            _ = (10 * Ktr + 4) * (L x) ^ 2 := by ring
    have hHplus2Exp : ((H + 2 : ℕ) : ℝ) ≤ Real.exp y := by
      exact le_trans hHplus2coarse (by simpa [y, Real.rpow_natCast] using hDegreeExp)
    have hTpow52ge : 1 ≤ (L x) ^ ((52 : ℝ) / 100) * T x := hTtwo
    have hHdegreeLinear : ((H + 1 : ℕ) : ℝ) ≤
        (10 * Ktr + 3) * (L x) ^ ((52 : ℝ) / 100) * T x := hHdegUpper
    have hHplus2LinearCoarse : ((H + 2 : ℕ) : ℝ) ≤
        (10 * Ktr + 4) * (L x) ^ 2 := hHplus2coarse
    have hHplus2exp : ((H + 2 : ℕ) : ℝ) ≤ Real.exp y := hHplus2Exp
    have hNScale : NT ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := hNTplus2
    have hNScaleCoarse : NT ≤ 5 * (L x) ^ 2 := hNTcoarse
    have hNTpositive : 0 < NT := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hNT4
    have hKtrFactor : 0 < 2 * Ktr * NT :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hKtr) hNTpositive
    have htailDegreePos : 0 < ((H + 1 : ℕ) : ℝ) := by
      exact lt_of_lt_of_le hKtrFactor hHdegLower
    have htailRatio :
        Real.exp 1 * lambdaTot / ((H + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hnum0 : 0 ≤ A + 2 * cLambda + 1 := add_nonneg (add_nonneg hA.le
          (mul_nonneg (show (0 : ℝ) ≤ 2 from by norm_num) hcLambda.le))
          (show (0 : ℝ) ≤ 1 from by norm_num)
      have hfrac0 : 0 ≤ (A + 2 * cLambda + 1) / Real.log 2 :=
        div_nonneg hnum0 hlog2.le
      have hrest0 : 0 ≤ (A + 2 * cLambda + 1) / Real.log 2 + 1 := add_nonneg hfrac0 (show (0 : ℝ) ≤ 1 from by norm_num)
      have hKfirst : Real.exp 1 * cLambda ≤ Ktr := by
        dsimp [Ktr]
        calc
          Real.exp 1 * cLambda ≤ Real.exp 1 * cLambda +
              ((A + 2 * cLambda + 1) / Real.log 2 + 1) := le_add_of_nonneg_right hrest0
          _ = Real.exp 1 * cLambda + (A + 2 * cLambda + 1) / Real.log 2 + 1 := by ring
      have hKnum : Real.exp 1 * cLambda * NT ≤ Ktr * NT :=
        mul_le_mul_of_nonneg_right hKfirst hNT0
      calc
        Real.exp 1 * lambdaTot / ((H + 1 : ℕ) : ℝ) =
            (Real.exp 1 * cLambda * NT) / ((H + 1 : ℕ) : ℝ) := by
              dsimp [lambdaTot]
              ring
        _ ≤ (Ktr * NT) / ((H + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hKnum htailDegreePos.le
        _ ≤ 1 / 2 := (div_le_iff₀ htailDegreePos).2 (by
          nlinarith only [hHdegLower])
    have htailSmall := factorial_tail_small_of_linear_degree hLambda0
      (H + 1) (Nat.succ_pos H) htailRatio
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKlog : A + 2 * cLambda + 1 ≤ Ktr * Real.log 2 := by
      have hcancel := div_mul_cancel₀ (A + 2 * cLambda + 1) hlog2pos.ne'
      have hlogTerm : 0 ≤ (Real.exp 1 * cLambda + 1) * Real.log 2 :=
        mul_nonneg
          (add_nonneg (mul_nonneg (Real.exp_pos 1).le hcLambda.le)
            (show (0 : ℝ) ≤ 1 from by norm_num)) hlog2pos.le
      dsimp [Ktr]
      nlinarith only [hcancel, hlogTerm]
    have hntlog :
        (A + 2 * cLambda + 1) * NT ≤ ((H + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hcoef : A + 2 * cLambda + 1 ≤ 2 * Ktr * Real.log 2 := by
        nlinarith only [hKlog, mul_nonneg hKtr.le hlog2pos.le]
      have hcoefNT := mul_le_mul_of_nonneg_right hcoef hNT0
      have hdegreeLog := mul_le_mul_of_nonneg_right hHdegLower hlog2pos.le
      nlinarith only [hcoefNT, hdegreeLog]
    have htailExp :
        lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) ≤
          Real.exp (-A * NT - 2 * lambdaTot - 4) := by
      have hrate : Real.exp (-((H + 1 : ℕ) : ℝ) * Real.log 2) ≤
          Real.exp (-(A + 2 * cLambda + 1) * NT) :=
        Real.exp_le_exp.mpr (by nlinarith only [hntlog])
      have hrate2 : Real.exp (-(A + 2 * cLambda + 1) * NT) ≤
          Real.exp (-A * NT - 2 * lambdaTot - 4) := by
        apply Real.exp_le_exp.mpr
        dsimp [lambdaTot, cLambda]
        nlinarith only [hNT4]
      calc
        lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (H + 1) := htailSmall
        _ = Real.exp (-((H + 1 : ℕ) : ℝ) * Real.log 2) := one_half_pow_eq_exp (H + 1)
        _ ≤ Real.exp (-(A + 2 * cLambda + 1) * NT) := hrate
        _ ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := hrate2
    have hSigmaU : (∑ p ∈ U, (p.val : ℝ)) ≤ Real.exp (3 * y) := by
      have hUle : (∑ p ∈ U, (p.val : ℝ)) ≤
          (∑ p : P.GroupPrime, (p.val : ℝ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ
          (by intro p hp hnot; positivity)
      calc
        (∑ p ∈ U, (p.val : ℝ)) ≤ (∑ p : P.GroupPrime, (p.val : ℝ)) := hUle
        _ = (∑ p ∈ P.allPrimes, (p : ℝ)) := groupPrime_sum_eq_allPrimes (fun p => (p : ℝ))
        _ ≤ 3 * (P.count : ℝ) * Real.exp (2 * y) := by
          simpa [y] using allPrimes_sum_le_exp_bound hP hL
        _ ≤ Real.exp y * Real.exp (2 * y) :=
          mul_le_mul_of_nonneg_right hprimeFactor (Real.exp_pos _).le
        _ = Real.exp (3 * y) := by rw [← Real.exp_add]; congr 1; ring
    have hSym := elementarySymmetric_two_range_sum_bound U y hY0 H hSigmaU
    have hSym0 : 0 ≤
        (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) +
          ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k := by
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro k hk
        exact elementarySymmetric_nonneg (fun p : P.GroupPrime => (p.val : ℝ)) U k
          (fun p hp => by positivity)
      · apply Finset.sum_nonneg
        intro k hk
        exact elementarySymmetric_nonneg (fun p : P.GroupPrime => (p.val : ℝ)) U k
          (fun p hp => by positivity)
    have hHfactor : 2 * ((H + 2 : ℕ) : ℝ) ≤ Real.exp (2 * y) := by
      calc
        2 * ((H + 2 : ℕ) : ℝ) ≤ 2 * Real.exp y :=
          mul_le_mul_of_nonneg_left hHplus2exp (by norm_num)
        _ ≤ Real.exp y * Real.exp y :=
          mul_le_mul_of_nonneg_right hExpY2 (Real.exp_pos _).le
        _ = Real.exp (2 * y) := by rw [← Real.exp_add]; congr 1; ring
    have hSymExp :
        (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) +
          ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k ≤
        Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
      calc
        _ ≤ 2 * ((H + 2 : ℕ) : ℝ) *
            Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) := by
              simpa [Nat.cast_add] using hSym
        _ ≤ Real.exp (2 * y) *
            Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) :=
              mul_le_mul_of_nonneg_right hHfactor (Real.exp_pos _).le
        _ = Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
              rw [← Real.exp_add]
              congr 1; ring
    have hXtwo : 2 ≤ X := le_trans hxPow hXlo
    have hInvLen := dyad_card_inv_le_exp_of_scale hxpos hXlo hXtwo
    have hM0 : 0 ≤ ((dyad X).card : ℝ)⁻¹ := by positivity
    have hQM : Q * (((dyad X).card : ℝ)⁻¹) ≤
        Real.exp ((Kactive : ℝ) * y) *
          (2 * Real.exp (-gamma * L x)) := by
      calc
        Q * ((dyad X).card : ℝ)⁻¹ ≤
            Real.exp ((Kactive : ℝ) * y) * ((dyad X).card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hQ hM0
        _ ≤ Real.exp ((Kactive : ℝ) * y) * (2 * Real.exp (-gamma * L x)) :=
          mul_le_mul_of_nonneg_left hInvLen (Real.exp_pos _).le
    let Dval : ℝ := ((Kactive : ℝ) + 3 * ((H + 1 : ℕ) : ℝ) + 3) * y
    have hCRTscaled :
        Q * (((dyad X).card : ℝ)⁻¹ *
          ((∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) +
            ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k)) ≤
          Real.exp (-gamma * L x + Dval) := by
      calc
        _ = (Q * ((dyad X).card : ℝ)⁻¹) *
            ((∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) +
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k) := by ring
        _ ≤ (Real.exp ((Kactive : ℝ) * y) *
            (2 * Real.exp (-gamma * L x))) *
            ((∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) +
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k) :=
            mul_le_mul_of_nonneg_right hQM hSym0
        _ ≤ (Real.exp ((Kactive : ℝ) * y) *
            (2 * Real.exp (-gamma * L x))) *
            Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) :=
            mul_le_mul_of_nonneg_left hSymExp (by positivity)
        _ ≤ (Real.exp ((Kactive : ℝ) * y) *
            (Real.exp y * Real.exp (-gamma * L x))) *
            Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hExpY2 (Real.exp_pos _).le)
                (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (-gamma * L x + Dval) := by
            calc
              _ = (Real.exp ((Kactive : ℝ) * y) * Real.exp y) *
                  (Real.exp (-gamma * L x) *
                    Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y)) := by ring
              _ = Real.exp ((Kactive : ℝ) * y + y) *
                  Real.exp (-gamma * L x + (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y)) := by
                    rw [← Real.exp_add, ← Real.exp_add]
              _ = Real.exp (-gamma * L x + Dval) := by
                    rw [← Real.exp_add]
                    congr 1
                    dsimp [Dval]
                    push_cast
                    ring
    have hDcoef : ((Kactive : ℝ) + 3 * ((H + 1 : ℕ) : ℝ) + 3) ≤
        cCRT * (L x) ^ ((52 : ℝ) / 100) * T x := by
      have hbase : 1 ≤ (L x) ^ ((52 : ℝ) / 100) * T x := hTtwo
      calc
        _ ≤ cActive * (L x) ^ ((52 : ℝ) / 100) * T x +
            3 * ((10 * Ktr + 3) * (L x) ^ ((52 : ℝ) / 100) * T x) + 3 := by
              nlinarith only [hKactiveCast, hHdegreeLinear]
        _ ≤ cCRT * (L x) ^ ((52 : ℝ) / 100) * T x := by
              dsimp [cCRT]
              nlinarith only [hbase]
    have hDpow : (L x) ^ ((52 : ℝ) / 100) * (L x) ^ F.d / L x =
        ((L x) ^ delta)⁻¹ := by
      simpa [delta] using
        (L_rpow_052_mul_rpow_div_eq_inv (x := x) (d := F.d) hL)
    have hDupper : Dval / L x ≤ cCRT * (T x / (L x) ^ delta) := by
      calc
        Dval / L x ≤
            (cCRT * (L x) ^ ((52 : ℝ) / 100) * T x * y) / L x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDcoef hY0) (by linarith)
        _ = cCRT * (T x / (L x) ^ delta) := by
            rw [show y = (L x) ^ F.d by rfl]
            calc
              _ = cCRT * T x *
                  ((L x) ^ ((52 : ℝ) / 100) * (L x) ^ F.d / L x) := by ring
              _ = cCRT * (T x / (L x) ^ delta) := by rw [hDpow]; ring
    have hDsmall : Dval / L x < gamma / 4 := by
      calc
        Dval / L x ≤ cCRT * (T x / (L x) ^ delta) := hDupper
        _ < cCRT * (gamma / (4 * cCRT)) :=
          mul_lt_mul_of_pos_left hCRTsmall hcCRT
        _ = gamma / 4 := by field_simp [hcCRT.ne']
    have hDle : Dval ≤ (gamma / 4) * L x := by
      have h := (div_lt_iff₀ (by linarith : 0 < L x)).mp hDsmall
      exact le_of_lt h
    have hscaleUpper : NT ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := hNTplus2
    have hScaleCoef : A * NT + 2 * lambdaTot + 4 ≤ cScale *
        (L x) ^ ((52 : ℝ) / 100) * T x := by
      have hbase : 1 ≤ (L x) ^ ((52 : ℝ) / 100) * T x := hTtwo
      dsimp [lambdaTot, cLambda, cScale]
      calc
        _ ≤ 5 * (A + 2 * (4 * F.C₀ * F.vMax)) *
            (L x) ^ ((52 : ℝ) / 100) * T x + 4 := by
              have h := mul_le_mul_of_nonneg_left hscaleUpper
                (by positivity : 0 ≤ A + 2 * (4 * F.C₀ * F.vMax))
              nlinarith only [h]
        _ ≤ (5 * (A + 2 * (4 * F.C₀ * F.vMax)) + 4) *
            (L x) ^ ((52 : ℝ) / 100) * T x := by nlinarith only [hbase]
    have hpowRatio : ((L x) ^ ((52 : ℝ) / 100) * T x) / L x =
        T x / (L x) ^ ((48 : ℝ) / 100) := by
      have hpow := L_rpow_052_mul_rpow_div_eq_inv (x := x) (d := 0) hL
      have hpow' : (L x) ^ ((52 : ℝ) / 100) / L x =
          ((L x) ^ ((48 : ℝ) / 100))⁻¹ := by simpa using hpow
      calc
        ((L x) ^ ((52 : ℝ) / 100) * T x) / L x =
            T x * ((L x) ^ ((52 : ℝ) / 100) / L x) := by ring
        _ = T x * ((L x) ^ ((48 : ℝ) / 100))⁻¹ := by rw [hpow']
        _ = T x / (L x) ^ ((48 : ℝ) / 100) := by ring
    have hScaleOver : (A * NT + 2 * lambdaTot + 4) / L x ≤
        cScale * (T x / (L x) ^ ((48 : ℝ) / 100)) := by
      calc
        _ ≤ (cScale * (L x) ^ ((52 : ℝ) / 100) * T x) / L x :=
          div_le_div_of_nonneg_right hScaleCoef (by positivity)
        _ = cScale * (((L x) ^ ((52 : ℝ) / 100) * T x) / L x) := by ring
        _ = _ := by rw [hpowRatio]
    have hScaleSmall : (A * NT + 2 * lambdaTot + 4) / L x < gamma / 4 := by
      calc
        _ ≤ cScale * (T x / (L x) ^ ((48 : ℝ) / 100)) := hScaleOver
        _ < cScale * (gamma / (4 * cScale)) :=
          mul_lt_mul_of_pos_left hScalesmall hcScale
        _ = gamma / 4 := by field_simp [hcScale.ne']
    have hScaleLe : A * NT + 2 * lambdaTot + 4 ≤ (gamma / 4) * L x := by
      have h := (div_lt_iff₀ (by linarith : 0 < L x)).mp hScaleSmall
      exact le_of_lt h
    have hCRTtarget : -gamma * L x + Dval ≤ -A * NT - 2 * lambdaTot - 4 := by
      have hγL0 : 0 ≤ gamma * L x := mul_nonneg hgamma.le (by linarith [hL])
      nlinarith only [hDle, hScaleLe, hγL0]
    have hCRTexp : Real.exp (-gamma * L x + Dval) ≤
        Real.exp (-A * NT - 2 * lambdaTot - 4) :=
      Real.exp_le_exp.mpr hCRTtarget
    let sumLow : ℝ :=
      ∑ k ∈ Finset.range (H + 1),
        elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k
    let sumHigh : ℝ :=
      ∑ k ∈ Finset.range (H + 2),
        elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k
    let errCRT : ℝ := ((dyad X).card : ℝ)⁻¹ * sumLow +
      ((dyad X).card : ℝ)⁻¹ * sumHigh
    let tail : ℝ := lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)
    let missProd : ℝ := ∏ p ∈ U, (1 - residueMissMean n q h p)
    have hprodBase := inactiveMissProduct_lower n q h active hmu0 hmuHalf
    have hprod : Real.exp (-2 * lambdaTot) ≤ missProd := by
      calc
        Real.exp (-2 * lambdaTot) ≤
            Real.exp (-2 * ∑ p ∈ U, residueMissMean n q h p) := by
              apply Real.exp_le_exp.mpr
              nlinarith only [hmuSum]
        _ ≤ missProd := by simpa [missProd] using hprodBase
    have hCRT : Q * errCRT ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := by
      calc
        Q * errCRT = Q * (((dyad X).card : ℝ)⁻¹ * (sumLow + sumHigh)) := by
          dsimp [errCRT]
          ring
        _ ≤ Real.exp (-gamma * L x + Dval) := by
          simpa [sumLow, sumHigh] using hCRTscaled
        _ ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := hCRTexp
    have hTail : tail ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := by
      simpa [tail] using htailExp
    have hbudget := scaled_errors_to_relative_budget
      (A := A) (S := NT) (lambdaTot := lambdaTot) (Q := Q)
      (errCRT := errCRT) (tail := tail) (prod := missProd)
      hQpos hprod hCRT hTail
    have herrorBudget :
        ((dyad X).card : ℝ)⁻¹ * sumLow +
          ((dyad X).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * tail ≤
        Real.exp (-A * NT) * Q⁻¹ * missProd := by
      calc
        _ = errCRT + Q⁻¹ * tail := by dsimp [errCRT]
        _ ≤ Real.exp (-A * NT) * (Q⁻¹ * missProd) := hbudget
        _ = Real.exp (-A * NT) * Q⁻¹ * missProd := by ring
    have hXceiltwo : X ≤ 2 * X := by linarith [hXlo]
    let lo : ℤ := ⌈X⌉
    let hi : ℤ := ⌈2 * X⌉
    have hlohi : lo ≤ hi := by
      dsimp [lo, hi]
      exact Int.ceil_le_ceil hXceiltwo
    have hcardDyad : 0 < (dyad X).card := by
      have hcardReal : (0 : ℝ) < ((dyad X).card : ℝ) := by
        have hcardLower := dyad_card_real_lower_of_two_le hXtwo
        linarith [hcardLower]
      exact_mod_cast hcardReal
    have hcard : 0 < (Finset.Ico lo hi).card := by
      simpa [lo, hi, dyad] using hcardDyad
    have hExpAssoc : Real.exp (-A * NT) = Real.exp (-A * (N x : ℝ) * T x) := by
      congr 1
      dsimp [NT, n]
      ring
    have heps : 0 ≤ Real.exp (-A * NT) := (Real.exp_pos _).le
    have hbudgetFinal :
        ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumLow +
          ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * tail ≤
        Real.exp (-A * NT) * Q⁻¹ * missProd := by
      simpa [lo, hi, dyad] using herrorBudget
    have hepsTarget : 0 ≤ Real.exp (-A * (N x : ℝ) * T x) := (Real.exp_pos _).le
    have hbudgetTarget :
        ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumLow +
          ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * tail ≤
        Real.exp (-A * (N x : ℝ) * T x) * Q⁻¹ * missProd := by
      rw [← hExpAssoc]
      simpa [lo, hi, dyad] using herrorBudget
    exact uniform_residue_replacement_of_error_budget
      (P := P) n q h hq active hmu lambdaTot hLambda0 hmuSum
      lo hi hlohi hcard H hHeven (Real.exp (-A * (N x : ℝ) * T x))
      hbudgetTarget
example : Erdos821.Blueprint.Graph.uniform_residue_replacement_statement :=
  @Erdos821.P3Core.uniform_residue_replacement_proof
end Erdos821.P3Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Topology
open Filter
open scoped Classical
namespace Erdos821.P3Core
open Erdos821.Blueprint.Graph
lemma omegaGroup_ge_of_physical {P: PrimeGroups} {M: ℕ} (n: ℤ)
    (a : P.Labels M) (ha : P.physical M n a) (g : P.Group) :
    M ≤ P.omegaGroup g n := by
  classical
  let S : Finset ℕ := Finset.univ.image fun i : Fin M => (a g i).val
  have hsub : S ⊆ (P.primes g).filter (fun p => (p : ℤ) ∣ n) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨(a g i).property, (ha g).2 i⟩
  have hinj : Function.Injective fun i : Fin M => (a g i).val := by
    intro i j hij
    exact (ha g).1 (Subtype.ext hij)
  have hcard : S.card = M := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  calc
    M = S.card := hcard.symm
    _ ≤ ((P.primes g).filter (fun p : ℕ => (p : ℤ) ∣ n)).card :=
      Finset.card_le_card hsub
    _ = P.omegaGroup g n := by rfl
lemma omega_ge_card_mul_of_physical {P: PrimeGroups} {M: ℕ} (n: ℤ)
    (a : P.Labels M) (ha : P.physical M n a) :
    M * P.count ≤ P.omega n := by
  classical
  calc
    M * P.count = ∑ _g : P.Group, M := by simp [Nat.mul_comm]
    _ ≤ ∑ g : P.Group, P.omegaGroup g n :=
      Finset.sum_le_sum fun g hg => omegaGroup_ge_of_physical n a ha g
    _ = P.omega n := rfl
lemma damping_le_one_of_physical {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (n : ℤ) (a : P.Labels (J + F.ell))
    (ha : P.physical (J + F.ell) n a) : A.damping n ≤ 1 := by
  have homega : ((J + F.ell) * P.count : ℝ) ≤ (P.omega n : ℝ) := by
    exact_mod_cast omega_ge_card_mul_of_physical n a ha
  have he : 0 ≤ ((P.omega n : ℝ) - (J + F.ell) * P.count) / 2 := by
    linarith
  change F.q ^ (((P.omega n : ℝ) - (J + F.ell) * P.count) / 2) ≤ 1
  exact Real.rpow_le_one F.q_pos.le F.q_lt.le he
lemma V_pos_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (g : P.Group) : 0 < P.V g := by
  rcases hP with ⟨_, _, _, _, hV, _⟩
  exact lt_of_lt_of_le F.vMin_pos (hV g).1
lemma V_lower_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (g : P.Group) : F.vMin ≤ P.V g := by
  rcases hP with ⟨_, _, _, _, hV, _⟩
  exact (hV g).1
lemma mu_pos_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    (hP : P.Admissible F x) (g : P.Group) (p : P.Prime g) : 0 < P.mu g p := by
  have hp : 0 < (p.val : ℝ) := by
    exact_mod_cast (P.prime g p.val p.property).pos
  simp only [PrimeGroups.mu]
  exact inv_pos.mpr (mul_pos (V_pos_of_admissible hP g) hp)
lemma auxMass_pos_of_admissible {F: FixedData} {P: PrimeGroups} {x: ℝ}
    {J m : ℕ} (ν : Pattern P J F.ell m) (u : P.Aux J)
    (hP : P.Admissible F x) : 0 < ν.auxMass u := by
  classical
  dsimp [Pattern.auxMass]
  apply Finset.prod_pos
  intro g hg
  apply Finset.prod_pos
  intro i hi
  exact mu_pos_of_admissible hP g (u g i)
lemma physicalTargetMass_pos_of_admissible {P: PrimeGroups}
    {J ell m : ℕ} (ν : Pattern P J ell m) (hP : ∀ g : P.Group, 0 < P.V g) :
    0 < ν.physicalTargetMass := by
  classical
  dsimp [Pattern.physicalTargetMass]
  apply Finset.prod_pos
  intro g hg
  exact zpow_pos (hP g) _
lemma damping_pos {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℤ) : 0 < A.damping n :=
  Real.rpow_pos_of_pos F.q_pos _
lemma damping_eq_group_product_of_physical {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (n : ℤ) (a : P.Labels (J + F.ell))
    (ha : P.physical (J + F.ell) n a) :
    A.damping n = ∏ g : P.Group,
      F.q ^ (((P.omegaGroup g n - (J + F.ell) : ℕ) : ℝ) / 2) := by
  have hM : ∀ g : P.Group, J + F.ell ≤ P.omegaGroup g n :=
    fun g => omegaGroup_ge_of_physical n a ha g
  have hOmega : (P.omega n : ℝ) = ∑ g : P.Group, (P.omegaGroup g n : ℝ) := by
    rw [PrimeGroups.omega, Nat.cast_sum]
  have hMsum : ((J + F.ell : ℕ) : ℝ) * (P.count : ℝ) =
      ∑ _g : P.Group, ((J + F.ell : ℕ) : ℝ) := by
    simp [Nat.cast_add, mul_comm]
    ring
  have hexp :
      ((P.omega n : ℝ) - ((J + F.ell) * P.count : ℝ)) / 2 =
        ∑ g : P.Group, ((P.omegaGroup g n : ℝ) - (J + F.ell : ℝ)) / 2 := by
    rw [hOmega]
    have hMsum' : ((J : ℝ) + (F.ell : ℝ)) * (P.count : ℝ) =
        ∑ _g : P.Group, ((J : ℝ) + (F.ell : ℝ)) := by
      simpa only [Nat.cast_add] using hMsum
    rw [hMsum', ← Finset.sum_sub_distrib, ← Finset.sum_div]
  change F.q ^ (((P.omega n : ℝ) - (J + F.ell) * P.count) / 2) = _
  rw [hexp, Real.rpow_sum_of_pos F.q_pos]
  apply Finset.prod_congr rfl
  intro g hg
  rw [Nat.cast_sub (hM g)]
  simp [Nat.cast_add]
lemma shifted_polynomial_geometric_bound (q: ℝ) (hq: 0 < q) (hq' : q < 1)
    (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ,
      ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ C := by
  let r : ℝ := Real.sqrt q
  have hr0 : 0 ≤ r := Real.sqrt_nonneg q
  have hr1 : r < 1 := by
    dsimp [r]
    have hs := Real.sq_sqrt hq.le
    nlinarith
  have hqpow (z : ℕ) : q ^ ((z : ℝ) / 2) = r ^ z := by
    rw [Real.rpow_div_two_eq_sqrt (z : ℝ) hq.le]
    dsimp [r]
    exact Real.rpow_natCast (Real.sqrt q) z
  have hbase : Tendsto (fun z : ℕ => (z : ℝ) ^ K * r ^ z) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one K hr0 hr1
  let c : ℝ := ((K : ℝ) + 1) ^ K
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hscaled : Tendsto (fun z : ℕ => c * ((z : ℝ) ^ K * r ^ z)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hbase)
  have hev : ∀ᶠ z : ℕ in atTop, c * ((z : ℝ) ^ K * r ^ z) < 1 :=
    hscaled.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1 hev
  let Z₀ := max Z 1
  have hlate : ∀ z : ℕ, Z₀ ≤ z →
      ((z + K : ℕ) : ℝ) ^ K * r ^ z < 1 := by
    intro z hz
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (le_trans (le_max_right Z 1) hz)
    have hlin : (z : ℝ) + (K : ℝ) ≤ ((K : ℝ) + 1) * z := by
      nlinarith
    have hpoly : ((z + K : ℕ) : ℝ) ^ K ≤ c * (z : ℝ) ^ K := by
      calc
        ((z + K : ℕ) : ℝ) ^ K = ((z : ℝ) + (K : ℝ)) ^ K := by norm_cast
        _ ≤ (((K : ℝ) + 1) * z) ^ K :=
          pow_le_pow_left₀ (by positivity) hlin K
        _ = c * (z : ℝ) ^ K := by
          dsimp [c]
          rw [mul_pow]
    calc
      ((z + K : ℕ) : ℝ) ^ K * r ^ z ≤ c * ((z : ℝ) ^ K * r ^ z) := by
        calc
          ((z + K : ℕ) : ℝ) ^ K * r ^ z ≤ (c * (z : ℝ) ^ K) * r ^ z :=
            mul_le_mul_of_nonneg_right hpoly (pow_nonneg hr0 _)
          _ = c * ((z : ℝ) ^ K * r ^ z) := by ring
      _ < 1 := hZ z (le_trans (le_max_left Z 1) hz)
  let C : ℝ := (∑ z ∈ Finset.range Z₀, |((z + K : ℕ) : ℝ) ^ K * r ^ z|) + 1
  have hCpos : 0 < C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ z ∈ Finset.range Z₀,
        |((z + K : ℕ) : ℝ) ^ K * r ^ z| := Finset.sum_nonneg fun z hz => abs_nonneg _
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro z
  rw [hqpow z]
  by_cases hz : Z₀ ≤ z
  · have hnonneg : 0 ≤ ((z + K : ℕ) : ℝ) ^ K * r ^ z := by positivity
    have hlt := hlate z hz
    dsimp [C]
    have hsum : 0 ≤ ∑ n ∈ Finset.range Z₀,
        |((n + K : ℕ) : ℝ) ^ K * r ^ n| := Finset.sum_nonneg fun n hn => abs_nonneg _
    linarith
  · have hzlt : z < Z₀ := Nat.lt_of_not_ge hz
    have hnonneg : 0 ≤ ((z + K : ℕ) : ℝ) ^ K * r ^ z := by positivity
    have hsingle : |((z + K : ℕ) : ℝ) ^ K * r ^ z| ≤
        ∑ n ∈ Finset.range Z₀, |((n + K : ℕ) : ℝ) ^ K * r ^ n| := by
      exact Finset.single_le_sum (s := Finset.range Z₀)
        (f := fun n => |((n + K : ℕ) : ℝ) ^ K * r ^ n|)
        (fun n hn => abs_nonneg _) (Finset.mem_range.mpr hzlt)
    dsimp [C]
    calc
      ((z + K : ℕ) : ℝ) ^ K * r ^ z =
          |((z + K : ℕ) : ℝ) ^ K * r ^ z| := (abs_of_nonneg hnonneg).symm
      _ ≤ ∑ n ∈ Finset.range Z₀, |((n + K : ℕ) : ℝ) ^ K * r ^ n| := hsingle
      _ ≤ (∑ n ∈ Finset.range Z₀, |((n + K : ℕ) : ℝ) ^ K * r ^ n|) + 1 := by
        have hs : 0 ≤ ∑ n ∈ Finset.range Z₀,
            |((n + K : ℕ) : ℝ) ^ K * r ^ n| := Finset.sum_nonneg fun n hn => abs_nonneg _
        linarith
lemma negative_power_le_max_pow {vMin V: ℝ} (hv: 0 < vMin) (hV: vMin ≤ V)
    (t K : ℕ) (ht : t ≤ K) :
    V ^ (-(t : ℤ)) ≤ (max 1 vMin⁻¹) ^ K := by
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hInv : V⁻¹ ≤ vMin⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hv hV
  have hbase : V⁻¹ ≤ max 1 vMin⁻¹ := le_trans hInv (le_max_right _ _)
  have hbase0 : 0 ≤ V⁻¹ := inv_nonneg.mpr hVpos.le
  calc
    V ^ (-(t : ℤ)) = (V⁻¹) ^ t := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    _ ≤ (max 1 vMin⁻¹) ^ t := pow_le_pow_left₀ hbase0 hbase t
    _ ≤ (max 1 vMin⁻¹) ^ K := pow_le_pow_right₀ (le_max_left _ _) ht
lemma damped_polynomial_factor_bound (q vMin: ℝ) (hq: 0 < q) (hq' : q < 1)
    (hv : 0 < vMin) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z t : ℕ) (V : ℝ), t ≤ K → vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ C := by
  obtain ⟨Cq, hCq, hqbound⟩ := shifted_polynomial_geometric_bound q hq hq' K
  let Cv : ℝ := (max 1 vMin⁻¹) ^ K
  have hCv : 0 < Cv := by
    dsimp [Cv]
    exact pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨Cv * Cq, mul_pos hCv hCq, ?_⟩
  intro z t V ht hV
  have hVbound : V ^ (-(t : ℤ)) ≤ Cv := by
    simpa [Cv] using negative_power_le_max_pow hv hV t K ht
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hVnonneg : 0 ≤ V ^ (-(t : ℤ)) := (zpow_pos hVpos _).le
  have hpoly_nonneg : 0 ≤ ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) := by
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg hq.le _)
  have hpoly_bound : ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ Cq :=
    hqbound z
  calc
    V ^ (-(t : ℤ)) * ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) =
        V ^ (-(t : ℤ)) * (((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2)) := by ring
    _ ≤ Cv * Cq := mul_le_mul hVbound hpoly_bound hpoly_nonneg hCv.le
lemma sum_reciprocal_primes_subtype (P: PrimeGroups) (g: P.Group) :
    (∑ p : P.Prime g, (p.val : ℝ)⁻¹) = P.V g := by
  classical
  simpa only [PrimeGroups.Prime, PrimeGroups.V, Finset.univ_eq_attach] using
    (Finset.sum_attach (P.primes g) fun p : ℕ => (p : ℝ)⁻¹)
lemma sum_mu_eq_one (P: PrimeGroups) (g: P.Group) (hV: P.V g ≠ 0) :
    (∑ p : P.Prime g, P.mu g p) = 1 := by
  classical
  change (∑ p : P.Prime g, (P.V g * (p.val : ℝ))⁻¹) = 1
  calc
    (∑ p : P.Prime g, (P.V g * (p.val : ℝ))⁻¹) =
        (P.V g)⁻¹ * ∑ p : P.Prime g, (p.val : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp0 : (p.val : ℝ) ≠ 0 := by
        exact_mod_cast (P.prime g p.val p.property).ne_zero
      field_simp [hV, hp0]
    _ = (P.V g)⁻¹ * P.V g := by rw [sum_reciprocal_primes_subtype]
    _ = 1 := inv_mul_cancel₀ hV
lemma sum_auxiliary_mass_eq_one (P: PrimeGroups) (J: ℕ)
    (hV : ∀ g : P.Group, P.V g ≠ 0) :
    (∑ u : P.Aux J, ∏ g, ∏ i, P.mu g (u g i)) = 1 := by
  classical
  have hgroup (g : P.Group) :
      (∑ u : Fin J → P.Prime g, ∏ i, P.mu g (u i)) = 1 := by
    calc
      (∑ u : Fin J → P.Prime g, ∏ i, P.mu g (u i)) =
          (∑ p : P.Prime g, P.mu g p) ^ J := (Fintype.sum_pow _ _).symm
      _ = 1 := by rw [sum_mu_eq_one P g (hV g)]; simp
  change (∑ u : ∀ g : P.Group, Fin J → P.Prime g, ∏ g, ∏ i, P.mu g (u g i)) = 1
  rw [← Fintype.prod_sum
    (fun g : P.Group => fun u : Fin J → P.Prime g => ∏ i, P.mu g (u i))]
  calc
    ∏ g : P.Group, (∑ u : Fin J → P.Prime g, ∏ i, P.mu g (u i)) =
        ∏ _g : P.Group, (1 : ℝ) := by
          apply Finset.prod_congr rfl
          intro g hg
          exact hgroup g
    _ = 1 := by simp
lemma finset_sum_supported_at_position {α: Type*} [Fintype α]
    (S : Finset (ℤ × α)) (n₀ : ℤ) (f : ℤ × α → ℝ)
    (hlabels : ∀ a, (n₀, a) ∈ S)
    (hzero : ∀ z ∈ S, z.1 ≠ n₀ → f z = 0) :
    (∑ z ∈ S, f z) = ∑ a : α, f (n₀, a) := by
  classical
  let T : Finset (ℤ × α) := Finset.univ.image fun a : α => (n₀, a)
  have hTsub : T ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exact hlabels a
  have hzero' : ∀ z ∈ S, z ∉ T → f z = 0 := by
    intro z hzS hzT
    apply hzero z hzS
    intro hpos
    apply hzT
    apply Finset.mem_image.mpr
    exact ⟨z.2, Finset.mem_univ _, Prod.ext hpos.symm rfl⟩
  calc
    (∑ z ∈ S, f z) = ∑ z ∈ T, f z := (Finset.sum_subset hTsub hzero').symm
    _ = ∑ a ∈ Finset.univ, f (n₀, a) := by
      dsimp [T]
      exact Finset.sum_image (by
        intro a ha b hb hab
        exact (Prod.mk.inj hab).2)
    _ = ∑ a : α, f (n₀, a) := by simp
lemma patternMass_nonneg {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) : 0 ≤ A.patternMass := by
  classical
  unfold Model.patternMass
  apply Finset.sum_nonneg
  intro v hv
  apply Real.sSup_nonneg
  intro r hr
  rcases hr with ⟨z, rfl⟩
  exact norm_nonneg _
lemma norm_imaginaryPower (n: ℕ) (ζ: ℝ): ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp]
  have hre : (ζ * Real.log n * Complex.I).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add]
  rw [hre, Real.exp_zero]
def possiblePhysicalPositions {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℤ) : Finset ℤ :=
  Finset.univ.image fun w : Fin A.patternCount × (A.Labels × P.Aux J) =>
    n + A.k * ((A.pattern w.1).D w.2.1 w.2.2 : ℤ)
def possiblePhysicalTargets {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℤ) : Finset A.State :=
  (possiblePhysicalPositions A n).product Finset.univ
lemma physicalRaw_zero_outside_targets {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℤ) (a : A.Labels) (z' : A.State)
    (hz' : z' ∉ possiblePhysicalTargets A n) :
    A.physicalRaw true (n, a) z' = 0 := by
  classical
  have hpos (v : Fin A.patternCount) (u : P.Aux J) :
      z'.1 ≠ n + A.k * ((A.pattern v).D a u : ℤ) := by
    intro h
    apply hz'
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_image.mpr
      exact ⟨(v, (a, u)), Finset.mem_univ _, h.symm⟩
    · exact Finset.mem_univ _
  simp [Model.physicalRaw, hpos]
def labelsActEquiv {P: PrimeGroups} {M: ℕ} (π: P.Permutations M) :
    P.Labels M ≃ P.Labels M where
  toFun := P.act π
  invFun := P.act (fun g => (π g).symm)
  left_inv := by
    intro a
    funext g i
    simp [PrimeGroups.act]
  right_inv := by
    intro a
    funext g i
    simp [PrimeGroups.act]
lemma physical_act {P: PrimeGroups} {M: ℕ} (π: P.Permutations M)
    (n : ℤ) (a : P.Labels M) (ha : P.physical M n a) :
    P.physical M n (P.act π a) := by
  intro g
  refine ⟨?_, ?_⟩
  · intro i j hij
    have h : a g (π g i) = a g (π g j) := by simpa [PrimeGroups.act] using hij
    exact (π g).injective ((ha g).1 h)
  · intro i
    exact (ha g).2 (π g i)
lemma physical_act_iff {P: PrimeGroups} {M: ℕ} (π: P.Permutations M)
    (n : ℤ) (a : P.Labels M) :
    P.physical M n (P.act π a) ↔ P.physical M n a := by
  constructor
  · intro h
    have h' := physical_act (fun g => (π g).symm) n (P.act π a) h
    have hlabels : P.act (fun g => (π g).symm) (P.act π a) = a := by
      funext g i
      simp [PrimeGroups.act]
    simpa [hlabels] using h'
  · exact physical_act π n a
lemma sum_possibleTargets_act {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℤ) (π : P.Permutations (J + F.ell))
    (f : A.State → ℝ) :
    (∑ z' ∈ possiblePhysicalTargets A n, f (z'.1, P.act π z'.2)) =
      ∑ z' ∈ possiblePhysicalTargets A n, f z' := by
  classical
  change (∑ z' ∈ possiblePhysicalPositions A n ×ˢ Finset.univ,
      f (z'.1, P.act π z'.2)) =
    ∑ z' ∈ possiblePhysicalPositions A n ×ˢ Finset.univ, f z'
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n' hn'
  exact Equiv.sum_comp (labelsActEquiv π) (fun b => f (n', b))
lemma physicalKernel_zero_outside_targets {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℤ) (a : A.Labels) (z' : A.State)
    (hz' : z' ∉ possiblePhysicalTargets A n) :
    A.physicalKernel true (n, a) z' = 0 := by
  classical
  have hpos (π : P.Permutations (J + F.ell)) (v : Fin A.patternCount)
      (u : P.Aux J) :
      z'.1 ≠ n + A.k * ((A.pattern v).D (P.act π a) u : ℤ) := by
    intro h
    apply hz'
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨(v, (P.act π a, u)), Finset.mem_univ _, ?_⟩
      exact h.symm
    · exact Finset.mem_univ _
  simp [Model.physicalKernel, Model.physicalRaw, hpos]
lemma tsum_norm_finite_average {α ι: Type*} [Fintype ι]
    (S : Finset α) (c : ℂ) (K : ι → α → ℂ)
    (hsupp : ∀ i a, a ∉ S → K i a = 0) :
    (∑' a, ‖c * ∑ i, K i a‖) ≤
      ‖c‖ * ∑ i, ∑ a ∈ S, ‖K i a‖ := by
  classical
  rw [tsum_eq_sum (s := S) (by
    intro a ha
    have hzero : ∀ i, K i a = 0 := fun i => hsupp i a ha
    simp [hzero])]
  calc
    (∑ a ∈ S, ‖c * ∑ i, K i a‖) ≤
        ∑ a ∈ S, ‖c‖ * ∑ i, ‖K i a‖ := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        ‖c * ∑ i, K i a‖ = ‖c‖ * ‖∑ i, K i a‖ := norm_mul _ _
        _ ≤ ‖c‖ * ∑ i, ‖K i a‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ a ∈ S, ∑ i, ‖c‖ * ‖K i a‖ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ a ∈ S, ‖c‖ * ‖K i a‖ := by rw [Finset.sum_comm]
    _ = ‖c‖ * ∑ i, ∑ a ∈ S, ‖K i a‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
lemma coefficient_norm_le_patternSup {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (v : Fin A.patternCount)
    (a b : A.BigLabels) (u : P.BigAux J) :
    ‖(A.pattern v).coefficient a b u‖ ≤
      sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
        ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) := by
  classical
  let cfun : A.BigLabels × A.BigLabels × P.BigAux J → ℝ := fun z =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖
  have hbdd : BddAbove (Set.range cfun) := (Set.finite_range cfun).bddAbove
  apply le_csSup hbdd
  exact ⟨(a, b, u), rfl⟩
lemma nonshared_slot_count_le {P: PrimeGroups} {J ell m: ℕ}
    (ν : Pattern P J ell m) (g : P.Group) :
    (Finset.univ.filter (fun i : Fin (J + ell) => ¬ ν.shared g i)).card ≤ ell + m := by
  classical
  let sharedWitnesses : Finset (Fin (J + ell)) :=
    (Finset.univ \ ν.changed g).image ν.slot
  let freeSlots : Finset (Fin (J + ell)) :=
    Finset.univ.filter (fun i : Fin (J + ell) => ¬ ν.shared g i)
  have hslot : Function.Injective ν.slot := by
    intro i j hij
    apply Fin.ext
    simpa [Pattern.slot] using congrArg Fin.val hij
  have hcardShared : sharedWitnesses.card = J - (ν.changed g).card := by
    dsimp [sharedWitnesses]
    rw [Finset.card_image_of_injective _ hslot,
      Finset.card_sdiff_of_subset (Finset.subset_univ (ν.changed g))]
    simp
  have hshared : ∀ i ∈ sharedWitnesses, ν.shared g i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
  have hfree_subset : freeSlots ⊆ Finset.univ \ sharedWitnesses := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hish
    exact (Finset.mem_filter.mp hi).2 (hshared i hish)
  have hfree_card : freeSlots.card ≤ ell + (ν.changed g).card := by
    calc
      freeSlots.card ≤ (Finset.univ \ sharedWitnesses).card := Finset.card_le_card hfree_subset
      _ = (J + ell) - (J - (ν.changed g).card) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ sharedWitnesses), hcardShared]
        simp
      _ = ell + (ν.changed g).card := by
        have hchangedJ : (ν.changed g).card ≤ J := by
          simpa using (Finset.card_le_card (Finset.subset_univ (ν.changed g)))
        omega
  have hchanged := ν.bound g
  simpa [freeSlots] using hfree_card.trans (Nat.add_le_add_left hchanged ell)
lemma omegaGroup_ge_of_injective_dividing {P: PrimeGroups} {M: ℕ} (g: P.Group)
    (n : ℤ) (a : Fin M → P.Prime g) (ha : Function.Injective a)
    (hdiv : ∀ i, ((a i).val : ℤ) ∣ n) : M ≤ P.omegaGroup g n := by
  classical
  let S : Finset ℕ := Finset.univ.image fun i : Fin M => (a i).val
  have hS : S ⊆ (P.primes g).filter (fun p => (p : ℤ) ∣ n) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨(a i).property, hdiv i⟩
  have hcard : S.card = M := by
    dsimp [S]
    rw [Finset.card_image_of_injective _]
    · simp
    · intro i j hij
      apply ha
      exact Subtype.ext hij
  calc
    M = S.card := hcard.symm
    _ ≤ ((P.primes g).filter (fun p : ℕ => (p : ℤ) ∣ n)).card := Finset.card_le_card hS
    _ = P.omegaGroup g n := rfl
end Erdos821.P3Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
