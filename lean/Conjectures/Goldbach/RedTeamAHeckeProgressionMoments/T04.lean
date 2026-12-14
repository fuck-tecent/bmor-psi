import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T03

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.Valuation.Discrete.Order
section
section
open scoped WithZero
open MonoidWithZeroHom
namespace Valuation
section Ring
variable {F : Type*} [Ring F]
noncomputable def ord (v : Valuation F ℤᵐ⁰) (f : F) : ℤ :=
  -WithZero.log (v f)
theorem ord_def (v : Valuation F ℤᵐ⁰) (f : F) : ord v f = -WithZero.log (v f) :=
  (rfl)
@[simp]
theorem ord_comap {K : Type*} [Ring K] (v : Valuation F ℤᵐ⁰) (f : K →+* F)
    (x : K) : ord (v.comap f) x = ord v (f x) := by
  rw [ord_def, ord_def, Valuation.comap_apply]
theorem ord_eq_zero_of_map_eq_zero (v : Valuation F ℤᵐ⁰) {f : F} (hf : v f = 0) :
    ord v f = 0 := by
  simp [ord_def, hf]
theorem valuation_ne_zero_of_ord_ne_zero (v : Valuation F ℤᵐ⁰) {f : F}
    (hf : ord v f ≠ 0) : v f ≠ 0 :=
  fun h ↦ hf (ord_eq_zero_of_map_eq_zero v h)
theorem ord_sub_of_map_right_eq_zero (v : Valuation F ℤᵐ⁰) {f g : F}
    (hg : v g = 0) : ord v (f - g) = ord v f := by
  rw [ord_def, v.map_sub_of_right_eq_zero hg, ← ord_def]
@[simp]
theorem ord_zero (v : Valuation F ℤᵐ⁰) : ord v 0 = 0 :=
  ord_eq_zero_of_map_eq_zero v (map_zero v)
@[simp]
theorem ord_one (v : Valuation F ℤᵐ⁰) : ord v 1 = 0 := by
  simp [ord_def]
@[simp]
theorem ord_pow (v : Valuation F ℤᵐ⁰) (f : F) (n : ℕ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_pow, WithZero.log_pow, mul_neg]
@[simp]
theorem ord_neg (v : Valuation F ℤᵐ⁰) (f : F) : ord v (-f) = ord v f := by
  simp [ord_def, Valuation.map_neg]
theorem isNontrivial_of_surjective {R : Type*} [Ring R] {v : Valuation R ℤᵐ⁰}
    (hv : Function.Surjective v) : v.IsNontrivial where
  exists_val_nontrivial := by
    obtain ⟨x, hx⟩ := hv (WithZero.exp (-1))
    exact ⟨x, by simp [hx], by simp [hx]⟩
theorem ord_surjective (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    Function.Surjective (ord v) := fun n => by
  obtain ⟨f, hf⟩ := hv (WithZero.exp (-n))
  exact ⟨f, by simp [ord_def, hf]⟩
theorem valueGroup_eq_top_of_surjective (v : Valuation F ℤᵐ⁰)
    (hv : Function.Surjective v) : v.valueGroup = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun γ => mem_valueGroup _ (hv γ)
theorem nontrivial_valueGroup_of_surjective (v : Valuation F ℤᵐ⁰)
    (hv : Function.Surjective v) : Nontrivial v.valueGroup := by
  rw [valueGroup_eq_top_of_surjective v hv]
  exact (Subgroup.topEquiv (G := ℤᵐ⁰ˣ)).toEquiv.nontrivial
theorem isUniformizer_iff_ord_eq_one_of_surjective (v : Valuation F ℤᵐ⁰)
    [Nontrivial v.valueGroup] (hv : Function.Surjective v) {t : F} :
    v.IsUniformizer t ↔ ord v t = 1 := by
  rw [Valuation.IsUniformizer,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hv, Units.val_mk0]
  constructor
  · intro ht
    simp [ord_def, ht]
  · intro ht
    have ht0 : v t ≠ 0 := fun h => by simp [ord_def, h] at ht
    rw [ord_def, neg_eq_iff_eq_neg] at ht
    rw [← WithZero.exp_log ht0, ht]
theorem exists_isUniformizer_of_surjective (v : Valuation F ℤᵐ⁰)
    [Nontrivial v.valueGroup] (hv : Function.Surjective v) :
    ∃ t : F, v.IsUniformizer t := by
  obtain ⟨t, ht⟩ := ord_surjective v hv 1
  exact ⟨t, (isUniformizer_iff_ord_eq_one_of_surjective v hv).mpr ht⟩
theorem valuation_eq_exp_neg_ord (v : Valuation F ℤᵐ⁰) {f : F} (hf : v f ≠ 0) :
    v f = WithZero.exp (-ord v f) := by
  rw [ord_def, neg_neg, WithZero.exp_log hf]
theorem ord_eq_iff_valuation_eq_exp_neg (v : Valuation F ℤᵐ⁰) {f : F}
    (hf : v f ≠ 0) {n : ℤ} : ord v f = n ↔ v f = WithZero.exp (-n) := by
  rw [valuation_eq_exp_neg_ord v hf, WithZero.exp_inj, neg_inj]
theorem ord_mul (v : Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0) (hg : v g ≠ 0) :
    ord v (f * g) = ord v f + ord v g := by
  rw [ord_def, ord_def, ord_def, map_mul, WithZero.log_mul hf hg]
  ring
private theorem exp_max (a b : ℤ) :
    max (WithZero.exp a) (WithZero.exp b) = WithZero.exp (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (WithZero.exp_le_exp.mpr h)]
  · rw [max_eq_left h, max_eq_left (WithZero.exp_le_exp.mpr h)]
theorem min_ord_le_ord_add (v : Valuation F ℤᵐ⁰) {f g : F} (h : v (f + g) ≠ 0) :
    min (ord v f) (ord v g) ≤ ord v (f + g) := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp only [ord_def, v.map_add_of_left_eq_zero hf, hf, WithZero.log_zero, neg_zero]
    exact min_le_right _ _
  rcases eq_or_ne (v g) 0 with hg | hg
  · simp only [ord_def, v.map_add_of_right_eq_zero hg, hg, WithZero.log_zero, neg_zero]
    exact min_le_left _ _
  have hadd := v.map_add f g
  rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg,
    valuation_eq_exp_neg_ord v h, exp_max, WithZero.exp_le_exp] at hadd
  omega
theorem ord_add_eq_min_of_ord_ne (v : Valuation F ℤᵐ⁰) {f g : F}
    (hf : v f ≠ 0) (hg : v g ≠ 0) (h : ord v f ≠ ord v g) :
    ord v (f + g) = min (ord v f) (ord v g) := by
  have hne : v f ≠ v g := by
    rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg]
    simpa using h
  have hsum := v.map_add_of_distinct_val hne
  have hfg : v (f + g) ≠ 0 := by
    rw [hsum]
    exact ne_of_gt (lt_max_of_lt_left (zero_lt_iff.mpr hf))
  rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg,
    valuation_eq_exp_neg_ord v hfg, exp_max, WithZero.exp_inj] at hsum
  omega
theorem ord_lt_ord_iff_valuation_gt (v : Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0)
    (hg : v g ≠ 0) : ord v f < ord v g ↔ v g < v f := by
  rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg, WithZero.exp_lt_exp]
  omega
private theorem valuation_sum_eq_of_forall_ord_lt (v : Valuation F ℤᵐ⁰) {ι : Type*}
    {s : Finset ι} {f : ι → F} {j : ι} (hj : j ∈ s) (hfj : v (f j) ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ j → v (f i) ≠ 0 → ord v (f j) < ord v (f i)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.map_sum_eq_of_lt hj fun i hi ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  rcases eq_or_ne (v (f i)) 0 with h0 | h0
  · rw [h0]
    exact zero_lt_iff.mpr hfj
  · exact (ord_lt_ord_iff_valuation_gt v hfj h0).mp (hlt i hi.1 hi.2 h0)
theorem map_sum_ne_zero_of_forall_ord_lt (v : Valuation F ℤᵐ⁰) {ι : Type*} {s : Finset ι}
    {f : ι → F} {j : ι} (hj : j ∈ s) (hfj : v (f j) ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ j → v (f i) ≠ 0 → ord v (f j) < ord v (f i)) :
    v (∑ i ∈ s, f i) ≠ 0 := by
  rw [valuation_sum_eq_of_forall_ord_lt v hj hfj hlt]
  exact hfj
theorem ord_sum_eq_of_forall_lt (v : Valuation F ℤᵐ⁰) {ι : Type*} {s : Finset ι}
    {f : ι → F} {j : ι} (hj : j ∈ s) (hfj : v (f j) ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ j → v (f i) ≠ 0 → ord v (f j) < ord v (f i)) :
    ord v (∑ i ∈ s, f i) = ord v (f j) := by
  rw [ord_def, ord_def, valuation_sum_eq_of_forall_ord_lt v hj hfj hlt]
theorem IsEquiv.ord_nonneg_iff {v w : Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : 0 ≤ ord v f ↔ 0 ≤ ord w f := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp [ord_def, hf, h.eq_zero.mp hf]
  have hw : w f ≠ 0 := h.eq_zero.ne.mp hf
  simp only [ord_def, neg_nonneg, WithZero.log_le_iff_le_exp hf,
    WithZero.log_le_iff_le_exp hw, WithZero.exp_zero]
  exact h.le_one_iff_le_one
theorem IsEquiv.ord_eq_zero_iff {v w : Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : ord v f = 0 ↔ ord w f = 0 := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp [ord_def, hf, h.eq_zero.mp hf]
  have hw : w f ≠ 0 := h.eq_zero.ne.mp hf
  simpa only [ord_eq_iff_valuation_eq_exp_neg v hf,
    ord_eq_iff_valuation_eq_exp_neg w hw, neg_zero, WithZero.exp_zero]
    using h.eq_one_iff_eq_one
end Ring
section CommRing
variable {F : Type*} [CommRing F]
theorem ord_prod (v : Valuation F ℤᵐ⁰) {ι : Type*} (s : Finset ι) {f : ι → F}
    (hf : ∀ i ∈ s, v (f i) ≠ 0) : ord v (∏ i ∈ s, f i) = ∑ i ∈ s, ord v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ord_mul v (hf a (Finset.mem_insert_self a s))
        (by simpa only [map_prod] using
          Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
end CommRing
section DivisionRing
variable {F : Type*} [DivisionRing F]
@[simp]
theorem ord_inv (v : Valuation F ℤᵐ⁰) (f : F) : ord v f⁻¹ = -ord v f := by
  simp [ord_def, map_inv₀, WithZero.log_inv]
@[simp]
theorem ord_zpow (v : Valuation F ℤᵐ⁰) (f : F) (n : ℤ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_zpow₀, WithZero.log_zpow, mul_neg]
theorem ord_div (v : Valuation F ℤᵐ⁰) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord v (f / g) = ord v f - ord v g := by
  rw [div_eq_mul_inv, ord_mul v (v.ne_zero_iff.mpr hf) (v.ne_zero_iff.mpr (inv_ne_zero hg)),
    ord_inv, sub_eq_add_neg]
theorem ord_div_zpow (v : Valuation F ℤᵐ⁰) {f t : F} (hf : f ≠ 0) (ht : t ≠ 0)
    (n : ℤ) : ord v (f / t ^ n) = ord v f - n * ord v t := by
  rw [ord_div v hf (zpow_ne_zero _ ht), ord_zpow]
theorem surjective_of_map_eq_exp_neg_one (v : Valuation F ℤᵐ⁰) {t : F}
    (ht : v t = WithZero.exp (-1)) : Function.Surjective v := by
  intro x
  induction x using WithZero.expRecOn with
  | zero => exact ⟨0, map_zero v⟩
  | exp n => exact ⟨t ^ (-n), by rw [map_zpow₀, ht, ← WithZero.exp_zsmul, smul_eq_mul, neg_mul_neg,
      mul_one]⟩
theorem eq_of_isEquiv_of_surjective {v w : Valuation F ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v = w := by
  have hmem := h.ord_nonneg_iff
  have hzero := h.ord_eq_zero_iff
  obtain ⟨t, ht⟩ := ord_surjective v hv 1
  obtain ⟨s, hs⟩ := ord_surjective w hw 1
  have ht0 : t ≠ 0 := fun h' => by simp [h'] at ht
  have hs0 : s ≠ 0 := fun h' => by simp [h'] at hs
  have htW : 1 ≤ ord w t := by
    have h₁ := (hmem t).mp (by omega)
    have h₂ := (hzero t).not.mp (by omega)
    omega
  have hsV : 1 ≤ ord v s := by
    have h₁ := (hmem s).mpr (by omega)
    have h₂ := (hzero s).not.mpr (by omega)
    omega
  have hone : ord w t = 1 := by
    have hst : ord v (s / t ^ ord v s) = 0 := by
      rw [ord_div_zpow v hs0 ht0, ht]
      ring
    have hW := (hzero _).mp hst
    rw [ord_div_zpow w hs0 ht0, hs] at hW
    nlinarith [htW, hsV]
  refine Valuation.ext fun f => ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have key : ord w f = ord v f := by
    have h₀ : ord v (f / t ^ ord v f) = 0 := by
      rw [ord_div_zpow v hf ht0, ht]
      ring
    have hW := (hzero _).mp h₀
    rw [ord_div_zpow w hf ht0, hone] at hW
    omega
  rw [valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf),
    valuation_eq_exp_neg_ord w (w.ne_zero_iff.mpr hf), key]
end DivisionRing
section Field
variable {F : Type*} [Field F]
theorem mem_valuationSubring_iff_ord_nonneg (v : Valuation F ℤᵐ⁰) {f : F} :
    f ∈ v.valuationSubring ↔ 0 ≤ ord v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [Valuation.mem_valuationSubring_iff,
      valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf), ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
theorem valuationSubring_isDiscreteValuationRing_of_surjective
    (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    IsDiscreteValuationRing v.valuationSubring := by
  let _ := nontrivial_valueGroup_of_surjective v hv
  exact Valuation.valuationSubring_isDiscreteValuationRing v
theorem maximalIdeal_eq_span_of_map_eq_exp_neg_one (v : Valuation F ℤᵐ⁰)
    {π : v.valuationSubring} (hπ : v π = WithZero.exp (-1)) :
    IsLocalRing.maximalIdeal v.valuationSubring = Ideal.span {π} := by
  have hv := surjective_of_map_eq_exp_neg_one v hπ
  let _ := nontrivial_valueGroup_of_surjective v hv
  refine IsUniformizer.is_generator ?_
  rw [isUniformizer_iff_ord_eq_one_of_surjective v hv]
  simp [ord_def, hπ]
theorem isUnit_iff_ord_eq_zero (v : Valuation F ℤᵐ⁰) {x : v.valuationSubring}
    (hx : (x : F) ≠ 0) : IsUnit x ↔ ord v (x : F) = 0 := by
  rw [Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers v),
    Algebra.algebraMap_ofSubsemiring_apply,
    ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr hx),
    neg_zero, WithZero.exp_zero]
theorem exists_eq_zpow_mul_unit_of_surjective (v : Valuation F ℤᵐ⁰)
    [Nontrivial v.valueGroup] (hv : Function.Surjective v)
    {t : F} (ht : v.IsUniformizer t) {f : F} (hf : f ≠ 0) :
    ∃ u : v.valuationSubringˣ, f = t ^ ord v f * (u : F) := by
  have ht1 : ord v t = 1 := (isUniformizer_iff_ord_eq_one_of_surjective v hv).mp ht
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht1
  have hne : f / t ^ ord v f ≠ 0 := div_ne_zero hf (zpow_ne_zero _ ht0)
  have hord : ord v (f / t ^ ord v f) = 0 := by
    rw [ord_div_zpow v hf ht0, ht1]
    ring
  have hmem : f / t ^ ord v f ∈ v.valuationSubring :=
    (mem_valuationSubring_iff_ord_nonneg v).mpr hord.ge
  have hunit : IsUnit (⟨_, hmem⟩ : v.valuationSubring) :=
    (isUnit_iff_ord_eq_zero v hne).mpr hord
  refine ⟨hunit.unit, ?_⟩
  have hu : ((hunit.unit : v.valuationSubring) : F) = f / t ^ ord v f := by
    rw [IsUnit.unit_spec]
  rw [hu]
  field_simp
theorem mem_maximalIdeal_iff_ord_pos (v : Valuation F ℤᵐ⁰)
    {f : v.valuationSubring} (hf : (f : F) ≠ 0) :
    f ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ 0 < ord v (f : F) := by
  rw [Valuation.mem_maximalIdeal_iff, valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf),
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega
theorem valuationSubring_ne_top_of_surjective (v : Valuation F ℤᵐ⁰)
    (hv : Function.Surjective v) : v.valuationSubring ≠ ⊤ := by
  obtain ⟨t, ht⟩ := ord_surjective v hv 1
  intro h
  have ht' : t⁻¹ ∈ v.valuationSubring := h ▸ ValuationSubring.mem_top _
  rw [mem_valuationSubring_iff_ord_nonneg v, ord_inv, ht] at ht'
  omega
end Field
end Valuation
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Basic
section
section
open scoped WithZero
open MonoidWithZeroHom
open Valuation hiding map_neg map_sub
namespace TauCeti
universe u v
variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
structure Place where
  valuation : Valuation F ℤᵐ⁰
  valuation_surjective : Function.Surjective valuation
  isTrivialOn : valuation.IsTrivialOn k
namespace Place
variable {k F}
instance (P : Place k F) : P.valuation.IsTrivialOn k := P.isTrivialOn
variable (P : Place k F)
theorem ext {P Q : Place k F} (h : P.valuation = Q.valuation) : P = Q := by
  cases P
  cases Q
  congr
theorem valuation_injective : Function.Injective (valuation : Place k F → Valuation F ℤᵐ⁰) :=
  fun _ _ h => ext h
def integers : ValuationSubring F := P.valuation.valuationSubring
theorem integers_def : P.integers = P.valuation.valuationSubring :=
  (rfl)
@[simp]
theorem mem_integers_iff {f : F} : f ∈ P.integers ↔ P.valuation f ≤ 1 := (Iff.rfl)
noncomputable def ord (f : F) : ℤ := Valuation.ord P.valuation f
theorem ord_def (f : F) : P.ord f = -WithZero.log (P.valuation f) :=
  Valuation.ord_def P.valuation f
@[simp]
theorem ord_valuation (f : F) : Valuation.ord P.valuation f = P.ord f :=
  (rfl)
theorem valuation_eq_exp_neg_ord {f : F} (hf : f ≠ 0) :
    P.valuation f = WithZero.exp (-P.ord f) :=
  Valuation.valuation_eq_exp_neg_ord P.valuation (P.valuation.ne_zero_iff.mpr hf)
theorem ord_eq_iff_valuation_eq_exp_neg {f : F} (hf : f ≠ 0) {n : ℤ} :
    P.ord f = n ↔ P.valuation f = WithZero.exp (-n) :=
  Valuation.ord_eq_iff_valuation_eq_exp_neg P.valuation (P.valuation.ne_zero_iff.mpr hf)
@[simp]
theorem ord_zero : P.ord 0 = 0 := Valuation.ord_zero P.valuation
@[simp]
theorem ord_one : P.ord 1 = 0 := Valuation.ord_one P.valuation
theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f * g) = P.ord f + P.ord g :=
  Valuation.ord_mul P.valuation (P.valuation.ne_zero_iff.mpr hf) (P.valuation.ne_zero_iff.mpr hg)
theorem ord_prod {ι : Type*} (s : Finset ι) {f : ι → F} (hf : ∀ i ∈ s, f i ≠ 0) :
    P.ord (∏ i ∈ s, f i) = ∑ i ∈ s, P.ord (f i) :=
  Valuation.ord_prod P.valuation s fun i hi ↦ P.valuation.ne_zero_iff.mpr (hf i hi)
@[simp]
theorem ord_inv (f : F) : P.ord f⁻¹ = -P.ord f := Valuation.ord_inv P.valuation f
@[simp]
theorem ord_zpow (f : F) (n : ℤ) : P.ord (f ^ n) = n * P.ord f :=
  Valuation.ord_zpow P.valuation f n
@[simp]
theorem ord_pow (f : F) (n : ℕ) : P.ord (f ^ n) = n * P.ord f :=
  Valuation.ord_pow P.valuation f n
theorem ord_div {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f / g) = P.ord f - P.ord g := Valuation.ord_div P.valuation hf hg
noncomputable def ordAddMonoidHom (P : Place k F) : Additive Fˣ →+ ℤ :=
  AddMonoidHom.mk' (fun z => P.ord ((Additive.toMul z : Fˣ) : F)) fun z w => by
    simpa only [toMul_add, Units.val_mul] using
      P.ord_mul (Units.ne_zero _) (Units.ne_zero _)
@[simp]
theorem ordAddMonoidHom_apply (P : Place k F) (z : Fˣ) :
    P.ordAddMonoidHom (Additive.ofMul z) = P.ord (z : F) := by
  simp [ordAddMonoidHom]
theorem ord_mul_eq_zero {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) : P.ord ((f * g : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf hg ⊢
  rw [ofMul_mul, map_add, hf, hg, add_zero]
theorem ord_inv_eq_zero {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.ord ((f⁻¹ : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf ⊢
  rw [ofMul_inv, map_neg, hf, neg_zero]
theorem ord_zpow_eq_zero {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) (n : ℤ) :
    P.ord ((f ^ n : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf ⊢
  rw [ofMul_zpow, map_zsmul, hf, smul_zero]
theorem ord_div_eq_zero {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) : P.ord ((f / g : Fˣ) : F) = 0 := by
  rw [← P.ordAddMonoidHom_apply] at hf hg ⊢
  rw [ofMul_div, map_sub, hf, hg, sub_zero]
@[simp]
theorem ord_neg (f : F) : P.ord (-f) = P.ord f := Valuation.ord_neg P.valuation f
theorem ord_div_zpow {f t : F} (hf : f ≠ 0) (ht : t ≠ 0) (n : ℤ) :
    P.ord (f / t ^ n) = P.ord f - n * P.ord t :=
  Valuation.ord_div_zpow P.valuation hf ht n
theorem ord_surjective : Function.Surjective P.ord :=
  Valuation.ord_surjective P.valuation P.valuation_surjective
theorem exists_ne_zero_ord_eq (n : ℤ) : ∃ t : F, t ≠ 0 ∧ P.ord t = n := by
  obtain ⟨t, ht⟩ := P.ord_surjective n
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨1, one_ne_zero, by rw [P.ord_one, ← ht, P.ord_zero]⟩
  · exact ⟨t, ht0, ht⟩
theorem mem_integers_iff_ord_nonneg {f : F} : f ∈ P.integers ↔ 0 ≤ P.ord f :=
  Valuation.mem_valuationSubring_iff_ord_nonneg P.valuation
theorem min_ord_le_ord_add {f g : F} (h : f + g ≠ 0) :
    min (P.ord f) (P.ord g) ≤ P.ord (f + g) :=
  Valuation.min_ord_le_ord_add P.valuation (P.valuation.ne_zero_iff.mpr h)
theorem ord_add_eq_min_of_ord_ne {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : P.ord f ≠ P.ord g) : P.ord (f + g) = min (P.ord f) (P.ord g) :=
  Valuation.ord_add_eq_min_of_ord_ne P.valuation
    (P.valuation.ne_zero_iff.mpr hf) (P.valuation.ne_zero_iff.mpr hg) h
theorem sum_ne_zero_of_forall_ord_lt {ι : Type*} {s : Finset ι} {f : ι → F} {j : ι} (hj : j ∈ s)
    (hfj : f j ≠ 0) (hlt : ∀ i ∈ s, i ≠ j → P.ord (f j) < P.ord (f i)) :
    ∑ i ∈ s, f i ≠ 0 :=
  P.valuation.ne_zero_iff.mp <| Valuation.map_sum_ne_zero_of_forall_ord_lt P.valuation hj
    (P.valuation.ne_zero_iff.mpr hfj) fun i hi hij _ ↦ hlt i hi hij
theorem ord_sum_eq_of_forall_lt {ι : Type*} {s : Finset ι} {f : ι → F} {j : ι} (hj : j ∈ s)
    (hfj : f j ≠ 0) (hlt : ∀ i ∈ s, i ≠ j → P.ord (f j) < P.ord (f i)) :
    P.ord (∑ i ∈ s, f i) = P.ord (f j) :=
  Valuation.ord_sum_eq_of_forall_lt P.valuation hj
    (P.valuation.ne_zero_iff.mpr hfj) fun i hi hij _ ↦ hlt i hi hij
theorem linearIndependent_of_injective_ord {ι : Type*} {f : ι → F} (hf : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i ↦ P.ord (f i)) : LinearIndependent k f :=
  P.valuation.linearIndependent_of_injective (fun i ↦ P.valuation.ne_zero_iff.mpr (hf i))
    fun i j h ↦ hinj (by
      simp only [Function.comp_apply, P.valuation_eq_exp_neg_ord (hf i),
        P.valuation_eq_exp_neg_ord (hf j), WithZero.exp_inj, neg_inj] at h
      exact h)
theorem exists_ne_zero_forall_div_mem_integers {ι : Type*} [Finite ι] (c : ι → F) {i₁ : ι}
    (hi₁ : c i₁ ≠ 0) : ∃ i₀, c i₀ ≠ 0 ∧ ∀ i, c i / c i₀ ∈ P.integers := by
  have := Fintype.ofFinite ι
  obtain ⟨i₀, -, hi₀, hdiv⟩ := P.integers.exists_ne_zero_and_div_mem (s := Finset.univ)
    ⟨i₁, Finset.mem_univ _, hi₁⟩
  exact ⟨i₀, hi₀, fun i ↦ hdiv i (Finset.mem_univ i)⟩
section Constants
@[simp]
theorem ord_algebraMap (c : k) : P.ord (algebraMap k F c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [ord_def, P.isTrivialOn.eq_one c hc]
theorem algebraMap_mem_integers (c : k) : algebraMap k F c ∈ P.integers :=
  P.mem_integers_iff.mpr (IsTrivialOn.valuation_algebraMap_le_one P.valuation c)
theorem valuation_eq_one_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) (hf0 : f ≠ 0) :
    P.valuation f = 1 := by
  by_contra h
  exact P.valuation.transcendental_of_ne_one k f hf0 h hf
theorem ord_eq_zero_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) : P.ord f = 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · simp [ord_def, P.valuation_eq_one_of_isAlgebraic hf hf0]
theorem transcendental_of_ord_ne_zero {f : F} (hf : P.ord f ≠ 0) : Transcendental k f :=
  fun h => hf (P.ord_eq_zero_of_isAlgebraic h)
theorem mem_integers_of_mem_algebraicClosure {f : F} (hf : f ∈ algebraicClosure k F) :
    f ∈ P.integers := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  · exact P.mem_integers_iff.mpr
      (le_of_eq (P.valuation_eq_one_of_isAlgebraic (mem_algebraicClosure_iff.mp hf) hf0))
theorem eq_of_valuation_sub_lt_one {f : F} {a b : k} (ha : P.valuation (f - algebraMap k F a) < 1)
    (hb : P.valuation (f - algebraMap k F b) < 1) : a = b := by
  by_contra hne
  have h := Valuation.map_sub_lt P.valuation hb ha
  rw [sub_sub_sub_cancel_left, ← map_sub, P.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne)] at h
  exact lt_irrefl _ h
end Constants
section Discrete
theorem valueGroup_eq_top : P.valuation.valueGroup = ⊤ :=
  Valuation.valueGroup_eq_top_of_surjective P.valuation P.valuation_surjective
instance : Nontrivial P.valuation.valueGroup :=
  Valuation.nontrivial_valueGroup_of_surjective P.valuation P.valuation_surjective
instance instIsDiscreteValuationRing : IsDiscreteValuationRing P.integers :=
  Valuation.valuationSubring_isDiscreteValuationRing_of_surjective
    P.valuation P.valuation_surjective
theorem generator_eq_exp_neg_one : IsRankOneDiscrete.generator P.valuation =
    Units.mk0 (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) (by simp) :=
  Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective P.valuation_surjective
@[simp]
theorem isUniformizer_iff_ord_eq_one {t : F} : P.valuation.IsUniformizer t ↔ P.ord t = 1 :=
  Valuation.isUniformizer_iff_ord_eq_one_of_surjective
    P.valuation P.valuation_surjective
theorem exists_isUniformizer : ∃ t : F, P.valuation.IsUniformizer t :=
  Valuation.exists_isUniformizer_of_surjective P.valuation P.valuation_surjective
theorem isUnit_iff_valuation_eq_one {x : P.integers} : IsUnit x ↔ P.valuation (x : F) = 1 :=
  Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.valuationSubring.integers P.valuation)
theorem isUnit_iff_ord_eq_zero {x : P.integers} (hx : (x : F) ≠ 0) :
    IsUnit x ↔ P.ord (x : F) = 0 :=
  Valuation.isUnit_iff_ord_eq_zero P.valuation hx
theorem exists_eq_zpow_mul_unit {t : F} (ht : P.valuation.IsUniformizer t) {f : F} (hf : f ≠ 0) :
    ∃ u : P.integersˣ, f = t ^ P.ord f * (u : F) :=
  Valuation.exists_eq_zpow_mul_unit_of_surjective
    P.valuation P.valuation_surjective ht hf
end Discrete
section IntegersOrder
theorem mem_maximalIdeal_iff_valuation_lt_one {f : P.integers} :
    f ∈ IsLocalRing.maximalIdeal P.integers ↔ P.valuation (f : F) < 1 :=
  Valuation.mem_maximalIdeal_iff (v := P.valuation)
theorem valuation_lt_one_iff_ord_pos {f : F} (hf : f ≠ 0) :
    P.valuation f < 1 ↔ 0 < P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega
theorem mem_maximalIdeal_iff_ord_pos {f : P.integers} (hf : (f : F) ≠ 0) :
    f ∈ IsLocalRing.maximalIdeal P.integers ↔ 0 < P.ord (f : F) :=
  Valuation.mem_maximalIdeal_iff_ord_pos P.valuation hf
theorem mul_mem_integers_iff {P : Place k F} {s x : F} {d : ℤ} (hs0 : s ≠ 0)
    (hs : P.ord s = d) : s * x ∈ P.integers ↔ P.valuation x ≤ WithZero.exp d := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hs0 hx, P.valuation_eq_exp_neg_ord hx,
    WithZero.exp_le_exp, hs]
  omega
theorem integers_ne_top : P.integers ≠ ⊤ :=
  Valuation.valuationSubring_ne_top_of_surjective P.valuation P.valuation_surjective
theorem eq_of_isEquiv {P Q : Place k F} (h : P.valuation.IsEquiv Q.valuation) : P = Q :=
  ext (Valuation.eq_of_isEquiv_of_surjective
    P.valuation_surjective Q.valuation_surjective h)
@[simp]
theorem valuation_isEquiv_iff {P Q : Place k F} : P.valuation.IsEquiv Q.valuation ↔ P = Q := by
  refine ⟨eq_of_isEquiv, ?_⟩
  rintro rfl
  exact Valuation.IsEquiv.refl
theorem integers_injective : Function.Injective (integers : Place k F → ValuationSubring F) :=
  fun _ _ h => eq_of_isEquiv ((Valuation.isEquiv_iff_valuationSubring _ _).mpr h)
theorem eq_of_integers_le {P Q : Place k F} (h : P.integers ≤ Q.integers) : P = Q :=
  integers_injective (P.integers.eq_of_le_of_ne_top h Q.integers_ne_top)
theorem mem_integers_of_isIntegral {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) {y : F} (hy : IsIntegral R y) :
    y ∈ P.integers := by
  have hR' : ∀ r : R, algebraMap R F r ∈ P.valuation.valuationSubring :=
    fun r ↦ P.mem_integers_iff.mp (hR r)
  let : Algebra R P.valuation.valuationSubring := ((algebraMap R F).codRestrict _ hR').toAlgebra
  have : IsScalarTower R P.valuation.valuationSubring F := .of_algebraMap_eq fun _ ↦ rfl
  exact P.mem_integers_iff.mpr
    ((Valuation.valuationSubring.integers P.valuation).isIntegral_iff_v_le_one.mp hy.tower_top)
end IntegersOrder
section ResidueField
noncomputable instance : Algebra k P.integers :=
  ((algebraMap k F).codRestrict P.integers P.algebraMap_mem_integers).toAlgebra
instance : IsScalarTower k P.integers F :=
  .of_algebraMap_eq fun _ => rfl
@[simp]
theorem coe_algebraMap_constants (c : k) :
    ((algebraMap k P.integers c : P.integers) : F) = algebraMap k F c := by
  rw [IsScalarTower.algebraMap_apply k P.integers F, ValuationSubring.algebraMap_apply]
noncomputable abbrev ResidueField : Type v := IsLocalRing.ResidueField P.integers
theorem algebraMap_residueField {R : Type*} [CommSemiring R] [Algebra R P.integers]
    [Algebra R P.ResidueField] [IsScalarTower R P.integers P.ResidueField] (r : R) :
    algebraMap R P.ResidueField r =
      IsLocalRing.residue P.integers (algebraMap R P.integers r) := by
  rw [IsScalarTower.algebraMap_apply R P.integers _, IsLocalRing.ResidueField.algebraMap_eq]
theorem residue_eq_zero_iff_valuation_lt_one {f : P.integers} :
    IsLocalRing.residue P.integers f = 0 ↔ P.valuation (f : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, P.mem_maximalIdeal_iff_valuation_lt_one]
theorem residue_eq_zero_iff_ord_pos {f : P.integers} (hf : (f : F) ≠ 0) :
    IsLocalRing.residue P.integers f = 0 ↔ 0 < P.ord (f : F) := by
  rw [IsLocalRing.residue_eq_zero_iff, P.mem_maximalIdeal_iff_ord_pos hf]
@[simp]
theorem coe_aeval_integers (p : Polynomial k) (y : P.integers) :
    ((Polynomial.aeval y p : P.integers) : F) = Polynomial.aeval (y : F) p := by
  rw [← ValuationSubring.algebraMap_apply, ← Polynomial.aeval_algebraMap_apply,
    ValuationSubring.algebraMap_apply]
@[simp]
theorem residue_aeval (p : Polynomial k) (y : P.integers) :
    IsLocalRing.residue P.integers (Polynomial.aeval y p) =
      Polynomial.aeval (IsLocalRing.residue P.integers y) p := by
  rw [← IsLocalRing.ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply]
theorem mem_integers_of_aeval_mem_integers {q : Polynomial k} (hq : q.natDegree ≠ 0) {y : F}
    (hy : Polynomial.aeval y q ∈ P.integers) : y ∈ P.integers := by
  have hq0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hq)
  have hm : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hq0)
  refine P.mem_integers_of_isIntegral (R := P.integers) (fun r ↦ r.2)
    (IsIntegral.of_aeval_monic (hm.map (algebraMap k P.integers)) ?_ ?_)
  · rwa [hm.natDegree_map, Polynomial.natDegree_C_mul (inv_ne_zero hq0)]
  · rw [Polynomial.aeval_map_algebraMap, map_mul, Polynomial.aeval_C]
    have h := mul_mem (P.algebraMap_mem_integers q.leadingCoeff⁻¹) hy
    simpa using isIntegral_algebraMap (R := P.integers) (A := F) (x := ⟨_, h⟩)
noncomputable def degree : ℕ := Module.finrank k P.ResidueField
theorem degree_eq_finrank : P.degree = Module.finrank k P.ResidueField := (rfl)
theorem one_le_degree [Module.Finite k P.ResidueField] : 1 ≤ P.degree := by
  rw [degree_eq_finrank]
  exact Module.finrank_pos
theorem degree_eq_one_iff_algebraMap_surjective :
    P.degree = 1 ↔ Function.Surjective (algebraMap k P.ResidueField) := by
  rw [degree_eq_finrank, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact ⟨And.right, fun h ↦ ⟨FaithfulSMul.algebraMap_injective k _, h⟩⟩
theorem degree_eq_one_iff_forall_exists_valuation_sub_lt_one :
    P.degree = 1 ↔
      ∀ f ∈ P.integers, ∃ c : k, P.valuation (f - algebraMap k F c) < 1 := by
  have hsub : ∀ (a : P.integers) (c : k),
      ((a - algebraMap k P.integers c : P.integers) : F) = (a : F) - algebraMap k F c :=
    fun a c ↦ by
      rw [← ValuationSubring.algebraMap_apply P.integers (a - algebraMap k P.integers c),
        map_sub, ← IsScalarTower.algebraMap_apply k P.integers F,
        ValuationSubring.algebraMap_apply]
  have key : ∀ (a : P.integers) (c : k),
      P.valuation ((a : F) - algebraMap k F c) < 1 ↔
        IsLocalRing.residue P.integers a = algebraMap k P.ResidueField c := by
    intro a c
    rw [← hsub a c, ← P.residue_eq_zero_iff_valuation_lt_one, map_sub, sub_eq_zero]
    rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  rw [degree_eq_one_iff_algebraMap_surjective]
  constructor
  · intro h f hf
    obtain ⟨c, hc⟩ := h (IsLocalRing.residue P.integers ⟨f, hf⟩)
    exact ⟨c, (key ⟨f, hf⟩ c).mpr hc.symm⟩
  · intro h y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨c, hc⟩ := h (a : F) a.2
    exact ⟨c, ((key a c).mp hc).symm⟩
noncomputable def residueFieldEquivOfDegreeEqOne (h : P.degree = 1) : k ≃ₐ[k] P.ResidueField :=
  AlgEquiv.ofBijective (Algebra.ofId k P.ResidueField)
    ⟨(algebraMap k P.ResidueField).injective,
      (degree_eq_one_iff_algebraMap_surjective P).mp h⟩
@[simp]
theorem residueFieldEquivOfDegreeEqOne_apply (h : P.degree = 1) (c : k) :
    residueFieldEquivOfDegreeEqOne P h c = algebraMap k P.ResidueField c :=
  AlgEquiv.ofBijective_apply _ _ _
theorem degree_eq_one_of_isAlgClosed_of_isIntegral [IsAlgClosed k]
    [Algebra.IsIntegral k P.ResidueField] : P.degree = 1 :=
  (degree_eq_one_iff_algebraMap_surjective P).mpr
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
end ResidueField
end Place
end TauCeti
end
end

-- TauCeti.RingTheory.Valuation.Center
section
section
open IsDedekindDomain
namespace Valuation
variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
section CenterIdeal
variable {K : Type*} [Ring K] [Algebra R K] {w : Valuation K Γ₀}
variable (R) in
def centerIdeal (w : Valuation K Γ₀) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    Ideal R :=
  { carrier := {r | w (algebraMap R K r) < 1}, add_mem' {a b} ha hb := by
      simpa only [Set.mem_ofPred_eq, map_add] using (w.map_add _ _).trans_lt (max_lt ha hb)
    zero_mem' := by simp
    smul_mem' c r hr := by
      simpa only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] using
        (mul_le_of_le_one_left' (hR c)).trans_lt hr
  }
@[simp]
theorem mem_centerIdeal {r : R} {hR : ∀ r : R, w (algebraMap R K r) ≤ 1} :
    r ∈ centerIdeal R w hR ↔ w (algebraMap R K r) < 1 :=
  Iff.rfl
theorem notMem_centerIdeal_iff {r : R} {hR : ∀ r : R, w (algebraMap R K r) ≤ 1} :
    r ∉ centerIdeal R w hR ↔ w (algebraMap R K r) = 1 := by
  rw [mem_centerIdeal, not_lt, le_antisymm_iff, and_iff_right (hR r)]
theorem isPrime_centerIdeal (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    (centerIdeal R w hR).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · simpa using (Ideal.eq_top_iff_one _).mp h
  · by_contra! h
    rw [mem_centerIdeal, map_mul, map_mul, notMem_centerIdeal_iff.mp h.1,
      notMem_centerIdeal_iff.mp h.2, mul_one] at hxy
    exact hxy.false
end CenterIdeal
variable {K : Type*} [Field K] [Algebra R K] {w : Valuation K Γ₀}
theorem centerIdeal_ne_bot [IsFractionRing R K] [w.IsNontrivial]
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) : centerIdeal R w hR ≠ ⊥ := by
  obtain ⟨y, hy0, hy1⟩ := IsNontrivial.exists_lt_one (v := w)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) y
  refine (Submodule.ne_bot_iff _).mpr ⟨a, ?_, ?_⟩
  · rw [mem_centerIdeal, ← hab, map_mul]
    exact (mul_le_of_le_one_right' (hR b)).trans_lt hy1
  · rintro rfl
    exact hy0 ((IsLocalization.map_units K b).mul_left_eq_zero.mp (hab.trans (map_zero _)))
variable [IsFractionRing R K]
variable (R) in
def heightOneSpectrum (w : Valuation K Γ₀) [w.IsNontrivial]
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) : HeightOneSpectrum R where
  asIdeal := centerIdeal R w hR
  isPrime := isPrime_centerIdeal hR
  ne_bot := centerIdeal_ne_bot hR
@[simp]
theorem asIdeal_heightOneSpectrum [w.IsNontrivial]
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    (heightOneSpectrum R w hR).asIdeal = centerIdeal R w hR := (rfl)
end Valuation
end
end

-- TauCeti.RingTheory.Valuation.Discrete.Normalize
section
section
open scoped WithZero
namespace Valuation
section OrdIndex
section Ring
variable {F : Type*} [Ring F]
noncomputable def ordIndex (v : Valuation F ℤᵐ⁰) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ f : F, ord v f = n}
variable (v : Valuation F ℤᵐ⁰)
theorem ordIndex_le {n : ℕ} (hn : 0 < n) {f : F} (hf : ord v f = n) : ordIndex v ≤ n :=
  Nat.sInf_le ⟨hn, f, hf⟩
theorem exists_ord_eq_ordIndex : ∃ f : F, ord v f = ordIndex v := by
  rcases eq_or_ne (ordIndex v) 0 with hv | hv
  · exact ⟨1, by simp [hv]⟩
  have hS : {n : ℕ | 0 < n ∧ ∃ g : F, ord v g = n}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hv (by rw [ordIndex, h, Nat.sInf_empty])
  exact (Nat.sInf_mem hS).2
theorem ordIndex_comap_of_surjective {K : Type*} [Ring K] {f : K →+* F}
    (hf : Function.Surjective f) : ordIndex (v.comap f) = ordIndex v := by
  simp only [ordIndex, ord_comap, hf.exists]
@[simp]
theorem ordIndex_eq_one_of_surjective (hv : Function.Surjective v) : ordIndex v = 1 := by
  obtain ⟨f, hf⟩ := ord_surjective v hv 1
  have hS : {n : ℕ | 0 < n ∧ ∃ g : F, ord v g = n}.Nonempty := ⟨1, Nat.one_pos, f, hf⟩
  exact Nat.le_antisymm (ordIndex_le v Nat.one_pos hf) (Nat.sInf_mem hS).1
end Ring
section DivisionRing
variable {F : Type*} [DivisionRing F] (v : Valuation F ℤᵐ⁰)
private theorem ordSet_nonempty {f : F} (hf : ord v f ≠ 0) :
    {n : ℕ | 0 < n ∧ ∃ g : F, ord v g = n}.Nonempty := by
  rcases lt_or_gt_of_ne hf with h | h
  · exact ⟨(-ord v f).toNat, by omega, f⁻¹, by rw [ord_inv]; omega⟩
  · exact ⟨(ord v f).toNat, by omega, f, by omega⟩
theorem ordIndex_pos {f : F} (hf : ord v f ≠ 0) : 0 < ordIndex v :=
  (Nat.sInf_mem (ordSet_nonempty v hf)).1
theorem ordIndex_eq_zero_iff : ordIndex v = 0 ↔ ∀ f : F, ord v f = 0 := by
  refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · by_contra hf
    have := ordIndex_pos v hf
    omega
  · obtain ⟨f, hf⟩ := exists_ord_eq_ordIndex v
    rw [h f] at hf
    omega
theorem ordIndex_dvd_ord (f : F) : (ordIndex v : ℤ) ∣ ord v f := by
  rcases eq_or_ne (ordIndex v) 0 with h | h
  · simp [h, (ordIndex_eq_zero_iff v).mp h f]
  obtain ⟨t, ht⟩ := exists_ord_eq_ordIndex v
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ord_zero] at ht
    omega
  have he : (0 : ℤ) < (ordIndex v : ℤ) := by omega
  refine Int.dvd_of_emod_eq_zero (by_contra fun hr ↦ ?_)
  have hr0 : 0 < ord v f % (ordIndex v : ℤ) :=
    lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (Ne.symm hr)
  have hrlt : ord v f % (ordIndex v : ℤ) < (ordIndex v : ℤ) := Int.emod_lt_of_pos _ he
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [ord_zero] at hr0
    simp at hr0
  have hord : ord v (f / t ^ (ord v f / (ordIndex v : ℤ))) = ord v f % (ordIndex v : ℤ) := by
    rw [ord_div_zpow v hf0 ht0, ht, Int.emod_def]
    ring
  have := ordIndex_le v (n := (ord v f % (ordIndex v : ℤ)).toNat) (by omega)
    (f := f / t ^ (ord v f / (ordIndex v : ℤ))) (by rw [hord]; omega)
  omega
theorem ordIndex_eq_mul_of_forall_ord_eq (w : Valuation F ℤᵐ⁰) {e : ℕ}
    (hord : ∀ f : F, ord v f = e * ord w f) : ordIndex v = e * ordIndex w := by
  apply Nat.dvd_antisymm
  · obtain ⟨f, hf⟩ := exists_ord_eq_ordIndex w
    have h := ordIndex_dvd_ord v f
    rw [hord, hf, ← Nat.cast_mul] at h
    exact Int.natCast_dvd_natCast.mp h
  · obtain ⟨f, hf⟩ := exists_ord_eq_ordIndex v
    have h := mul_dvd_mul_left (e : ℤ) (ordIndex_dvd_ord w f)
    rw [← hord, hf, ← Nat.cast_mul] at h
    exact Int.natCast_dvd_natCast.mp h
theorem ordIndex_ne_zero_of_isNontrivial [v.IsNontrivial] : ordIndex v ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := ‹v.IsNontrivial›.exists_val_nontrivial
  have hxne : x ≠ 0 := fun h ↦ hx0 (by simp [h])
  refine fun h ↦ hx1 ?_
  have hord := (ordIndex_eq_zero_iff v).mp h x
  rwa [ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr hxne), neg_zero,
    WithZero.exp_zero] at hord
end DivisionRing
end OrdIndex
section Normalization
section DivisionRing
variable {F : Type*} [DivisionRing F] (v : Valuation F ℤᵐ⁰)
private theorem ediv_ordIndex_mono {a b : ℤ} (h : a ≤ b) :
    a / (ordIndex v : ℤ) ≤ b / (ordIndex v : ℤ) := by
  rcases eq_or_ne (ordIndex v) 0 with h0 | h0
  · simp [h0]
  · exact Int.ediv_le_ediv (by omega) h
open scoped Classical in
noncomputable def normalization : Valuation F ℤᵐ⁰ where
  toFun f := if f = 0 then 0 else WithZero.exp (-(ord v f / (ordIndex v : ℤ)))
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    have hfg : f * g ≠ 0 := mul_ne_zero hf hg
    rw [ord_mul v (v.ne_zero_iff.mpr hf) (v.ne_zero_iff.mpr hg),
      Int.add_ediv_of_dvd_left (ordIndex_dvd_ord v f), neg_add,
      WithZero.exp_add]
    simp [hf, hg, hfg]
  map_add_le_max' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rcases eq_or_ne (f + g) 0 with h0 | h0
    · simp [h0]
    have hmin := min_ord_le_ord_add v (v.ne_zero_iff.mpr h0)
    simp only [hf, hg, h0, ite_false]
    rcases le_total (ord v f) (ord v g) with h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [WithZero.exp_le_exp, neg_le_neg_iff]
      refine ediv_ordIndex_mono v ?_
      rw [← min_eq_left h]
      exact hmin
    · refine le_trans ?_ (le_max_right _ _)
      rw [WithZero.exp_le_exp, neg_le_neg_iff]
      refine ediv_ordIndex_mono v ?_
      rw [← min_eq_right h]
      exact hmin
theorem normalization_apply {f : F} (hf : f ≠ 0) :
    normalization v f = WithZero.exp (-(ord v f / (ordIndex v : ℤ))) := by
  classical
  simp only [normalization, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hf,
    ite_false]
@[simp]
theorem ord_normalization (f : F) : ord (normalization v) f = ord v f / (ordIndex v : ℤ) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [ord_def, normalization_apply v hf, WithZero.log_exp, neg_neg]
theorem ord_normalization_mul_ordIndex (f : F) :
    ord (normalization v) f * (ordIndex v : ℤ) = ord v f := by
  rw [ord_normalization]
  exact Int.ediv_mul_cancel (ordIndex_dvd_ord v f)
theorem ord_normalization_nonneg_iff {f : F} : 0 ≤ ord (normalization v) f ↔ 0 ≤ ord v f := by
  rcases eq_or_ne (ordIndex v) 0 with h | h
  · simp [h, (ordIndex_eq_zero_iff v).mp h f]
  · rw [← ord_normalization_mul_ordIndex v f]
    exact (mul_nonneg_iff_of_pos_right (by omega)).symm
theorem isEquiv_normalization : (normalization v).IsEquiv v := by
  rw [isEquiv_iff_val_le_one]
  intro f
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  simpa only [ord_def, neg_nonneg,
    WithZero.log_le_iff_le_exp ((normalization v).ne_zero_iff.mpr hf),
    WithZero.log_le_iff_le_exp (v.ne_zero_iff.mpr hf), WithZero.exp_zero]
    using ord_normalization_nonneg_iff v (f := f)
@[simp]
theorem normalization_eq_self_of_surjective (hv : Function.Surjective v) : normalization v = v := by
  ext f
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [normalization_apply v hf, ordIndex_eq_one_of_surjective v hv, Nat.cast_one, Int.ediv_one,
      ← valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf)]
theorem normalization_surjective (hv : ordIndex v ≠ 0) :
    Function.Surjective (normalization v) := by
  obtain ⟨t, ht⟩ := exists_ord_eq_ordIndex v
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ord_zero] at ht
    omega
  have he : (ordIndex v : ℤ) ≠ 0 := by exact_mod_cast hv
  apply surjective_of_map_eq_exp_neg_one (normalization v) (t := t)
  rw [normalization_apply v ht0, ht, Int.ediv_self he]
theorem IsTrivialOn.normalization {A : Type*} [CommSemiring A] [Algebra A F]
    [v.IsTrivialOn A] : (Valuation.normalization v).IsTrivialOn A :=
  (isEquiv_normalization v).symm.isTrivialOn inferInstance
end DivisionRing
section Field
variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
@[simp]
theorem valuationSubring_normalization :
    (normalization v).valuationSubring = v.valuationSubring :=
  (isEquiv_iff_valuationSubring _ _).mp (isEquiv_normalization v)
end Field
end Normalization
end Valuation
end
end

-- TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
section
section
open scoped WithZero
open IsDedekindDomain
namespace Valuation
variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {w : Valuation K ℤᵐ⁰}
section Comparison
variable [IsFractionRing R K]
theorem eq_valuation_of_forall_mem_asIdeal_iff [IsDedekindDomain R] {𝔭 : HeightOneSpectrum R}
    (hw : Function.Surjective w) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1)
    (h𝔭 : ∀ r : R, r ∈ 𝔭.asIdeal ↔ w (algebraMap R K r) < 1) :
    𝔭.valuation K = w := by
  have hone : ∀ r : R, 𝔭.valuation K (algebraMap R K r) = 1 ↔ w (algebraMap R K r) = 1 := by
    intro r
    rw [𝔭.valuation_eq_one_iff_notMem, h𝔭 r]
    exact ⟨fun h ↦ le_antisymm (hR r) (not_lt.mp h), fun h ↦ by simp [h]⟩
  refine eq_of_isEquiv_of_surjective (𝔭.valuation_surjective K) hw
    (isEquiv_iff_val_le_one.mpr fun {x} ↦ ?_)
  obtain ⟨n, d, hnd | hnd⟩ := 𝔭.exists_primeCompl_mul_eq_or_mul_eq x
  ·
    have hd : 𝔭.valuation K (algebraMap R K (d : R)) = 1 :=
      𝔭.valuation_eq_one_iff_notMem.mpr d.2
    have h₁ : 𝔭.valuation K x = 𝔭.valuation K (algebraMap R K n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h₂ : w x = w (algebraMap R K n) := by
      rw [← hnd, w.map_mul, (hone (d : R)).mp hd, mul_one]
    exact iff_of_true (h₁ ▸ 𝔭.valuation_le_one n) (h₂ ▸ hR n)
  ·
    have key : ∀ v : Valuation K ℤᵐ⁰, v (algebraMap R K n) ≤ 1 →
        v (algebraMap R K (d : R)) = 1 → (v x ≤ 1 ↔ v (algebraMap R K n) = 1) := by
      intro v hvn hvd
      have hx : v x * v (algebraMap R K n) = 1 := by rw [← v.map_mul, hnd, hvd]
      refine ⟨fun hle ↦ ?_, fun hn ↦ le_of_eq (by rwa [hn, mul_one] at hx)⟩
      by_contra hne
      have hlt : v x * v (algebraMap R K n) < 1 :=
        calc v x * v (algebraMap R K n) ≤ 1 * v (algebraMap R K n) := mul_le_mul_left hle _
          _ = v (algebraMap R K n) := one_mul _
          _ < 1 := lt_of_le_of_ne hvn hne
      exact absurd hx hlt.ne
    have hd : 𝔭.valuation K (algebraMap R K (d : R)) = 1 :=
      𝔭.valuation_eq_one_iff_notMem.mpr d.2
    rw [key _ (𝔭.valuation_le_one n) hd, key _ (hR n) ((hone (d : R)).mp hd), hone n]
@[simp]
theorem valuation_heightOneSpectrum [IsDedekindDomain R] (hw : Function.Surjective w)
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    haveI := isNontrivial_of_surjective hw
    (heightOneSpectrum R w hR).valuation K = w :=
  haveI := isNontrivial_of_surjective hw
  eq_valuation_of_forall_mem_asIdeal_iff hw hR fun _ ↦ by
    rw [asIdeal_heightOneSpectrum, mem_centerIdeal]
theorem eq_heightOneSpectrum [IsDedekindDomain R] {𝔮 : HeightOneSpectrum R}
    (hw : Function.Surjective w) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1)
    (h : 𝔮.valuation K = w) :
    haveI := isNontrivial_of_surjective hw
    𝔮 = heightOneSpectrum R w hR :=
  HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := K)
    (by rw [h, valuation_heightOneSpectrum hw hR])
variable (R) in
theorem existsUnique_heightOneSpectrum_valuation_eq [IsDedekindDomain R]
    (hw : Function.Surjective w) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    ∃! 𝔭 : HeightOneSpectrum R, 𝔭.valuation K = w :=
  haveI := isNontrivial_of_surjective hw
  ⟨heightOneSpectrum R w hR, valuation_heightOneSpectrum hw hR,
    fun _ h ↦ eq_heightOneSpectrum hw hR h⟩
variable (R) in
theorem exists_heightOneSpectrum_isEquiv_of_le_one [IsDedekindDomain R]
    (u : Valuation K ℤᵐ⁰) [u.IsNontrivial]
    (hR : ∀ r : R, u (algebraMap R K r) ≤ 1) :
    ∃ 𝔭 : HeightOneSpectrum R, (𝔭.valuation K).IsEquiv u ∧
      ∀ r : R, r ∈ 𝔭.asIdeal ↔ u (algebraMap R K r) < 1 := by
  have hEq : (normalization u).IsEquiv u := isEquiv_normalization u
  have hsurj : Function.Surjective (normalization u) :=
    normalization_surjective u (ordIndex_ne_zero_of_isNontrivial u)
  have hRw : ∀ r : R, normalization u (algebraMap R K r) ≤ 1 :=
    fun r ↦ hEq.le_one_iff_le_one.mpr (hR r)
  have : (normalization u).IsNontrivial := isNontrivial_of_surjective hsurj
  refine ⟨heightOneSpectrum R (normalization u) hRw, ?_, fun r ↦ ?_⟩
  · rw [valuation_heightOneSpectrum hsurj hRw]
    exact hEq
  · rw [asIdeal_heightOneSpectrum, mem_centerIdeal]
    simpa using hEq.lt_iff_lt (x := algebraMap R K r) (y := 1)
end Comparison
end Valuation
section ValueGroup
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
namespace IsDedekindDomain.HeightOneSpectrum
theorem neg_log_valuation_eq_one_iff (v : HeightOneSpectrum R) (x : K) :
    -WithZero.log (v.valuation K x) = 1 ↔
      v.valuation K x = (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) := by
  constructor
  · intro h
    have hlog : WithZero.log (v.valuation K x) = -1 := (neg_eq_iff_eq_neg).mp h
    have hx : v.valuation K x ≠ 0 := by
      intro hx0
      rw [hx0] at hlog
      simp at hlog
    calc v.valuation K x = WithZero.exp (WithZero.log (v.valuation K x)) :=
        (WithZero.exp_log hx).symm
      _ = WithZero.exp (-1) := by rw [hlog]
  · intro h
    rw [h, WithZero.log_exp, neg_neg]
theorem algebraMap_mem_maximalIdeal_valuationSubring_iff (v : HeightOneSpectrum R)
    [Algebra R (v.valuation K).valuationSubring]
    [IsScalarTower R (v.valuation K).valuationSubring K] (r : R) :
    algebraMap R (v.valuation K).valuationSubring r ∈ IsLocalRing.maximalIdeal _ ↔
      r ∈ v.asIdeal := by
  rw [Valuation.mem_maximalIdeal_iff, ← ValuationSubring.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, v.valuation_lt_one_iff_mem]
variable (v : HeightOneSpectrum R)
instance isLocalization_valuationSubring
    [Algebra R (v.valuation K).valuationSubring]
    [IsScalarTower R (v.valuation K).valuationSubring K] :
    IsLocalization.AtPrime (v.valuation K).valuationSubring v.asIdeal := by
  let e : valuationSubringAtPrime K v ≃ₐ[R] (v.valuation K).valuationSubring :=
    { RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
        (v.valuationSubringAtPrime_eq_valuationSubring (K := K))) with
      commutes' := fun r ↦ by
        apply Subtype.ext
        exact (IsScalarTower.algebraMap_apply R (valuationSubringAtPrime K v) K r).symm.trans
          (IsScalarTower.algebraMap_apply R (v.valuation K).valuationSubring K r) }
  exact IsLocalization.isLocalization_of_algEquiv v.asIdeal.primeCompl e
instance finite_residueField_valuationSubring
    [Algebra R (v.valuation K).valuationSubring]
    [IsScalarTower R (v.valuation K).valuationSubring K] [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.valuation K).valuationSubring) :=
  Finite.of_equiv (R ⧸ v.asIdeal)
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
      (v.valuation K).valuationSubring).toEquiv
end IsDedekindDomain.HeightOneSpectrum
end ValueGroup
namespace IsDedekindDomain.HeightOneSpectrum
variable (k : Type*) (F : Type*) {R : Type*} [Semifield k] [Field F] [CommRing R]
  [IsDedekindDomain R] [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F]
  [IsScalarTower k R F]
instance isTrivialOn_valuation (p : HeightOneSpectrum R) :
    (p.valuation F).IsTrivialOn k where
  eq_one c hc := by
    rw [IsScalarTower.algebraMap_apply k R F, valuation_eq_one_iff_notMem]
    exact Ideal.notMem_of_isUnit _ ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k R))
end IsDedekindDomain.HeightOneSpectrum
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)
theorem intValuation_eq_exp_neg_one_of_mem_of_notMem_sq {r : R} (hr : r ∈ v.asIdeal)
    (hr2 : r ∉ v.asIdeal ^ 2) : v.intValuation r = WithZero.exp (-1) := by
  have h1 := (v.intValuation_le_pow_iff_mem r 1).mpr (by rwa [pow_one])
  have h2 := mt (v.intValuation_le_pow_iff_mem r 2).mp hr2
  have hne : v.intValuation r ≠ 0 :=
    v.intValuation_ne_zero r fun h0 ↦ hr2 (h0 ▸ Ideal.zero_mem _)
  rw [← WithZero.exp_log hne, WithZero.exp_le_exp] at h1 h2
  rw [← WithZero.exp_log hne, WithZero.exp_inj]
  push_cast at h1 h2
  omega
theorem exists_mem_intValuation_eq_exp_neg_one {s : Set R} (hs : Ideal.span s = v.asIdeal) :
    ∃ r ∈ s, v.intValuation r = WithZero.exp (-1) := by
  by_contra! h
  have hle : v.asIdeal ≤ v.asIdeal ^ 2 := by
    refine hs.symm.trans_le (Ideal.span_le.mpr fun r hr ↦ ?_)
    by_contra hr2
    exact h r hr (v.intValuation_eq_exp_neg_one_of_mem_of_notMem_sq (hs ▸ Ideal.subset_span hr)
      hr2)
  exact (Ideal.pow_succ_lt_pow v.ne_bot 1).not_ge (by rwa [pow_one])
theorem exp_neg_one_le_intValuation_of_squarefree [IsPrincipalIdealRing R] {r : R}
    (hr : Squarefree r) : WithZero.exp (-1) ≤ v.intValuation r := by
  apply (v.exp_le_intValuation_iff_emultiplicity_le (n := 1)).mpr
  have hsf : Squarefree (Ideal.span ({r} : Set R)) := Ideal.squarefree_span_singleton.mpr hr
  exact ((squarefree_iff_emultiplicity_le_one _).mp hsf v.asIdeal).resolve_right
    fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp h)
theorem ne_zero_of_span_singleton_eq_pow {r : R} {n : ℕ} (h : Ideal.span {r} = v.asIdeal ^ n) :
    r ≠ 0 := fun hr ↦
  pow_ne_zero n v.ne_bot (h ▸ Ideal.span_singleton_eq_bot.mpr hr)
theorem intValuation_eq_exp_neg_of_span_singleton_eq_pow {r : R} {n : ℕ}
    (h : Ideal.span {r} = v.asIdeal ^ n) : v.intValuation r = WithZero.exp (-(n : ℤ)) := by
  refine le_antisymm ((v.intValuation_le_pow_iff_dvd r n).mpr (h ▸ dvd_rfl)) ?_
  rw [v.exp_le_intValuation_iff_emultiplicity_le, h, emultiplicity_pow_self_of_prime v.prime]
theorem intValuation_eq_one_of_span_singleton_eq_pow {w : HeightOneSpectrum R} (hvw : v ≠ w)
    {r : R} {n : ℕ} (h : Ideal.span {r} = w.asIdeal ^ n) : v.intValuation r = 1 := by
  rw [intValuation_eq_one_iff]
  intro hr
  have hle : w.asIdeal ^ n ≤ v.asIdeal := h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hr
  exact hvw (HeightOneSpectrum.ext
    (w.isMaximal.eq_of_le v.isPrime.ne_top (v.isPrime.le_of_pow_le hle)).symm)
open Classical in
theorem intValuation_prod_pow_of_span_singleton_eq_pow {P : Finset (HeightOneSpectrum R)} {h : ℕ}
    {π : HeightOneSpectrum R → R} (hπ : ∀ w ∈ P, Ideal.span {π w} = w.asIdeal ^ h)
    (k : HeightOneSpectrum R → ℕ) :
    v.intValuation (∏ w ∈ P, π w ^ k w) =
      if v ∈ P then WithZero.exp (-(h * k v : ℤ)) else 1 := by
  rw [map_prod]
  split_ifs with hv
  · rw [Finset.prod_eq_single_of_mem v hv fun w hw hwv ↦ by
      rw [map_pow, v.intValuation_eq_one_of_span_singleton_eq_pow (Ne.symm hwv) (hπ w hw),
        one_pow]]
    rw [map_pow, v.intValuation_eq_exp_neg_of_span_singleton_eq_pow (hπ v hv),
      ← WithZero.exp_nsmul]
    congr 1
    simp only [smul_neg, nsmul_eq_mul]
    ring
  · refine Finset.prod_eq_one fun w hw ↦ ?_
    rw [map_pow, v.intValuation_eq_one_of_span_singleton_eq_pow (by rintro rfl; exact hv hw)
      (hπ w hw), one_pow]
end IsDedekindDomain.HeightOneSpectrum
namespace IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
theorem dvd_iff_forall_intValuation_le {a b : R} (ha : a ≠ 0) :
    a ∣ b ↔ ∀ v : HeightOneSpectrum R, v.intValuation b ≤ v.intValuation a := by
  refine ⟨fun ⟨c, hc⟩ v ↦ ?_, fun h ↦ ?_⟩
  · rw [hc, map_mul]
    exact mul_le_of_le_one_right' (v.intValuation_le_one c)
  · let K := FractionRing R
    have ha' : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
    obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
      (algebraMap R K b / algebraMap R K a) fun v ↦ by
        rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap]
        exact div_le_one_of_le₀ (h v) zero_le
    refine ⟨c, IsFractionRing.injective R K ?_⟩
    rw [map_mul, hc, mul_div_cancel₀ _ ha']
end IsDedekindDomain
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Adic
section
section
noncomputable section
open scoped WithZero
open IsDedekindDomain
namespace TauCeti
universe u v w
variable (k : Type u) (F : Type v) {R : Type w} [Field k] [Field F] [CommRing R]
  [IsDedekindDomain R] [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F]
  [IsScalarTower k R F]
namespace Place
def ofPrime (p : HeightOneSpectrum R) : Place k F where
  valuation := p.valuation F
  valuation_surjective := p.valuation_surjective F
  isTrivialOn := inferInstance
@[simp]
theorem valuation_ofPrime (p : HeightOneSpectrum R) : (ofPrime k F p).valuation = p.valuation F :=
  (rfl)
variable (p : HeightOneSpectrum R)
theorem integers_ofPrime :
    (ofPrime k F p).integers = HeightOneSpectrum.valuationSubringAtPrime F p := by
  rw [integers_def, valuation_ofPrime,
    HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
theorem ofPrime_injective : Function.Injective (ofPrime k F (R := R)) := fun p q h => by
  refine HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F) ?_
  rw [← valuation_ofPrime k F p, ← valuation_ofPrime k F q, h]
theorem algebraMap_mem_integers_ofPrime (r : R) : algebraMap R F r ∈ (ofPrime k F p).integers :=
  ((ofPrime k F p).mem_integers_iff).mpr (by rw [valuation_ofPrime]; exact p.valuation_le_one r)
theorem valuation_ofPrime_algebraMap (r : R) :
    (ofPrime k F p).valuation (algebraMap R F r) = p.intValuation r := by
  rw [valuation_ofPrime, HeightOneSpectrum.valuation_of_algebraMap]
theorem valuation_ofPrime_algebraMap_lt_one_iff {r : R} :
    (ofPrime k F p).valuation (algebraMap R F r) < 1 ↔ r ∈ p.asIdeal := by
  rw [valuation_ofPrime, HeightOneSpectrum.valuation_lt_one_iff_mem]
theorem ord_ofPrime_algebraMap_nonneg (r : R) : 0 ≤ (ofPrime k F p).ord (algebraMap R F r) :=
  ((ofPrime k F p).mem_integers_iff_ord_nonneg).mp (algebraMap_mem_integers_ofPrime k F p r)
theorem ord_ofPrime_algebraMap_pos_iff_mem {r : R} (hr : r ≠ 0) :
    0 < (ofPrime k F p).ord (algebraMap R F r) ↔ r ∈ p.asIdeal := by
  have hr' : algebraMap R F r ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hr
  rw [← (ofPrime k F p).valuation_lt_one_iff_ord_pos hr',
    valuation_ofPrime_algebraMap_lt_one_iff]
theorem ord_ofPrime_algebraMap {r : R} (hr : r ≠ 0) :
    (ofPrime k F p).ord (algebraMap R F r) = multiplicity p.asIdeal (Ideal.span {r}) := by
  have hr' : algebraMap R F r ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hr
  rw [(ofPrime k F p).ord_eq_iff_valuation_eq_exp_neg hr', valuation_ofPrime_algebraMap,
    p.intValuation_eq_exp_neg_multiplicity hr]
theorem isUniformizer_ofPrime_algebraMap {π : R} (h : p.asIdeal = Ideal.span {π}) :
    (ofPrime k F p).valuation.IsUniformizer (algebraMap R F π) := by
  have hπ : π ≠ 0 := by
    rintro rfl
    exact p.ne_bot (by simp [h])
  have hπ' : algebraMap R F π ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hπ
  rw [isUniformizer_iff_ord_eq_one, (ofPrime k F p).ord_eq_iff_valuation_eq_exp_neg hπ',
    valuation_ofPrime_algebraMap, p.intValuation_singleton hπ h]
instance : Algebra R (ofPrime k F p).integers :=
  ((algebraMap R F).codRestrict _ (algebraMap_mem_integers_ofPrime k F p)).toAlgebra
instance : IsScalarTower R (ofPrime k F p).integers F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : IsScalarTower k R (ofPrime k F p).integers :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply k R F c)
instance : IsLocalization.AtPrime ((ofPrime k F p).integers) p.asIdeal := by
  have hloc (O : ValuationSubring F) [Algebra R O] [IsScalarTower R O F]
      (hO : O = (p.valuation F).valuationSubring) : IsLocalization.AtPrime O p.asIdeal := by
    subst O
    exact HeightOneSpectrum.isLocalization_valuationSubring (K := F) p
  exact hloc _ (by rw [integers_def, valuation_ofPrime])
variable {k F p}
@[simp]
theorem algebraMap_residueField_ofPrime_eq_zero_iff {r : R} :
    algebraMap R (ofPrime k F p).ResidueField r = 0 ↔ r ∈ p.asIdeal := by
  rw [algebraMap_residueField, IsLocalRing.residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff ((ofPrime k F p).integers) p.asIdeal r
variable (k F p)
def quotientAlgEquivResidueFieldOfPrime : (R ⧸ p.asIdeal) ≃ₐ[k] (ofPrime k F p).ResidueField :=
  haveI := p.isMaximal
  AlgEquiv.ofRingEquiv (f := (IsLocalization.AtPrime.equivQuotMaximalIdeal p.asIdeal
    ((ofPrime k F p).integers)).toRingEquiv) (fun c => by
      have h1 : (algebraMap k (R ⧸ p.asIdeal)) c =
          Ideal.Quotient.mk p.asIdeal (algebraMap k R c) := rfl
      rw [h1]
      refine (IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk p.asIdeal
        ((ofPrime k F p).integers) (algebraMap k R c)).trans ?_
      rw [← IsScalarTower.algebraMap_apply k R ((ofPrime k F p).integers)]
      rfl)
@[simp]
theorem quotientAlgEquivResidueFieldOfPrime_mk (r : R) :
    quotientAlgEquivResidueFieldOfPrime k F p (Ideal.Quotient.mk p.asIdeal r) =
      algebraMap R (ofPrime k F p).ResidueField r := by
  have := p.isMaximal
  rw [← Ideal.Quotient.algebraMap_eq]
  exact IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk p.asIdeal
    ((ofPrime k F p).integers) r
theorem degree_ofPrime : (ofPrime k F p).degree = Module.finrank k (R ⧸ p.asIdeal) := by
  rw [degree_eq_finrank, ← (quotientAlgEquivResidueFieldOfPrime k F p).toLinearEquiv.finrank_eq]
instance finiteDimensional_residueField_ofPrime [Module.Finite k (R ⧸ p.asIdeal)] :
    Module.Finite k (ofPrime k F p).ResidueField :=
  Module.Finite.equiv (quotientAlgEquivResidueFieldOfPrime k F p).toLinearEquiv
end Place
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.AffineModel.Place
section
section
open IsDedekindDomain
namespace TauCeti
namespace Place
universe u v w
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] (P : Place k F)
section Integers
theorem adjoin_le_integers_iff {x : F} :
    (∀ y ∈ Algebra.adjoin k ({x} : Set F), y ∈ P.integers) ↔ x ∈ P.integers :=
  ⟨fun h ↦ h x (Algebra.self_mem_adjoin_singleton k x), fun hx _ hy ↦
    Algebra.adjoin_le (S := Subalgebra.mk P.integers.toSubring.toSubsemiring
      P.algebraMap_mem_integers) (Set.singleton_subset_iff.mpr (by simpa using hx)) hy⟩
theorem mem_integers_of_isIntegral_adjoin {x : F} (hx : x ∈ P.integers) {y : F}
    (hy : IsIntegral (Algebra.adjoin k ({x} : Set F)) y) : y ∈ P.integers :=
  P.mem_integers_of_isIntegral
    (fun r ↦ P.adjoin_le_integers_iff.mpr hx r.1 r.2) hy
end Integers
section AffineModel
variable {R : Type w} [CommRing R] [Algebra R F] [IsFractionRing R F]
section Center
variable (hR : ∀ r : R, algebraMap R F r ∈ P.integers)
include hR
def center : HeightOneSpectrum R :=
  P.valuation.heightOneSpectrum R fun r ↦ P.mem_integers_iff.mp (hR r)
@[simp]
theorem mem_center_asIdeal {r : R} :
    r ∈ (P.center hR).asIdeal ↔ P.valuation (algebraMap R F r) < 1 := by
  rw [center, Valuation.asIdeal_heightOneSpectrum, Valuation.mem_centerIdeal]
theorem mem_center_asIdeal_iff_ord_pos {r : R} (hr : r ≠ 0) :
    r ∈ (P.center hR).asIdeal ↔ 0 < P.ord (algebraMap R F r) := by
  have hr' : algebraMap R F r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr
  rw [mem_center_asIdeal, P.valuation_eq_exp_neg_ord hr', ← WithZero.exp_zero (M := ℤ),
    WithZero.exp_lt_exp]
  omega
theorem comap_center_asIdeal {B : Type*} [CommRing B] [Algebra B F] [IsFractionRing B F]
    [Algebra R B] [IsScalarTower R B F] (hB : ∀ b : B, algebraMap B F b ∈ P.integers) :
    (P.center hB).asIdeal.comap (algebraMap R B) = (P.center hR).asIdeal := by
  ext r
  rw [Ideal.mem_comap, mem_center_asIdeal, mem_center_asIdeal, IsScalarTower.algebraMap_apply R B F]
section Dedekind
variable [IsDedekindDomain R]
@[simp]
theorem valuation_center : (P.center hR).valuation F = P.valuation :=
  Valuation.valuation_heightOneSpectrum P.valuation_surjective _
theorem ord_algebraMap_eq_multiplicity_center {r : R} (hr : r ≠ 0) :
    P.ord (algebraMap R F r) = multiplicity (P.center hR).asIdeal (Ideal.span {r}) := by
  have hr' : algebraMap R F r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr
  rw [P.ord_eq_iff_valuation_eq_exp_neg hr', ← P.valuation_center hR,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hr]
theorem eq_center {𝔭 : HeightOneSpectrum R} (h : 𝔭.valuation F = P.valuation) :
    𝔭 = P.center hR :=
  Valuation.eq_heightOneSpectrum P.valuation_surjective _ h
theorem existsUnique_valuation_eq :
    ∃! 𝔭 : HeightOneSpectrum R, 𝔭.valuation F = P.valuation :=
  Valuation.existsUnique_heightOneSpectrum_valuation_eq R P.valuation_surjective
    fun r ↦ P.mem_integers_iff.mp (hR r)
theorem valuationSubringAtPrime_eq_integers :
    HeightOneSpectrum.valuationSubringAtPrime F (P.center hR) = P.integers := by
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, P.valuation_center hR]
  exact SetLike.ext fun _ ↦ P.mem_integers_iff.symm
theorem center_injective {Q : Place k F} (hQ : ∀ r : R, algebraMap R F r ∈ Q.integers)
    (h : P.center hR = Q.center hQ) : P = Q :=
  Place.ext (by rw [← P.valuation_center hR, ← Q.valuation_center hQ, h])
end Dedekind
end Center
variable [IsDedekindDomain R]
theorem existsUnique_valuation_eq_of_isIntegral_adjoin {x : F} (hx : x ∈ P.integers)
    (hint : ∀ r : R, IsIntegral (Algebra.adjoin k ({x} : Set F)) (algebraMap R F r)) :
    ∃! 𝔭 : HeightOneSpectrum R, 𝔭.valuation F = P.valuation :=
  P.existsUnique_valuation_eq fun r ↦ P.mem_integers_of_isIntegral_adjoin hx (hint r)
end AffineModel
end Place
end TauCeti
end
end
