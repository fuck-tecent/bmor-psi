import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Order.Preorder.Finsupp
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Data.Int.WithZero
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T05
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T04

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
-- Authors include Axiom Math
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.WeilDivisor.Order
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable {X Y : Type*}
lemma le_iff {D E : WeilDivisor X} : D ≤ E ↔ ∀ x, coeff D x ≤ coeff E x :=
  Finsupp.le_def
lemma coeff_le_coeff {D E : WeilDivisor X} (h : D ≤ E) (x : X) : coeff D x ≤ coeff E x :=
  le_iff.mp h x
lemma zsmul_ofPoint_lt_zero (x : X) {n : ℤ} (hn : n < 0) : n • ofPoint x < 0 := by
  rw [← single_eq_zsmul_ofPoint]
  exact lt_of_le_of_ne (Finsupp.single_nonpos.mpr hn.le)
    (mt Finsupp.single_eq_zero.mp hn.ne)
lemma isEffective_iff_zero_le {D : WeilDivisor X} : IsEffective D ↔ 0 ≤ D := by
  rw [isEffective_iff, le_iff]
  simp
lemma zero_le_ofPoint (x : X) : 0 ≤ ofPoint x :=
  isEffective_iff_zero_le.mp (isEffective_ofPoint x)
lemma le_add_ofPoint (D : WeilDivisor X) (x : X) : D ≤ D + ofPoint x :=
  le_add_of_nonneg_right (zero_le_ofPoint x)
lemma mem_effectiveSubmonoid_iff_zero_le {D : WeilDivisor X} :
    D ∈ effectiveSubmonoid X ↔ 0 ≤ D := by
  rw [mem_effectiveSubmonoid, isEffective_iff_zero_le]
lemma le_iff_isEffective_sub {D E : WeilDivisor X} : D ≤ E ↔ IsEffective (E - D) := by
  rw [isEffective_iff_zero_le, sub_nonneg]
@[simp]
lemma coeff_sup (D E : WeilDivisor X) (x : X) :
    coeff (D ⊔ E) x = coeff D x ⊔ coeff E x :=
  Finsupp.sup_apply D E x
@[simp]
lemma coeff_inf (D E : WeilDivisor X) (x : X) :
    coeff (D ⊓ E) x = coeff D x ⊓ coeff E x :=
  Finsupp.inf_apply D E x
lemma IsEffective.sup {D E : WeilDivisor X} (hD : IsEffective D) :
    IsEffective (D ⊔ E) :=
  isEffective_iff_zero_le.mpr
    (le_sup_of_le_left (isEffective_iff_zero_le.mp hD))
lemma IsEffective.inf {D E : WeilDivisor X} (hD : IsEffective D) (hE : IsEffective E) :
    IsEffective (D ⊓ E) :=
  isEffective_iff_zero_le.mpr
    (le_inf (isEffective_iff_zero_le.mp hD) (isEffective_iff_zero_le.mp hE))
@[simp]
lemma isEffective_inf_iff {D E : WeilDivisor X} :
    IsEffective (D ⊓ E) ↔ IsEffective D ∧ IsEffective E := by
  rw [isEffective_iff_zero_le, isEffective_iff_zero_le, isEffective_iff_zero_le]
  constructor
  · intro h
    exact ⟨le_trans h inf_le_left, le_trans h inf_le_right⟩
  · rintro ⟨hD, hE⟩
    exact le_inf hD hE
lemma sub_inf_inf_sub_inf_eq_zero (D E : WeilDivisor X) : ((D - D ⊓ E) ⊓ (E - D ⊓ E)) = 0 := by
  rw [← inf_sub, sub_self]
@[simp]
lemma coeff_posPart (D : WeilDivisor X) (x : X) : coeff D⁺ x = coeff D x ⊔ 0 := by
  rw [posPart_def, coeff_sup, coeff_zero]
@[simp]
lemma coeff_negPart (D : WeilDivisor X) (x : X) : coeff D⁻ x = -coeff D x ⊔ 0 := by
  rw [negPart_def, coeff_sup, coeff_neg, coeff_zero]
@[simp]
lemma isEffective_posPart (D : WeilDivisor X) : IsEffective D⁺ :=
  isEffective_iff_zero_le.mpr (posPart_nonneg D)
@[simp]
lemma isEffective_negPart (D : WeilDivisor X) : IsEffective D⁻ :=
  isEffective_iff_zero_le.mpr (negPart_nonneg D)
lemma support_posPart_disjoint_negPart (D : WeilDivisor X) :
    Disjoint D⁺.support D⁻.support := by
  rw [Finset.disjoint_left]
  intro x hxp hxn
  rw [Finsupp.mem_support_iff] at hxp hxn
  have hinf : coeff D⁺ x ⊓ coeff D⁻ x = 0 := by
    rw [← coeff_inf, posPart_inf_negPart_eq_zero, coeff_zero]
  rcases le_total (coeff D⁺ x) (coeff D⁻ x) with h | h
  · exact hxp (by rwa [inf_eq_left.mpr h] at hinf)
  · exact hxn (by rwa [inf_eq_right.mpr h] at hinf)
lemma negPart_eq_zero_iff_isEffective {D : WeilDivisor X} : D⁻ = 0 ↔ IsEffective D := by
  rw [negPart_eq_zero, isEffective_iff_zero_le]
lemma posPart_eq_self_iff_isEffective {D : WeilDivisor X} : D⁺ = D ↔ IsEffective D := by
  rw [posPart_eq_self, isEffective_iff_zero_le]
lemma weightedDegree_posPart_sub_weightedDegree_negPart (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D⁺ - weightedDegree w D⁻ = weightedDegree w D := by
  rw [← weightedDegree_sub, posPart_sub_negPart D]
lemma degree_posPart_sub_degree_negPart (D : WeilDivisor X) :
    degree D⁺ - degree D⁻ = degree D := by
  simp only [← weightedDegree_one_eq_degree]
  exact weightedDegree_posPart_sub_weightedDegree_negPart _ D
lemma posPart_pointDifference {x y : X} (h : x ≠ y) : (pointDifference x y)⁺ = ofPoint x := by
  classical
  apply WeilDivisor.ext
  intro z
  rw [coeff_posPart, coeff_pointDifference]
  rcases eq_or_ne z x with rfl | hzx
  · rw [ite_eq_left rfl, ite_eq_right h, coeff_ofPoint_self, sub_zero]
    exact sup_eq_left.mpr zero_le_one
  · rw [ite_eq_right hzx, coeff_ofPoint_of_ne hzx]
    rcases eq_or_ne z y with rfl | hzy
    · rw [ite_eq_left rfl, zero_sub]
      exact sup_eq_right.mpr (neg_nonpos.mpr zero_le_one)
    · rw [ite_eq_right hzy, sub_zero]
      exact sup_idem 0
lemma negPart_pointDifference {x y : X} (h : x ≠ y) : (pointDifference x y)⁻ = ofPoint y := by
  have hneg : -pointDifference x y = pointDifference y x := by
    rw [pointDifference, pointDifference, neg_sub]
  rw [← posPart_neg, hneg, posPart_pointDifference h.symm]
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable {X Y : Type*}
noncomputable section
lemma eq_sum_coeff_smul_ofPoint (D : WeilDivisor X) :
    D = ∑ x ∈ D.support, coeff D x • ofPoint x := by
  simp only [← single_eq_zsmul_ofPoint]
  exact (Finsupp.sum_single D).symm
noncomputable def ofFinsupp (m : X →₀ ℕ) : WeilDivisor X :=
  Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) m
@[simp]
lemma coeff_ofFinsupp (m : X →₀ ℕ) (x : X) :
    coeff (ofFinsupp m : WeilDivisor X) x = m x := by
  simp [ofFinsupp, coeff]
@[simp]
lemma isEffective_ofFinsupp (m : X →₀ ℕ) : IsEffective (ofFinsupp m : WeilDivisor X) := by
  rw [isEffective_iff]
  intro x
  simp
@[simp]
lemma support_ofFinsupp (m : X →₀ ℕ) : (ofFinsupp m : WeilDivisor X).support = m.support :=
  Finsupp.support_mapRange_of_injective (by simp) m Nat.cast_injective
lemma ofFinsupp_eq_sum (m : X →₀ ℕ) :
    ofFinsupp m = ∑ x ∈ m.support, (m x : ℤ) • ofPoint x := by
  conv_lhs => rw [eq_sum_coeff_smul_ofPoint (ofFinsupp m)]
  simp
@[simp]
lemma degree_ofFinsupp (m : X →₀ ℕ) :
    degree (ofFinsupp m : WeilDivisor X) = ∑ x ∈ m.support, (m x : ℤ) := by
  classical
  simp [ofFinsupp_eq_sum]
@[simp]
lemma weightedDegree_ofFinsupp (w : X → ℤ) (m : X →₀ ℕ) :
    weightedDegree w (ofFinsupp m : WeilDivisor X) =
      ∑ x ∈ m.support, (m x : ℤ) * w x := by
  classical
  simp [ofFinsupp_eq_sum, mul_comm]
@[simp]
lemma pushforward_ofFinsupp (f : X → Y) (m : X →₀ ℕ) :
    pushforward f (ofFinsupp m : WeilDivisor X) =
      ∑ x ∈ m.support, (m x : ℤ) • ofPoint (f x) := by
  classical
  rw [ofFinsupp_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, pushforward_ofPoint]
lemma weightedDegree_ofFinsupp_eq_zero_iff_of_pos
    (m : X →₀ ℕ) {w : X → ℤ} (hw : ∀ x ∈ m.support, 0 < w x) :
    weightedDegree w (ofFinsupp m : WeilDivisor X) = 0 ↔ m = 0 := by
  constructor
  · intro hdeg
    have hzero : (ofFinsupp m : WeilDivisor X) = 0 :=
      IsEffective.eq_zero_of_weightedDegree_eq_zero_of_pos_on_support
        (isEffective_ofFinsupp m) (by simpa using hw) hdeg
    ext x
    have hcoeff := congrArg (fun D : WeilDivisor X => coeff D x) hzero
    simpa using hcoeff
  · intro hm
    simp [hm]
lemma ofFinsupp_mem_weightedDegreeZeroSubgroup_iff_of_pos
    (m : X →₀ ℕ) {w : X → ℤ} (hw : ∀ x ∈ m.support, 0 < w x) :
    (ofFinsupp m : WeilDivisor X) ∈ weightedDegreeZeroSubgroup w ↔ m = 0 := by
  rw [mem_weightedDegreeZeroSubgroup, weightedDegree_ofFinsupp_eq_zero_iff_of_pos m hw]
lemma ofFinsupp_mem_degreeZeroSubgroup_iff (m : X →₀ ℕ) :
    (ofFinsupp m : WeilDivisor X) ∈ degreeZeroSubgroup X ↔ m = 0 := by
  rw [mem_degreeZeroSubgroup, ← weightedDegree_one_eq_degree]
  exact weightedDegree_ofFinsupp_eq_zero_iff_of_pos
    (w := fun _ : X => (1 : ℤ)) m (fun _ _ => zero_lt_one)
noncomputable def ofFinsetWithMultiplicity (s : Finset X) (m : X → ℕ) : WeilDivisor X :=
  Finsupp.indicator s (fun x _ => (m x : ℤ))
@[simp]
lemma coeff_ofFinsetWithMultiplicity [DecidableEq X] (s : Finset X) (m : X → ℕ) (x : X) :
    coeff (ofFinsetWithMultiplicity s m : WeilDivisor X) x = if x ∈ s then m x else 0 := by
  simp [ofFinsetWithMultiplicity, coeff, Finsupp.indicator_apply]
lemma ofFinsetWithMultiplicity_eq_sum (s : Finset X) (m : X → ℕ) :
    ofFinsetWithMultiplicity s m = ∑ x ∈ s, (m x : ℤ) • ofPoint x := by
  refine (Finsupp.indicator_eq_sum_single s fun x => (m x : ℤ)).trans ?_
  simp only [single_eq_zsmul_ofPoint]
@[simp]
lemma ofFinsetWithMultiplicity_empty (m : X → ℕ) :
    ofFinsetWithMultiplicity (∅ : Finset X) m = (0 : WeilDivisor X) := by
  simp [ofFinsetWithMultiplicity_eq_sum]
@[simp]
lemma ofFinsetWithMultiplicity_insert [DecidableEq X] {s : Finset X} {x : X}
    (hx : x ∉ s) (m : X → ℕ) :
    ofFinsetWithMultiplicity (insert x s) m =
      (m x : ℤ) • ofPoint x + ofFinsetWithMultiplicity s m := by
  simp [ofFinsetWithMultiplicity_eq_sum, Finset.sum_insert hx]
@[simp]
lemma isEffective_ofFinsetWithMultiplicity (s : Finset X) (m : X → ℕ) :
    IsEffective (ofFinsetWithMultiplicity s m : WeilDivisor X) := by
  classical
  rw [isEffective_iff]
  intro x
  rw [coeff_ofFinsetWithMultiplicity]
  split_ifs <;> simp
lemma ofFinsetWithMultiplicity_mem_effectiveSubmonoid (s : Finset X) (m : X → ℕ) :
    ofFinsetWithMultiplicity s m ∈ effectiveSubmonoid X :=
  (mem_effectiveSubmonoid _).mpr (isEffective_ofFinsetWithMultiplicity s m)
lemma support_ofFinsetWithMultiplicity_subset (s : Finset X) (m : X → ℕ) :
    (ofFinsetWithMultiplicity s m : WeilDivisor X).support ⊆ s :=
  Finsupp.support_indicator_subset s (fun x _ => (m x : ℤ))
lemma mem_support_ofFinsetWithMultiplicity_iff {s : Finset X} {m : X → ℕ} {x : X} :
    x ∈ (ofFinsetWithMultiplicity s m : WeilDivisor X).support ↔ x ∈ s ∧ m x ≠ 0 := by
  classical
  rw [mem_support_iff, coeff_ofFinsetWithMultiplicity]
  by_cases hxs : x ∈ s <;> simp [hxs]
@[simp]
lemma degree_ofFinsetWithMultiplicity (s : Finset X) (m : X → ℕ) :
    degree (ofFinsetWithMultiplicity s m : WeilDivisor X) = ∑ x ∈ s, (m x : ℤ) := by
  classical
  simp [ofFinsetWithMultiplicity_eq_sum]
@[simp]
lemma weightedDegree_ofFinsetWithMultiplicity (w : X → ℤ) (s : Finset X) (m : X → ℕ) :
    weightedDegree w (ofFinsetWithMultiplicity s m : WeilDivisor X) =
      ∑ x ∈ s, (m x : ℤ) * w x := by
  classical
  simp [ofFinsetWithMultiplicity_eq_sum, mul_comm]
@[simp]
lemma pushforward_ofFinsetWithMultiplicity (f : X → Y) (s : Finset X) (m : X → ℕ) :
    pushforward f (ofFinsetWithMultiplicity s m : WeilDivisor X) =
      ∑ x ∈ s, (m x : ℤ) • ofPoint (f x) := by
  classical
  rw [ofFinsetWithMultiplicity_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, pushforward_ofPoint]
lemma weightedDegree_ofFinsetWithMultiplicity_eq_zero_iff_of_pos
    (s : Finset X) {w : X → ℤ} (m : X → ℕ) (hw : ∀ x ∈ s, m x ≠ 0 → 0 < w x) :
    weightedDegree w (ofFinsetWithMultiplicity s m : WeilDivisor X) = 0 ↔
      ∀ x ∈ s, m x = 0 := by
  classical
  constructor
  · intro hdeg x hx
    have hzero : (ofFinsetWithMultiplicity s m : WeilDivisor X) = 0 :=
      IsEffective.eq_zero_of_weightedDegree_eq_zero_of_pos_on_support
        (isEffective_ofFinsetWithMultiplicity s m)
        (fun y hy => by
          obtain ⟨hys, hmy⟩ := mem_support_ofFinsetWithMultiplicity_iff.mp hy
          exact hw y hys hmy)
        hdeg
    have hcoeff := congrArg (fun D : WeilDivisor X => coeff D x) hzero
    simpa [hx] using hcoeff
  · intro hm
    rw [weightedDegree_ofFinsetWithMultiplicity]
    exact Finset.sum_eq_zero fun x hx => by simp [hm x hx]
lemma ofFinsetWithMultiplicity_mem_weightedDegreeZeroSubgroup_iff_of_pos
    (s : Finset X) {w : X → ℤ} (m : X → ℕ) (hw : ∀ x ∈ s, m x ≠ 0 → 0 < w x) :
    (ofFinsetWithMultiplicity s m : WeilDivisor X) ∈ weightedDegreeZeroSubgroup w ↔
      ∀ x ∈ s, m x = 0 := by
  rw [mem_weightedDegreeZeroSubgroup,
    weightedDegree_ofFinsetWithMultiplicity_eq_zero_iff_of_pos s m hw]
lemma ofFinsetWithMultiplicity_mem_degreeZeroSubgroup_iff (s : Finset X) (m : X → ℕ) :
    (ofFinsetWithMultiplicity s m : WeilDivisor X) ∈ degreeZeroSubgroup X ↔
      ∀ x ∈ s, m x = 0 := by
  rw [mem_degreeZeroSubgroup, ← weightedDegree_one_eq_degree]
  exact weightedDegree_ofFinsetWithMultiplicity_eq_zero_iff_of_pos
    (w := fun _ : X => (1 : ℤ)) s m (fun _ _ _ => zero_lt_one)
noncomputable def ofFinset (s : Finset X) : WeilDivisor X :=
  ofFinsetWithMultiplicity s fun _ => 1
lemma ofFinset_eq_sum (s : Finset X) :
    ofFinset s = ∑ x ∈ s, ofPoint x := by
  simpa [ofFinset] using ofFinsetWithMultiplicity_eq_sum s fun _ => 1
@[simp]
lemma ofFinset_empty : ofFinset (∅ : Finset X) = (0 : WeilDivisor X) :=
  ofFinsetWithMultiplicity_empty fun _ => 1
@[simp]
lemma ofFinset_insert [DecidableEq X] {s : Finset X} {x : X} (hx : x ∉ s) :
    ofFinset (insert x s) = ofPoint x + ofFinset s := by
  simpa [ofFinset] using ofFinsetWithMultiplicity_insert hx fun _ => 1
@[simp]
lemma coeff_ofFinset [DecidableEq X] (s : Finset X) (x : X) :
    coeff (ofFinset s : WeilDivisor X) x = if x ∈ s then 1 else 0 := by
  simp [ofFinset]
@[simp]
lemma isEffective_ofFinset (s : Finset X) : IsEffective (ofFinset s : WeilDivisor X) :=
  isEffective_ofFinsetWithMultiplicity s fun _ => 1
lemma ofFinset_mem_effectiveSubmonoid (s : Finset X) :
    ofFinset s ∈ effectiveSubmonoid X :=
  (mem_effectiveSubmonoid _).mpr (isEffective_ofFinset s)
@[simp]
lemma support_ofFinset (s : Finset X) : (ofFinset s : WeilDivisor X).support = s := by
  ext x
  simp only [ofFinset, mem_support_ofFinsetWithMultiplicity_iff]
  simp
@[simp]
lemma degree_ofFinset (s : Finset X) : degree (ofFinset s : WeilDivisor X) = s.card := by
  simp [ofFinset]
@[simp]
lemma weightedDegree_ofFinset (w : X → ℤ) (s : Finset X) :
    weightedDegree w (ofFinset s : WeilDivisor X) = ∑ x ∈ s, w x := by
  simp [ofFinset]
@[simp]
lemma pushforward_ofFinset (f : X → Y) (s : Finset X) :
    pushforward f (ofFinset s : WeilDivisor X) = ∑ x ∈ s, ofPoint (f x) := by
  simp [ofFinset]
lemma ofFinset_mem_weightedDegreeZeroSubgroup_iff_of_pos
    (s : Finset X) {w : X → ℤ} (hw : ∀ x ∈ s, 0 < w x) :
    (ofFinset s : WeilDivisor X) ∈ weightedDegreeZeroSubgroup w ↔ s = ∅ :=
  (ofFinsetWithMultiplicity_mem_weightedDegreeZeroSubgroup_iff_of_pos s (fun _ => 1)
    fun x hx _ => hw x hx).trans (by simp [Finset.eq_empty_iff_forall_notMem])
lemma ofFinset_mem_degreeZeroSubgroup_iff (s : Finset X) :
    (ofFinset s : WeilDivisor X) ∈ degreeZeroSubgroup X ↔ s = ∅ :=
  (ofFinsetWithMultiplicity_mem_degreeZeroSubgroup_iff s fun _ => 1).trans
    (by simp [Finset.eq_empty_iff_forall_notMem])
end
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Basic
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable {X Y : Type*}
variable {d : ℕ}
noncomputable section
abbrev EffectiveDivisorOfDegree (X : Type*) (d : ℕ) : Type _ :=
  {D : WeilDivisor X // IsEffective D ∧ degree D = d}
namespace EffectiveDivisorOfDegree
lemma ext {D E : EffectiveDivisorOfDegree X d} (h : (D : WeilDivisor X) = E) : D = E :=
  Subtype.ext h
abbrev zero (X : Type*) : EffectiveDivisorOfDegree X 0 :=
  ⟨0, isEffective_zero, degree_zero⟩
@[simp]
lemma coe_zero : (zero X : WeilDivisor X) = 0 :=
  rfl
protected def cast {d e : ℕ} (h : d = e) :
    EffectiveDivisorOfDegree X d ≃ EffectiveDivisorOfDegree X e where
  toFun D := ⟨D, D.property.1, D.property.2.trans (by exact_mod_cast h)⟩
  invFun D := ⟨D, D.property.1, D.property.2.trans (by exact_mod_cast h.symm)⟩
@[simp]
lemma cast_rfl (D : EffectiveDivisorOfDegree X d) :
    EffectiveDivisorOfDegree.cast rfl D = D :=
  Subtype.ext rfl
@[simp]
lemma coe_cast {d e : ℕ} (h : d = e) (D : EffectiveDivisorOfDegree X d) :
    (EffectiveDivisorOfDegree.cast h D : WeilDivisor X) = D := by
  subst e
  simp
@[simp]
lemma isEffective (D : EffectiveDivisorOfDegree X d) : IsEffective (D : WeilDivisor X) :=
  D.property.1
@[simp]
lemma degree_eq (D : EffectiveDivisorOfDegree X d) : degree (D : WeilDivisor X) = d :=
  D.property.2
lemma mem_effectiveSubmonoid (D : EffectiveDivisorOfDegree X d) :
    (D : WeilDivisor X) ∈ effectiveSubmonoid X :=
  (WeilDivisor.mem_effectiveSubmonoid _).mpr D.isEffective
abbrev ofFinsupp (m : X →₀ ℕ) (hm : m.sum (fun _ n => n) = d) :
    EffectiveDivisorOfDegree X d :=
  ⟨WeilDivisor.ofFinsupp m, isEffective_ofFinsupp m, by
    rw [degree_ofFinsupp]
    exact_mod_cast hm⟩
@[simp]
lemma coe_ofFinsupp (m : X →₀ ℕ) (hm : m.sum (fun _ n => n) = d) :
    (ofFinsupp m hm : WeilDivisor X) = WeilDivisor.ofFinsupp m :=
  rfl
lemma coeff_ofFinsupp (m : X →₀ ℕ) (hm : m.sum (fun _ n => n) = d) (x : X) :
    coeff (ofFinsupp m hm : WeilDivisor X) x = m x :=
  WeilDivisor.coeff_ofFinsupp m x
abbrev multiplicityFinsupp (D : EffectiveDivisorOfDegree X d) : X →₀ ℕ :=
  Finsupp.ofSupportFinite (fun x => (coeff (D : WeilDivisor X) x).toNat) <|
    (D : WeilDivisor X).support.finite_toSet.subset <| by
      intro x hx
      change x ∈ (D : WeilDivisor X).support
      rw [WeilDivisor.mem_support_iff]
      intro hcoeff
      exact hx (by simp [hcoeff])
@[simp]
lemma multiplicityFinsupp_apply (D : EffectiveDivisorOfDegree X d) (x : X) :
    D.multiplicityFinsupp x = (coeff (D : WeilDivisor X) x).toNat :=
  by
    rw [multiplicityFinsupp, Finsupp.ofSupportFinite_coe]
@[simp]
lemma ofFinsupp_multiplicityFinsupp (D : EffectiveDivisorOfDegree X d) :
    WeilDivisor.ofFinsupp D.multiplicityFinsupp = (D : WeilDivisor X) := by
  apply WeilDivisor.ext
  intro x
  rw [WeilDivisor.coeff_ofFinsupp, multiplicityFinsupp_apply]
  exact Int.toNat_of_nonneg ((isEffective_iff (D : WeilDivisor X)).mp D.property.1 x)
lemma sum_multiplicityFinsupp (D : EffectiveDivisorOfDegree X d) :
    D.multiplicityFinsupp.sum (fun _ n => n) = d := by
  have hcast :
      (D.multiplicityFinsupp.sum fun _ n => (n : ℤ)) = degree (D : WeilDivisor X) := by
    rw [← ofFinsupp_multiplicityFinsupp D, degree_ofFinsupp]
    simp [Finsupp.sum]
  exact_mod_cast hcast.trans D.degree_eq
@[simp]
lemma ofFinsupp_multiplicityFinsupp_eq (D : EffectiveDivisorOfDegree X d) :
    ofFinsupp D.multiplicityFinsupp D.sum_multiplicityFinsupp = D := by
  exact Subtype.ext (ofFinsupp_multiplicityFinsupp D)
@[simp]
lemma multiplicityFinsupp_ofFinsupp (m : X →₀ ℕ) (hm : m.sum (fun _ n => n) = d) :
    (ofFinsupp m hm).multiplicityFinsupp = m := by
  ext x
  simp
abbrev equivFinsupp :
    EffectiveDivisorOfDegree X d ≃ {m : X →₀ ℕ // m.sum (fun _ n => n) = d} where
  toFun D := ⟨D.multiplicityFinsupp, D.sum_multiplicityFinsupp⟩
  invFun m := ofFinsupp m.1 m.2
  left_inv D := by simp
  right_inv m := by
    ext x
    simp
@[simp]
lemma equivFinsupp_apply_coe (D : EffectiveDivisorOfDegree X d) :
    (equivFinsupp D : X →₀ ℕ) = D.multiplicityFinsupp :=
  rfl
@[simp]
lemma equivFinsupp_symm_apply (m : {m : X →₀ ℕ // m.sum (fun _ n => n) = d}) :
    (equivFinsupp.symm m : WeilDivisor X) = WeilDivisor.ofFinsupp m.1 :=
  rfl
section Sym
def ofSym (s : Sym X d) : EffectiveDivisorOfDegree X d :=
  letI := Classical.decEq X
  equivFinsupp.symm (Sym.equivNatSum X d s)
@[simp]
lemma coe_ofSym (s : Sym X d) : (ofSym s : WeilDivisor X) =
      WeilDivisor.ofFinsupp (letI := Classical.decEq X; (Sym.equivNatSum X d s).1) := by
  classical
  rfl
lemma coeff_ofSym (s : Sym X d) (x : X) :
    coeff (ofSym s : WeilDivisor X) x =
      (letI := Classical.decEq X; (s : Multiset X).count x) := by
  classical
  rw [coe_ofSym, WeilDivisor.coeff_ofFinsupp]
  exact_mod_cast Sym.coe_equivNatSum_apply_apply X d s x
def equivSym : EffectiveDivisorOfDegree X d ≃ Sym X d := by
  letI := Classical.decEq X
  exact equivFinsupp.trans (Sym.equivNatSum X d).symm
lemma equivSym_apply (D : EffectiveDivisorOfDegree X d) :
    equivSym D =
      (letI := Classical.decEq X; (Sym.equivNatSum X d).symm (equivFinsupp D)) := by
  classical
  rfl
@[simp]
lemma equivSym_symm_apply (s : Sym X d) :
    (equivSym.symm s : EffectiveDivisorOfDegree X d) = ofSym s := by
  classical
  rfl
@[simp]
lemma ofSym_equivSym (D : EffectiveDivisorOfDegree X d) :
    ofSym (equivSym D) = D := by
  classical
  exact equivSym.left_inv D
@[simp]
lemma equivSym_ofSym (s : Sym X d) :
    equivSym (ofSym s) = s := by
  classical
  exact equivSym.right_inv s
end Sym
abbrev pushforward (f : X → Y) (D : EffectiveDivisorOfDegree X d) :
    EffectiveDivisorOfDegree Y d :=
  ⟨WeilDivisor.pushforward f D, D.isEffective.pushforward f, by
    rw [degree_pushforward, D.degree_eq]⟩
@[simp]
lemma coe_pushforward (f : X → Y) (D : EffectiveDivisorOfDegree X d) :
    (D.pushforward f : WeilDivisor Y) = WeilDivisor.pushforward f D :=
  rfl
@[simp]
lemma pushforward_id (D : EffectiveDivisorOfDegree X d) :
    D.pushforward (fun x : X => x) = D := by
  ext
  rw [coe_pushforward, WeilDivisor.pushforward_id]
  rfl
@[simp]
lemma pushforward_comp {Z : Type*} (g : Y → Z) (f : X → Y) (D : EffectiveDivisorOfDegree X d) :
    (D.pushforward f).pushforward g = D.pushforward (g ∘ f) := by
  ext
  rw [coe_pushforward, coe_pushforward, coe_pushforward, WeilDivisor.pushforward_comp]
  rfl
@[simp]
lemma pushforward_ofFinsupp (f : X → Y) (m : X →₀ ℕ) (hm : m.sum (fun _ n => n) = d) :
    (ofFinsupp m hm).pushforward f = ofFinsupp (m.mapDomain f) (by
      exact (Finsupp.sum_mapDomain_index_addMonoidHom
        (f := f) (s := m) (fun _ : Y => AddMonoidHom.id ℕ)).trans hm) := by
  classical
  apply Subtype.ext
  apply WeilDivisor.ext
  intro y
  rw [coe_pushforward, coe_ofFinsupp, coe_ofFinsupp, WeilDivisor.coeff_pushforward,
    WeilDivisor.coeff_ofFinsupp]
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
@[simp]
lemma multiplicityFinsupp_pushforward (f : X → Y) (D : EffectiveDivisorOfDegree X d) :
    (D.pushforward f).multiplicityFinsupp = D.multiplicityFinsupp.mapDomain f := by
  have h := pushforward_ofFinsupp f D.multiplicityFinsupp D.sum_multiplicityFinsupp
  rw [ofFinsupp_multiplicityFinsupp_eq D] at h
  rw [h, multiplicityFinsupp_ofFinsupp]
@[simp]
lemma equivSym_pushforward (f : X → Y) (D : EffectiveDivisorOfDegree X d) :
    equivSym (D.pushforward f) = Sym.map f (equivSym D) := by
  classical
  apply (Sym.equivNatSum Y d).injective
  ext y
  simp [equivSym_apply, Finsupp.toMultiset_map]
end EffectiveDivisorOfDegree
end
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable {X : Type*}
lemma weightedDegree_le_of_le_of_nonneg_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hw : ∀ x ∈ (E - D).support, 0 ≤ w x) :
    weightedDegree w D ≤ weightedDegree w E := by
  have hdiff : IsEffective (E - D) := le_iff_isEffective_sub.mp hDE
  have hnonneg : 0 ≤ weightedDegree w (E - D) := by
    rw [weightedDegree_apply]
    exact Finsupp.sum_nonneg fun x hx =>
      mul_nonneg ((isEffective_iff (E - D)).mp hdiff x) (hw x hx)
  rw [map_sub] at hnonneg
  exact sub_nonneg.mp hnonneg
lemma weightedDegree_le_of_le {w : X → ℤ} (hw : ∀ x, 0 ≤ w x) {D E : WeilDivisor X}
    (hDE : D ≤ E) : weightedDegree w D ≤ weightedDegree w E :=
  weightedDegree_le_of_le_of_nonneg_on_support hDE fun x _ => hw x
lemma monotone_weightedDegree {w : X → ℤ} (hw : ∀ x, 0 ≤ w x) :
    Monotone (weightedDegree w : WeilDivisor X → ℤ) :=
  (monotone_iff_map_nonneg (weightedDegree w)).2 fun _ hD =>
    (isEffective_iff_zero_le.mpr hD).weightedDegree_nonneg hw
lemma weightedDegree_lt_of_le_of_ne_of_pos_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hne : D ≠ E) (hw : ∀ x ∈ (E - D).support, 0 < w x) :
    weightedDegree w D < weightedDegree w E := by
  have hdiff : IsEffective (E - D) := le_iff_isEffective_sub.mp hDE
  have hdiff_ne : E - D ≠ 0 := by
    intro hzero
    apply hne
    exact (sub_eq_zero.mp hzero).symm
  have hnonneg : 0 ≤ weightedDegree w (E - D) := by
    rw [weightedDegree_apply]
    exact Finsupp.sum_nonneg fun x hx =>
      mul_nonneg ((isEffective_iff (E - D)).mp hdiff x) (le_of_lt (hw x hx))
  have hpos : 0 < weightedDegree w (E - D) := by
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    exact hdiff_ne ((hdiff.weightedDegree_eq_zero_iff_of_pos_on_support hw).mp hzero.symm)
  rw [map_sub] at hpos
  exact sub_pos.mp hpos
lemma weightedDegree_lt_of_le_of_ne_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D E : WeilDivisor X} (hDE : D ≤ E) (hne : D ≠ E) :
    weightedDegree w D < weightedDegree w E :=
  weightedDegree_lt_of_le_of_ne_of_pos_on_support hDE hne fun x _ => hw x
lemma weightedDegree_lt_of_lt_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D E : WeilDivisor X} (hDE : D < E) :
    weightedDegree w D < weightedDegree w E :=
  weightedDegree_lt_of_le_of_ne_of_pos hw hDE.le hDE.ne'.symm
lemma eq_of_le_of_weightedDegree_eq_of_pos_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hdeg : weightedDegree w D = weightedDegree w E)
    (hw : ∀ x ∈ (E - D).support, 0 < w x) : D = E := by
  by_contra hne
  exact (weightedDegree_lt_of_le_of_ne_of_pos_on_support hDE hne hw).ne hdeg
lemma eq_of_le_of_weightedDegree_eq_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D E : WeilDivisor X} (hDE : D ≤ E) (hdeg : weightedDegree w D = weightedDegree w E) :
    D = E :=
  eq_of_le_of_weightedDegree_eq_of_pos_on_support hDE hdeg fun x _ => hw x
lemma IsEffective.exists_eq_ofPoint_of_weightedDegree_eq_one {w : X → ℤ} {D : WeilDivisor X}
    (hD : IsEffective D) (hw : ∀ x ∈ D.support, 0 < w x) (hdeg : weightedDegree w D = 1) :
    ∃ x, w x = 1 ∧ D = ofPoint x := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at hdeg
  obtain ⟨x, hx⟩ := hD.exists_pos_coeff_of_ne_zero hD0
  have hxmem : x ∈ D.support := mem_support_iff.mpr (by omega)
  have hle : ofPoint x ≤ D := by
    rw [le_iff]
    intro y
    rcases eq_or_ne y x with rfl | hy
    · rw [coeff_ofPoint_self]
      omega
    · rw [coeff_ofPoint_of_ne hy]
      exact (isEffective_iff D).mp hD y
  have hwsub : ∀ y ∈ (D - ofPoint x).support, 0 < w y := by
    intro y hy
    refine hw y (mem_support_iff.mpr fun hy0 ↦ ?_)
    rcases eq_or_ne y x with rfl | hyx
    · exact mem_support_iff.mp hxmem hy0
    · rw [mem_support_iff, coeff_sub, hy0, coeff_ofPoint_of_ne hyx, sub_zero] at hy
      exact hy rfl
  have hwx : w x = 1 := by
    have hmono := weightedDegree_le_of_le_of_nonneg_on_support hle fun y hy ↦ (hwsub y hy).le
    rw [weightedDegree_ofPoint, hdeg] at hmono
    have := hw x hxmem
    omega
  exact ⟨x, hwx, (eq_of_le_of_weightedDegree_eq_of_pos_on_support hle
    (by rw [weightedDegree_ofPoint, hwx, hdeg]) hwsub).symm⟩
lemma strictMono_weightedDegree {w : X → ℤ} (hw : ∀ x, 0 < w x) :
    StrictMono (weightedDegree w : WeilDivisor X → ℤ) := by
  intro D E hDE
  exact weightedDegree_lt_of_le_of_ne_of_pos hw hDE.le hDE.ne'.symm
lemma degree_le_of_le {D E : WeilDivisor X} (hDE : D ≤ E) : degree D ≤ degree E := by
  simpa [weightedDegree_one_eq_degree] using
    weightedDegree_le_of_le (w := fun _ : X => (1 : ℤ)) (fun _ => zero_le_one) hDE
lemma monotone_degree : Monotone (degree : WeilDivisor X → ℤ) :=
  fun _ _ hDE => degree_le_of_le hDE
lemma degree_lt_of_le_of_ne {D E : WeilDivisor X} (hDE : D ≤ E) (hne : D ≠ E) :
    degree D < degree E := by
  simpa [weightedDegree_one_eq_degree] using
    weightedDegree_lt_of_le_of_ne_of_pos (w := fun _ : X => (1 : ℤ))
      (fun _ => zero_lt_one) hDE hne
lemma degree_lt_of_lt {D E : WeilDivisor X} (hDE : D < E) : degree D < degree E :=
  degree_lt_of_le_of_ne hDE.le hDE.ne'.symm
lemma eq_of_le_of_degree_eq {D E : WeilDivisor X} (hDE : D ≤ E) (hdeg : degree D = degree E) :
    D = E := by
  have hdeg' : (weightedDegree (fun _ : X => (1 : ℤ))) D =
      (weightedDegree (fun _ : X => (1 : ℤ))) E := by
    simpa [weightedDegree_one_eq_degree] using hdeg
  simpa [weightedDegree_one_eq_degree] using
    eq_of_le_of_weightedDegree_eq_of_pos (w := fun _ : X => (1 : ℤ))
      (fun _ => zero_lt_one) hDE hdeg'
lemma strictMono_degree : StrictMono (degree : WeilDivisor X → ℤ) := by
  intro D E hDE
  exact degree_lt_of_le_of_ne hDE.le hDE.ne'.symm
lemma degree_inf_add_degree_sup (D E : WeilDivisor X) :
    degree (D ⊓ E) + degree (D ⊔ E) = degree D + degree E := by
  rw [← degree_add, inf_add_sup, degree_add]
lemma weightedDegree_inf_add_weightedDegree_sup (w : X → ℤ) (D E : WeilDivisor X) :
    weightedDegree w (D ⊓ E) + weightedDegree w (D ⊔ E) =
      weightedDegree w D + weightedDegree w E := by
  rw [← weightedDegree_add, inf_add_sup, weightedDegree_add]
namespace EffectiveDivisorOfDegree
variable {d e : ℕ}
lemma degree_le_of_le {D : EffectiveDivisorOfDegree X d} {E : EffectiveDivisorOfDegree X e}
    (hDE : (D : WeilDivisor X) ≤ E) : d ≤ e := by
  have hdeg : degree (D : WeilDivisor X) ≤ degree (E : WeilDivisor X) :=
    WeilDivisor.degree_le_of_le hDE
  have hde : (d : ℤ) ≤ e := by
    simpa [D.degree_eq, E.degree_eq] using hdeg
  exact_mod_cast hde
end EffectiveDivisorOfDegree
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.Algebra.Polynomial.CommonXPower
section
section
open Polynomial
namespace TauCeti
variable {k : Type*} [Semiring k]
namespace Polynomial
theorem exists_common_X_pow_factor {ι : Type*} (s : Set ι) (p : ι → k[X])
    (hne : ∃ i ∈ s, p i ≠ 0) :
    ∃ m, ∃ q : ι → k[X], (∀ i ∈ s, p i = X ^ m * q i) ∧
      ∃ j ∈ s, (q j).coeff 0 ≠ 0 := by
  classical
  have hex : ∃ d, ∃ i ∈ s, (p i).coeff d ≠ 0 := by
    obtain ⟨i, hi, hpi⟩ := hne
    exact ⟨_, i, hi, mem_support_iff.mp (natTrailingDegree_mem_support_of_ne_zero hpi)⟩
  have hdvd (i : ι) : ∃ c, i ∈ s → p i = X ^ Nat.find hex * c := by
    by_cases hi : i ∈ s
    · obtain ⟨c, hc⟩ := X_pow_dvd_iff.mpr fun d hd ↦
        not_not.mp fun h ↦ Nat.find_min hex hd ⟨i, hi, h⟩
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose q hq using hdvd
  obtain ⟨j, hjs, hjm⟩ := Nat.find_spec hex
  exact ⟨_, q, hq, j, hjs, by simpa [hq j hjs, coeff_X_pow_mul'] using hjm⟩
end Polynomial
end TauCeti
end
end

-- TauCeti.RingTheory.Valuation.Sum
section
section
namespace Valuation
variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
theorem map_sum_mul_le {ι : Type*} {s : Finset ι} {f : ι → R} {c B : Γ₀}
    (h : ∀ i ∈ s, v (f i) * c ≤ B) : v (∑ i ∈ s, f i) * c ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    refine (mul_le_mul_left (v.map_add _ _) c).trans ?_
    rw [max_mul]
    exact max_le (h i (by simp)) (ih fun j hj ↦ h j (by simp [hj]))
theorem map_sub_mul_le {x y : R} {c B : Γ₀} (hx : v x * c ≤ B) (hy : v y * c ≤ B) :
    v (x - y) * c ≤ B := by
  refine (mul_le_mul_left (v.map_sub x y) c).trans ?_
  rw [max_mul]
  exact max_le hx hy
end Valuation
end
end

-- TauCeti.RingTheory.Valuation.Polynomial
section
section
namespace Valuation
variable {R L Γ₀ : Type*} [CommSemiring R] [Ring L] [Algebra R L]
  [LinearOrderedCommMonoidWithZero Γ₀]
theorem aeval_le_one (v : Valuation L Γ₀) (hR : ∀ r : R, v (algebraMap R L r) ≤ 1)
    {t : L} (ht : v t ≤ 1) (p : Polynomial R) : v (Polynomial.aeval t p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le fun i _ ↦ ?_
  rw [Algebra.smul_def, v.map_mul, v.map_pow]
  exact mul_le_one' (hR _) (pow_le_one' ht i)
end Valuation
namespace Valuation
open Polynomial
section Monoid
variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
  {v : Valuation R Γ₀} {x : R} {A S : Γ₀}
theorem map_coeff_mul_mul_pow_le {P Q : R[X]} {a b : ℕ}
    (hP : ∀ k, v (P.coeff k * x ^ k) * S ^ a ≤ A ^ a * S ^ k)
    (hQ : ∀ k, v (Q.coeff k * x ^ k) * S ^ b ≤ A ^ b * S ^ k) (k : ℕ) :
    v ((P * Q).coeff k * x ^ k) * S ^ (a + b) ≤ A ^ (a + b) * S ^ k := by
  rw [coeff_mul, Finset.sum_mul]
  refine v.map_sum_mul_le fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  calc v (P.coeff ij.1 * Q.coeff ij.2 * x ^ k) * S ^ (a + b)
      = v (P.coeff ij.1 * x ^ ij.1) * S ^ a * (v (Q.coeff ij.2 * x ^ ij.2) * S ^ b) := by
        simp only [← hij, pow_add, map_mul]
        ac_rfl
    _ ≤ A ^ a * S ^ ij.1 * (A ^ b * S ^ ij.2) := mul_le_mul' (hP _) (hQ _)
    _ = A ^ (a + b) * S ^ k := by
        rw [← hij, pow_add, pow_add]
        ac_rfl
theorem map_coeff_pow_mul_pow_le {Q : R[X]} (hQ : ∀ k, v (Q.coeff k * x ^ k) * S ≤ A * S ^ k)
    (n k : ℕ) : v ((Q ^ n).coeff k * x ^ k) * S ^ n ≤ A ^ n * S ^ k := by
  induction n generalizing k with
  | zero =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [coeff_one, hk]
  | succ n ih =>
    rw [pow_succ]
    exact map_coeff_mul_mul_pow_le ih (by simpa using hQ) k
theorem map_eval_mul_le {G : R[X]} {M : ℕ} (hS : S ≤ 1) (hG₀ : ∀ k < M, G.coeff k = 0)
    (hG : ∀ k, v (G.coeff k * x ^ k) * S ≤ A * S ^ k) : v (G.eval x) * S ≤ A * S ^ M := by
  rw [eval_eq_sum, Polynomial.sum_def]
  refine v.map_sum_mul_le fun k _ ↦ ?_
  rcases lt_or_ge k M with hk | hk
  · simp [hG₀ k hk]
  · exact (hG k).trans (mul_le_mul_right (pow_le_pow_right_of_le_one' hS hk) A)
end Monoid
section Group
variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation R Γ₀} {x : R} {A S : Γ₀}
theorem map_coeff_comp_mul_pow_le {F Q : R[X]}
    (hF : ∀ n, v (F.coeff n) * A ^ n * S ≤ A * S ^ n)
    (hQ : ∀ k, v (Q.coeff k * x ^ k) * S ≤ A * S ^ k) (k : ℕ) :
    v ((F.comp Q).coeff k * x ^ k) * S ≤ A * S ^ k := by
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff, Finset.sum_mul]
  refine v.map_sum_mul_le fun n _ ↦ ?_
  have hQn := map_coeff_pow_mul_pow_le hQ n k
  rw [coeff_C_mul, mul_assoc, map_mul, mul_assoc]
  rcases eq_or_ne (A ^ n * S ^ n) 0 with h0 | h0
  ·
    rcases eq_or_ne S 0 with rfl | hS
    · simp
    have hA : A ^ n = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero n hS)
    have hv : v ((Q ^ n).coeff k * x ^ k) * S ^ n = 0 :=
      le_antisymm (hQn.trans_eq (by rw [hA, zero_mul])) zero_le
    simp [(mul_eq_zero.mp hv).resolve_right (pow_ne_zero n hS)]
  refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr h0)
  calc v (F.coeff n) * (v ((Q ^ n).coeff k * x ^ k) * S) * (A ^ n * S ^ n)
      = v (F.coeff n) * A ^ n * S * (v ((Q ^ n).coeff k * x ^ k) * S ^ n) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ A * S ^ n * (A ^ n * S ^ k) := mul_le_mul' (hF n) hQn
    _ = A * S ^ k * (A ^ n * S ^ n) := by ac_rfl
end Group
section Field
variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
theorem exists_C_mul_coeff_eq_one (v : Valuation K Γ₀) {P : K[X]} (hP : P ≠ 0) :
    ∃ c : K, ∃ D : ℕ, (C c * P).coeff D = 1 ∧ (∀ n, v ((C c * P).coeff n) ≤ 1) ∧
      ∀ n, D < n → v ((C c * P).coeff n) < 1 := by
  classical
  set f : ℕ → Γ₀ := fun n ↦ v (P.coeff n)
  obtain ⟨n₀, -, hn₀⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1)) f
    ⟨0, by simp⟩
  have hmax₀ : ∀ k, f k ≤ f n₀ := fun k ↦ by
    by_cases hk : k ≤ P.natDegree
    · exact hn₀ k (by simpa [Nat.lt_succ_iff] using hk)
    · simp [f, coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
  set S := (Finset.range (P.natDegree + 1)).filter fun n ↦ ∀ k, f k ≤ f n
  have hpos : ∀ n, (∀ k, f k ≤ f n) → f n ≠ 0 := fun n hn h ↦ by
    have := hn P.natDegree
    rw [h, le_zero_iff] at this
    exact leadingCoeff_ne_zero.mpr hP ((map_eq_zero _).mp this)
  have hmemS : ∀ n, (∀ k, f k ≤ f n) → n ∈ S := fun n hn ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hn⟩
    exact le_natDegree_of_ne_zero fun h ↦ hpos n hn (by simp [f, h])
  have hS : S.Nonempty := ⟨n₀, hmemS n₀ hmax₀⟩
  set D := S.max' hS
  have hD : ∀ k, f k ≤ f D := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hcD : P.coeff D ≠ 0 := fun h ↦ hpos D hD (by simp [f, h])
  have hfD : 0 < f D := pos_iff_ne_zero.mpr (hpos D hD)
  refine ⟨(P.coeff D)⁻¹, D, by simp [hcD], fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hD n) hfD.le
  · rw [coeff_C_mul, map_mul, map_inv₀]
    refine (inv_mul_lt_one₀ hfD).mpr (lt_of_not_ge fun h ↦ ?_)
    exact (S.le_max' n (hmemS n fun k ↦ (hD k).trans h)).not_gt hn
end Field
end Valuation
open Polynomial
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {A : ValuationSubring F}
theorem valuation_aeval_eq_one (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F}
    (hx : A.valuation x < 1) {p : k[X]} (hp : p.coeff 0 ≠ 0) :
    A.valuation (aeval x p) = 1 := by
  have hkle : ∀ c : k, A.valuation (algebraMap k F c) ≤ 1 :=
    fun c ↦ (A.valuation_le_one_iff _).2 (hk c)
  have : A.valuation.IsTrivialOn k := .of_le_one _ hkle
  obtain ⟨q, hq⟩ : (X : k[X]) ∣ p - C (p.coeff 0) := X_dvd_iff.2 (by simp)
  have hsplit : aeval x p = x * aeval x q + algebraMap k F (p.coeff 0) := by
    have := congrArg (aeval x) hq
    simp only [map_sub, map_mul, aeval_X, aeval_C] at this
    linear_combination (norm := ring_nf) this
  rw [hsplit, Valuation.map_add_eq_of_lt_right, Valuation.IsTrivialOn.eq_one _ hp]
  rw [Valuation.IsTrivialOn.eq_one (A := k) _ hp, map_mul]
  calc A.valuation x * A.valuation (aeval x q)
      ≤ A.valuation x * 1 := by gcongr; exact A.valuation.aeval_le_one hkle hx.le q
    _ = A.valuation x := mul_one _
    _ < 1 := hx
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Degree
section
section
noncomputable section
open IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace Place
variable {P : Place k F}
@[simp] theorem residue_aeval_of_residue_eq_zero {t : P.integers}
    (ht : IsLocalRing.residue P.integers t = 0) (p : k[X]) :
    IsLocalRing.residue P.integers (aeval t p) =
      algebraMap k P.ResidueField (p.coeff 0) := by
  rw [aeval_def, Polynomial.hom_eval₂, ht, eval₂_at_zero]
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]
theorem valuation_aeval_eq_one_of_valuation_sub_lt_one {z : F} {c : k}
    (hz : P.valuation (z - algebraMap k F c) < 1) {R : k[X]} (hR : R.eval c ≠ 0) :
    P.valuation (aeval z R) = 1 := by
  have hv : P.valuation.IsEquiv P.integers.valuation := by
    rw [integers_def]; exact Valuation.isEquiv_valuation_valuationSubring _
  have h := valuation_aeval_eq_one P.algebraMap_mem_integers
    ((Valuation.isEquiv_iff_val_lt_one.mp hv).mp hz) (p := R.comp (X + C c))
    (by simpa [coeff_zero_eq_eval_zero] using hR)
  rw [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel] at h
  exact (Valuation.isEquiv_iff_val_eq_one.mp hv).mpr h
private theorem linearIndependent_over_adjoin_of_linearIndependent_residue_of_ord_pos
    {x : F} (hx : 0 < P.ord x) {ι : Type*} {z : ι → P.integers}
    (hz : LinearIndependent k fun i ↦ IsLocalRing.residue P.integers (z i)) :
    LinearIndependent k⟮x⟯ fun i ↦ (z i : F) := by
  classical
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxmem : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hx.le
  have ht : IsLocalRing.residue P.integers ⟨x, hxmem⟩ = 0 :=
    (P.residue_eq_zero_iff_ord_pos hx0).mpr hx
  have hxtr : Transcendental k x := P.transcendental_of_ord_ne_zero hx.ne'
  have hinj : Function.Injective (aeval x : k[X] →ₐ[k] F) := transcendental_iff_injective.mp hxtr
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}) k⟮x⟯]
  rw [linearIndependent_iff']
  intro s g hsum i₀ hi₀
  by_contra hg0
  have hrange : ∀ y : F, y ∈ Algebra.adjoin k ({x} : Set F) → ∃ p : k[X], aeval x p = y := by
    intro y hy
    rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hy
  choose p hp using fun i ↦ hrange (g i : F) (g i).2
  have hpa : ∀ i, algebraMap (Algebra.adjoin k ({x} : Set F)) F (g i) = aeval x (p i) :=
    fun i ↦ by rw [Subalgebra.algebraMap_apply]; exact (hp i).symm
  have hpzero : ∀ i, p i = 0 ↔ g i = 0 := by
    intro i
    rw [← hinj.eq_iff, map_zero, hp i, ZeroMemClass.coe_eq_zero]
  obtain ⟨m, q, hfactor, j, hjs, hqj⟩ := Polynomial.exists_common_X_pow_factor (s : Set ι) p
    ⟨i₀, hi₀, fun h ↦ hg0 ((hpzero i₀).mp h)⟩
  have hsumF : ∑ i ∈ s, aeval x (q i) * (z i : F) = 0 := by
    have hx0' : (x : F) ^ m ≠ 0 := pow_ne_zero _ hx0
    refine mul_left_cancel₀ hx0' ?_
    rw [Finset.mul_sum, mul_zero]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Algebra.smul_def, hpa i, hfactor i hi]
    simp [mul_assoc]
  have hsumO : ∑ i ∈ s, aeval (⟨x, hxmem⟩ : P.integers) (q i) * z i = 0 := by
    apply Subtype.ext
    push_cast
    simpa using hsumF
  have hres : ∑ i ∈ s, (q i).coeff 0 • IsLocalRing.residue P.integers (z i) = 0 := by
    have := congrArg (IsLocalRing.residue P.integers) hsumO
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, residue_aeval_of_residue_eq_zero ht, Algebra.smul_def]
  have := linearIndependent_iff'.mp hz s (fun i ↦ (q i).coeff 0) hres j hjs
  exact hqj this
theorem linearIndependent_over_adjoin_of_linearIndependent_residue {x : F} (hx : P.ord x ≠ 0)
    {ι : Type*} {z : ι → P.integers}
    (hz : LinearIndependent k fun i ↦ IsLocalRing.residue P.integers (z i)) :
    LinearIndependent k⟮x⟯ fun i ↦ (z i : F) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  ·
    have hinv : 0 < P.ord x⁻¹ := by rw [P.ord_inv]; omega
    rw [← IntermediateField.adjoin_simple_inv (K := k) x]
    exact linearIndependent_over_adjoin_of_linearIndependent_residue_of_ord_pos hinv hz
  · exact linearIndependent_over_adjoin_of_linearIndependent_residue_of_ord_pos hpos hz
variable (P) in
theorem rank_residueField_le_finrank_over_adjoin {x : F} (hx : P.ord x ≠ 0)
    [FiniteDimensional k⟮x⟯ F] :
    Module.rank k P.ResidueField ≤ (Module.finrank k⟮x⟯ F : Cardinal) := by
  refine rank_le fun s hs ↦ ?_
  choose z hz using fun i : s ↦ IsLocalRing.residue_surjective (i : P.ResidueField)
  have hz' : LinearIndependent k fun i : s ↦ IsLocalRing.residue P.integers (z i) := by
    simpa only [hz] using hs
  simpa using
    (linearIndependent_over_adjoin_of_linearIndependent_residue hx hz').fintype_card_le_finrank
variable (P) in
theorem finiteDimensional_residueField_of_ord_ne_zero {x : F} (hx : P.ord x ≠ 0)
    [FiniteDimensional k⟮x⟯ F] : FiniteDimensional k P.ResidueField :=
  Module.rank_lt_aleph0_iff.mp
    ((rank_residueField_le_finrank_over_adjoin P hx).trans_lt Cardinal.natCast_lt_aleph0)
variable (P) in
theorem finiteDimensional_residueField (hF : IsFunctionField k F) :
    FiniteDimensional k P.ResidueField := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  rw [P.isUniformizer_iff_ord_eq_one] at ht
  have : FiniteDimensional k⟮t⟯ F :=
    hF.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero (by omega))
  exact P.finiteDimensional_residueField_of_ord_ne_zero (x := t) (by omega)
variable (P) in
theorem degree_le_finrank_over_adjoin {x : F} (hx : P.ord x ≠ 0)
    [FiniteDimensional k⟮x⟯ F] :
    P.degree ≤ Module.finrank k⟮x⟯ F := by
  rw [P.degree_eq_finrank]
  exact Module.finrank_le_of_rank_le (rank_residueField_le_finrank_over_adjoin P hx)
variable (P) in
theorem one_le_degree_of_isFunctionField (hF : IsFunctionField k F) : 1 ≤ P.degree := by
  let _ := P.finiteDimensional_residueField hF
  exact P.one_le_degree
variable (P) in
theorem degree_eq_one_of_isAlgClosed_of_isFunctionField [IsAlgClosed k]
    (hF : IsFunctionField k F) : P.degree = 1 := by
  let _ := P.finiteDimensional_residueField hF
  exact P.degree_eq_one_of_isAlgClosed_of_isIntegral
variable (P) in
theorem perfectField_residueField [PerfectField k] (hF : IsFunctionField k F) :
    PerfectField P.ResidueField :=
  have := P.finiteDimensional_residueField hF
  Algebra.IsAlgebraic.perfectField k
variable (P) in
theorem isSeparable_residueField_of_degree_eq_one (hP : P.degree = 1) :
    Algebra.IsSeparable k P.ResidueField :=
  Algebra.IsSeparable.of_algHom k k (AlgEquiv.ofBijective (Algebra.ofId k P.ResidueField)
    ⟨(algebraMap k P.ResidueField).injective,
      P.degree_eq_one_iff_algebraMap_surjective.mp hP⟩).symm.toAlgHom
variable (P) in
theorem isSeparable_residueField_of_perfectField [PerfectField k] (hF : IsFunctionField k F) :
    Algebra.IsSeparable k P.ResidueField :=
  have := P.finiteDimensional_residueField hF
  inferInstance
theorem separable_of_ord_aeval_pos [Algebra.IsSeparable k P.ResidueField]
    {z : F} (hz : 0 ≤ P.ord z) {q : k[X]} (hq : Irreducible q) (hqz : 0 < P.ord (aeval z q)) :
    q.Separable := by
  set z' : P.integers := ⟨z, P.mem_integers_iff_ord_nonneg.mpr hz⟩
  have hcoe : (aeval z' q : F) = aeval z q := (aeval_algebraMap_apply F z' q).symm
  have hne : (aeval z' q : F) ≠ 0 := fun h ↦ by
    rw [← hcoe, h, ord_zero] at hqz
    exact hqz.false
  have hroot : aeval (algebraMap P.integers P.ResidueField z') q = 0 := by
    rw [aeval_algebraMap_apply, IsLocalRing.ResidueField.algebraMap_eq,
      P.residue_eq_zero_iff_ord_pos hne, hcoe]
    exact hqz
  have hsep := Algebra.IsSeparable.isSeparable k (algebraMap P.integers P.ResidueField z')
  rw [IsSeparable, ← minpoly.eq_of_irreducible hq hroot] at hsep
  exact hsep.of_mul_left
end Place
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.Basic
section
section
namespace TauCeti
open AlgebraicGeometry
variable (k F : Type*) [Field k] [Field F] [Algebra k F]
abbrev Divisor :=
  WeilDivisor (Place k F)
namespace Divisor
variable {k F}
noncomputable def degree : Divisor k F →+ ℤ :=
  WeilDivisor.weightedDegree fun P => P.degree
lemma degree_apply (D : Divisor k F) :
    degree D = D.sum fun P n => n * P.degree := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_apply (fun P : Place k F => (P.degree : ℤ)) D
lemma degree_eq_weightedDegree (D : Divisor k F) :
    degree D = WeilDivisor.weightedDegree (fun P : Place k F => (P.degree : ℤ)) D := by
  simp only [degree]
theorem ker_degree_eq_weightedDegreeZeroSubgroup :
    (degree (k := k) (F := F)).ker =
      WeilDivisor.weightedDegreeZeroSubgroup (fun P : Place k F => (P.degree : ℤ)) := by
  ext D
  rw [AddMonoidHom.mem_ker, WeilDivisor.mem_weightedDegreeZeroSubgroup, ← degree_eq_weightedDegree]
lemma degree_eq_sum_support (D : Divisor k F) :
    degree D = ∑ P ∈ D.support, D P * P.degree := by
  rw [degree_apply, Finsupp.sum]
@[simp]
lemma degree_zero : degree (0 : Divisor k F) = 0 :=
  map_zero degree
@[simp]
lemma degree_add (D E : Divisor k F) : degree (D + E) = degree D + degree E :=
  map_add degree D E
@[simp]
lemma degree_neg (D : Divisor k F) : degree (-D) = -degree D :=
  map_neg degree D
@[simp]
lemma degree_sub (D E : Divisor k F) : degree (D - E) = degree D - degree E :=
  map_sub degree D E
@[simp]
lemma degree_zsmul (n : ℤ) (D : Divisor k F) : degree (n • D) = n * degree D := by
  simpa only [smul_eq_mul] using map_zsmul degree n D
@[simp]
lemma degree_ofPoint (P : Place k F) : degree (WeilDivisor.ofPoint P) = P.degree := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_ofPoint (fun Q : Place k F => (Q.degree : ℤ)) P
@[simp]
lemma degree_single (P : Place k F) (n : ℤ) :
    degree (Finsupp.single P n) = n * P.degree := by
  rw [WeilDivisor.single_eq_zsmul_ofPoint, degree_zsmul, degree_ofPoint]
lemma degree_range :
    (degree : Divisor k F →+ ℤ).range =
      AddSubgroup.closure (Set.range fun P : Place k F => (P.degree : ℤ)) := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_range (fun P : Place k F => (P.degree : ℤ))
lemma degree_surjective_of_degree_eq_one (P : Place k F) (hP : P.degree = 1) :
    Function.Surjective (degree : Divisor k F →+ ℤ) := by
  intro n
  refine ⟨n • WeilDivisor.ofPoint P, ?_⟩
  simp [hP]
lemma degree_range_eq_top_of_degree_eq_one (P : Place k F) (hP : P.degree = 1) :
    (degree : Divisor k F →+ ℤ).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr
    (degree_surjective_of_degree_eq_one (k := k) (F := F) P hP)
lemma degree_nonneg {D : Divisor k F} (hD : 0 ≤ D) : 0 ≤ degree D := by
  have hD' : WeilDivisor.IsEffective D := WeilDivisor.isEffective_iff_zero_le.mpr hD
  simpa only [degree] using
    hD'.weightedDegree_nonneg fun P : Place k F => Int.natCast_nonneg P.degree
lemma degree_le_of_le {D E : Divisor k F} (hDE : D ≤ E) : degree D ≤ degree E := by
  simpa only [degree] using WeilDivisor.weightedDegree_le_of_le
    (fun P : Place k F => Int.natCast_nonneg P.degree) hDE
lemma monotone_degree : Monotone (degree : Divisor k F → ℤ) :=
  fun _ _ => degree_le_of_le (k := k) (F := F)
private lemma degree_pos_of_isFunctionField (hF : IsFunctionField k F) (P : Place k F) :
    0 < (P.degree : ℤ) := by
  exact_mod_cast P.one_le_degree_of_isFunctionField hF
lemma degree_pos (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) (hD0 : D ≠ 0) :
    0 < degree D := by
  have hD' : WeilDivisor.IsEffective D := WeilDivisor.isEffective_iff_zero_le.mpr hD
  simpa only [degree] using
    hD'.weightedDegree_pos_of_pos (degree_pos_of_isFunctionField hF) hD0
lemma degree_eq_zero_iff (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) :
    degree D = 0 ↔ D = 0 := by
  have hD' : WeilDivisor.IsEffective D := WeilDivisor.isEffective_iff_zero_le.mpr hD
  simpa only [degree] using
    hD'.weightedDegree_eq_zero_iff_of_pos (degree_pos_of_isFunctionField hF)
private lemma coeff_mul_degree_le_degree {D : Divisor k F} (hD : 0 ≤ D) (P : Place k F) :
    D.coeff P * P.degree ≤ degree D := by
  rcases eq_or_ne (D.coeff P) 0 with h | h
  · rw [h, zero_mul]
    exact degree_nonneg hD
  rw [degree_eq_sum_support]
  exact Finset.single_le_sum
    (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_le_coeff hD Q) (Int.natCast_nonneg _))
    (WeilDivisor.mem_support_iff.mpr h)
lemma degree_le_degree_of_coeff_ne_zero {D : Divisor k F} (hD : 0 ≤ D) {P : Place k F}
    (hP : D.coeff P ≠ 0) : (P.degree : ℤ) ≤ degree D := by
  have hone : 1 ≤ D.coeff P := lt_of_le_of_ne (WeilDivisor.coeff_le_coeff hD P) (Ne.symm hP)
  calc (P.degree : ℤ) = 1 * P.degree := (one_mul _).symm
    _ ≤ D.coeff P * P.degree := mul_le_mul_of_nonneg_right hone (Int.natCast_nonneg _)
    _ ≤ degree D := coeff_mul_degree_le_degree hD P
lemma card_support_le_degree (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) :
    (D.support.card : ℤ) ≤ degree D := by
  rw [degree_eq_sum_support, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  have hcoeff : 1 ≤ D.coeff P := lt_of_le_of_ne (WeilDivisor.coeff_le_coeff hD P)
    (Ne.symm (WeilDivisor.mem_support_iff.mp hP))
  have hdegree : 1 ≤ (P.degree : ℤ) := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  exact_mod_cast one_le_mul_of_one_le_of_one_le hcoeff hdegree
theorem exists_place_degree_eq_one_of_isEffective_of_degree_eq_one
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) (hdeg : degree D = 1) :
    ∃ P : Place k F, P ∈ D.support ∧ P.degree = 1 := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at hdeg
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hD0
  refine ⟨P, hP, ?_⟩
  have hle : (P.degree : ℤ) ≤ 1 := by
    rw [← hdeg]
    exact degree_le_degree_of_coeff_ne_zero hD (WeilDivisor.mem_support_iff.mp hP)
  have hone : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  omega
lemma coeff_le_degree (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D)
    (P : Place k F) : D.coeff P ≤ degree D := by
  have hone : 1 ≤ (P.degree : ℤ) := mod_cast P.one_le_degree_of_isFunctionField hF
  calc D.coeff P = D.coeff P * 1 := (mul_one _).symm
    _ ≤ D.coeff P * P.degree :=
        mul_le_mul_of_nonneg_left hone (WeilDivisor.coeff_le_coeff hD P)
    _ ≤ degree D := coeff_mul_degree_le_degree hD P
lemma eq_of_le_of_degree_eq (hF : IsFunctionField k F) {D E : Divisor k F} (hDE : D ≤ E)
    (hdeg : degree D = degree E) : D = E := by
  apply WeilDivisor.eq_of_le_of_weightedDegree_eq_of_pos
    (degree_pos_of_isFunctionField hF) hDE
  simpa only [degree] using hdeg
lemma exists_eq_ofPoint_of_degree_eq_one (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : 0 ≤ D) (hdeg : degree D = 1) :
    ∃ P : Place k F, P.degree = 1 ∧ D = WeilDivisor.ofPoint P := by
  obtain ⟨P, hP, hDP⟩ := (WeilDivisor.isEffective_iff_zero_le.mpr
    hD).exists_eq_ofPoint_of_weightedDegree_eq_one
    (fun P _ ↦ degree_pos_of_isFunctionField hF P) (by simpa only [degree] using hdeg)
  exact ⟨P, by exact_mod_cast hP, hDP⟩
lemma strictMono_degree (hF : IsFunctionField k F) :
    StrictMono (degree : Divisor k F → ℤ) := by
  simpa only [degree] using
    WeilDivisor.strictMono_weightedDegree (degree_pos_of_isFunctionField hF)
lemma exists_le_degree_add_nsmul_ofPoint (hF : IsFunctionField k F) (D : Divisor k F)
    (P : Place k F) (c : ℤ) : ∃ n : ℕ, c ≤ degree (D + n • WeilDivisor.ofPoint P) := by
  refine ⟨(c - degree D).toNat, ?_⟩
  have hP : (1 : ℤ) ≤ P.degree := by
    have := degree_pos_of_isFunctionField hF P
    omega
  have hmul : ((c - degree D).toNat : ℤ) ≤ ((c - degree D).toNat : ℤ) * P.degree :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) hP
  rw [degree_add, map_nsmul, degree_ofPoint, nsmul_eq_mul]
  omega
lemma degree_posPart_sub_degree_negPart (D : Divisor k F) :
    degree D⁺ - degree D⁻ = degree D := by
  simpa only [degree] using WeilDivisor.weightedDegree_posPart_sub_weightedDegree_negPart
    (fun P : Place k F => (P.degree : ℤ)) D
lemma degree_inf_add_degree_sup (D E : Divisor k F) :
    degree (D ⊓ E) + degree (D ⊔ E) = degree D + degree E := by
  simpa only [degree] using WeilDivisor.weightedDegree_inf_add_weightedDegree_sup
    (fun P : Place k F => (P.degree : ℤ)) D E
lemma degree_eq_weilDivisorDegree (h : ∀ P : Place k F, P.degree = 1) :
    (degree : Divisor k F →+ ℤ) =
      (WeilDivisor.degree : WeilDivisor (Place k F) →+ ℤ) := by
  apply DFunLike.ext _ _
  intro D
  rw [degree_eq_sum_support, WeilDivisor.degree_apply]
  apply Finset.sum_congr rfl
  intro P _
  simp [h P]
lemma degree_eq_weilDivisorDegree_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F) :
    (degree : Divisor k F →+ ℤ) =
      (WeilDivisor.degree : WeilDivisor (Place k F) →+ ℤ) :=
  degree_eq_weilDivisorDegree (k := k) (F := F) fun P =>
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
lemma degree_apply_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F) (D : Divisor k F) :
    degree D = ∑ P ∈ D.support, D P := by
  rw [degree_eq_weilDivisorDegree_of_isAlgClosed (k := k) (F := F) hF,
    WeilDivisor.degree_apply]
end Divisor
end TauCeti
end
end

-- TauCeti.RingTheory.Valuation.AbsoluteValue
section
section
namespace Valuation
section AbsoluteValue
variable {K S Γ₀ : Type*} [Ring K] [LinearOrderedCommMonoidWithZero Γ₀]
  [Semiring S] [PartialOrder S] [addLeftMono : AddLeftMono S]
def toAbsoluteValue (v : Valuation K Γ₀) (f : Γ₀ →*₀ S)
    (hf : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b) (hf_zero : ∀ a, f a = 0 ↔ a = 0)
    (hv_zero : ∀ x, v x = 0 ↔ x = 0) :
    AbsoluteValue K S :=
  AbsoluteValue.mk (f.comp v.toMonoidWithZeroHom)
    (fun x ↦ by rw [← map_zero f]; exact hf zero_le)
    (fun x ↦ (hf_zero (v x)).trans (hv_zero x))
    (fun x y ↦ by
      refine (hf (v.map_add x y)).trans ?_
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left <| by rw [← map_zero f]; exact hf zero_le
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right <| by rw [← map_zero f]; exact hf zero_le)
include addLeftMono in
@[simp]
theorem toAbsoluteValue_apply (v : Valuation K Γ₀) (f : Γ₀ →*₀ S)
    (hf : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b) (hf_zero : ∀ a, f a = 0 ↔ a = 0)
    (hv_zero : ∀ x, v x = 0 ↔ x = 0) (x : K) :
    v.toAbsoluteValue f hf hf_zero hv_zero x = f (v x) := (rfl)
include addLeftMono in
theorem toAbsoluteValue_add_le_right (v : Valuation K Γ₀) (f : Γ₀ →*₀ S)
    (hf : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b) (hf_zero : ∀ a, f a = 0 ↔ a = 0)
    (hv_zero : ∀ x, v x = 0 ↔ x = 0)
    {x y : K} (h : v.toAbsoluteValue f hf hf_zero hv_zero x ≤
      v.toAbsoluteValue f hf hf_zero hv_zero y) :
    v.toAbsoluteValue f hf hf_zero hv_zero (x + y) ≤
      v.toAbsoluteValue f hf hf_zero hv_zero y := by
  simp only [toAbsoluteValue_apply] at h ⊢
  rcases v.map_add' x y with hx | hy
  · exact (hf hx).trans h
  · exact hf hy
end AbsoluteValue
section IsNonarchimedean
variable {K S Γ₀ : Type*} [Ring K] [LinearOrderedCommMonoidWithZero Γ₀]
  [Semiring S] [LinearOrder S] [AddLeftMono S]
theorem isNonarchimedean_toAbsoluteValue (v : Valuation K Γ₀) (f : Γ₀ →*₀ S)
    (hf : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b) (hf_zero : ∀ a, f a = 0 ↔ a = 0)
    (hv_zero : ∀ x, v x = 0 ↔ x = 0) :
    IsNonarchimedean (v.toAbsoluteValue f hf hf_zero hv_zero) := by
  intro x y
  simpa only [toAbsoluteValue_apply, Monotone.map_max hf] using hf (v.map_add x y)
end IsNonarchimedean
end Valuation
end
end

-- TauCeti.RingTheory.Valuation.Approximation
section
section
open scoped NNReal WithZero
namespace Valuation
private noncomputable def withZeroMulIntToReal : ℤᵐ⁰ →*₀ ℝ :=
  NNReal.toRealHom.toMonoidWithZeroHom.comp
    (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0))
private theorem withZeroMulIntToReal_strictMono :
    StrictMono withZeroMulIntToReal := by
  intro m n hmn
  exact_mod_cast
    WithZeroMulInt.toNNReal_strictMono (by norm_num : (1 : ℝ≥0) < 2) hmn
private theorem withZeroMulIntToReal_monotone {m n : ℤᵐ⁰}
    (hmn : @LE.le ℤᵐ⁰ (@Preorder.toLE ℤᵐ⁰
      (@WithZero.instPreorder (Multiplicative ℤ)
        (@Multiplicative.preorder ℤ Int.instPreorder))) m n) :
    @LE.le ℝ Real.partialOrder.toLE (withZeroMulIntToReal m) (withZeroMulIntToReal n) := by
  exact_mod_cast
    WithZeroMulInt.toNNReal_strictMono (by norm_num : (1 : ℝ≥0) < 2) |>.monotone hmn
section DivisionRing
variable {K : Type*} [DivisionRing K]
noncomputable def toRealAbsoluteValue (v : Valuation K ℤᵐ⁰) : AbsoluteValue K ℝ :=
  @toAbsoluteValue K ℝ ℤᵐ⁰ _ _ _ Real.partialOrder (by infer_instance) v
    withZeroMulIntToReal
    (fun {_ _} h ↦ withZeroMulIntToReal_monotone h)
    (fun _ ↦ map_eq_zero _)
    (fun _ ↦ v.zero_iff)
@[simp]
theorem toRealAbsoluteValue_apply (v : Valuation K ℤᵐ⁰) (x : K) :
    v.toRealAbsoluteValue x =
      (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0) (v x) : ℝ) :=
  by simp [toRealAbsoluteValue, withZeroMulIntToReal]
theorem toRealAbsoluteValue_le_iff (v : Valuation K ℤᵐ⁰) {x y : K} :
    v.toRealAbsoluteValue x ≤ v.toRealAbsoluteValue y ↔ v x ≤ v y := by
  simp only [toRealAbsoluteValue_apply]
  exact withZeroMulIntToReal_strictMono.le_iff_le
@[simp]
theorem toRealAbsoluteValue_isEquiv_iff (v w : Valuation K ℤᵐ⁰) :
    v.toRealAbsoluteValue.IsEquiv w.toRealAbsoluteValue ↔ v.IsEquiv w := by
  simp only [AbsoluteValue.IsEquiv, IsEquiv, toRealAbsoluteValue_le_iff]
@[simp]
theorem toRealAbsoluteValue_isNontrivial_iff (v : Valuation K ℤᵐ⁰) :
    v.toRealAbsoluteValue.IsNontrivial ↔ v.IsNontrivial := by
  constructor
  · rintro ⟨x, hx0, hx1⟩
    refine ⟨x, v.ne_zero_iff.mpr hx0, fun hx ↦ hx1 ?_⟩
    rw [toRealAbsoluteValue_apply, hx, map_one, NNReal.coe_one]
  · rintro ⟨x, hx0, hx1⟩
    refine ⟨x, v.ne_zero_iff.mp hx0, fun hx ↦ hx1 ?_⟩
    rw [toRealAbsoluteValue_apply] at hx
    refine withZeroMulIntToReal_strictMono.injective ?_
    simpa [withZeroMulIntToReal] using hx
end DivisionRing
section Field
variable {K : Type*} [Field K]
private theorem dist_toAbs_algebraMap_pi {ι : Type*} (av : ι → AbsoluteValue K ℝ) (i : ι)
    (x y : K) :
    dist (WithAbs.toAbs (av i) y) (algebraMap K ((j : ι) → WithAbs (av j)) x i) =
      av i (x - y) := by
  simpa [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply] using
    (av i).map_neg (x - y)
theorem exists_forall_sub_lt {ι : Type*} [Finite ι] (v : ι → Valuation K ℤᵐ⁰)
    (h_nontrivial : ∀ i, (v i).IsNontrivial)
    (h_inequiv : Pairwise fun i j ↦ ¬(v i).IsEquiv (v j))
    (a : ι → K) (ε : ι → ℤᵐ⁰) (hε : ∀ i, ε i ≠ 0) :
    ∃ x : K, ∀ i, v i (x - a i) < ε i := by
  classical
  let av : ι → AbsoluteValue K ℝ := fun i ↦ (v i).toRealAbsoluteValue
  have hav : ∀ i, av i = (v i).toRealAbsoluteValue := fun _ ↦ rfl
  have hav_nontrivial : ∀ i, (av i).IsNontrivial := fun i ↦
    (toRealAbsoluteValue_isNontrivial_iff (v i)).mpr (h_nontrivial i)
  have hav_inequiv : Pairwise fun i j ↦ ¬(av i).IsEquiv (av j) := by
    intro i j hij h
    exact h_inequiv hij ((toRealAbsoluteValue_isEquiv_iff (v i) (v j)).mp h)
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      exact ⟨0, fun i ↦ isEmptyElim i⟩
  | inr hι =>
      let _ := Fintype.ofFinite ι
      let radius : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
        (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0) (ε i) : ℝ)
      have hradius : 0 < radius := by
        refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
        exact_mod_cast WithZeroMulInt.toNNReal_pos (by norm_num : (2 : ℝ≥0) ≠ 0) (hε i)
      obtain ⟨x, hx⟩ :=
        (AbsoluteValue.denseRange_algebraMap_pi hav_nontrivial hav_inequiv).exists_dist_lt
          (fun i ↦ WithAbs.toAbs (av i) (a i)) hradius
      refine ⟨x, fun i ↦ ?_⟩
      have hxi : dist (WithAbs.toAbs (av i) (a i))
          ((algebraMap K ((j : ι) → WithAbs (av j)) x) i) < radius :=
        (dist_pi_lt_iff hradius).mp hx i
      rw [dist_toAbs_algebraMap_pi, hav i, toRealAbsoluteValue_apply] at hxi
      have hiradius : radius ≤
          (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0) (ε i) : ℝ) :=
        Finset.inf'_le _ (Finset.mem_univ i)
      exact withZeroMulIntToReal_strictMono.lt_iff_lt.mp (hxi.trans_le hiradius)
theorem exists_forall_sub_eq_exp {ι : Type*} [Finite ι] (v : ι → Valuation K ℤᵐ⁰)
    (h_surjective : ∀ i, Function.Surjective (v i))
    (h_inequiv : Pairwise fun i j ↦ ¬(v i).IsEquiv (v j))
    (a : ι → K) (r : ι → ℤ) :
    ∃ x : K, ∀ i, v i (x - a i) = WithZero.exp (-(r i)) := by
  choose p hp using fun i ↦ h_surjective i (WithZero.exp (-(r i)))
  obtain ⟨x, hx⟩ := exists_forall_sub_lt v
    (fun i ↦ by
      obtain ⟨u, hu⟩ := h_surjective i (WithZero.exp (-1))
      exact ⟨u, by simp [hu], by simp [hu]⟩)
    h_inequiv (fun i ↦ a i + p i)
    (fun i ↦ WithZero.exp (-(r i))) (fun _ ↦ WithZero.exp_ne_zero)
  refine ⟨x, fun i ↦ ?_⟩
  have hshift : x - a i = (x - (a i + p i)) + p i := by ring
  have hlt : v i (x - (a i + p i)) < v i (p i) := hp i ▸ hx i
  rw [hshift, (v i).map_add_eq_of_lt_right hlt, hp i]
end Field
end Valuation
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Approximation
section
section
open scoped WithZero
namespace TauCeti.Place
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
section Approximation
variable {ι : Type*} [Finite ι] {P : ι → Place k F}
theorem exists_forall_ord_sub_eq (hP : Function.Injective P) (f : ι → F) (r : ι → ℤ) :
    ∃ g : F, ∀ i, (P i).ord (g - f i) = r i := by
  obtain ⟨g, hg⟩ :=
    Valuation.exists_forall_sub_eq_exp (fun i ↦ (P i).valuation)
      (fun i ↦ (P i).valuation_surjective)
      (fun _ _ hij ↦ by simpa only [valuation_isEquiv_iff] using hP.ne hij) f r
  refine ⟨g, fun i ↦ ?_⟩
  have hne : g - f i ≠ 0 :=
    (P i).valuation.ne_zero_iff.mp (by rw [hg i]; exact WithZero.exp_ne_zero)
  exact ((P i).ord_eq_iff_valuation_eq_exp_neg hne).mpr (hg i)
theorem exists_forall_ord_eq (hP : Function.Injective P) (r : ι → ℤ) :
    ∃ g : F, ∀ i, (P i).ord g = r i := by
  simpa using exists_forall_ord_sub_eq hP 0 r
theorem exists_ne_zero_forall_ord_eq (hP : Function.Injective P) (r : ι → ℤ) :
    ∃ g : F, g ≠ 0 ∧ ∀ i, (P i).ord g = r i := by
  obtain ⟨g, hg⟩ := exists_forall_ord_eq hP r
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨1, one_ne_zero, fun i ↦ by simpa using hg i⟩
  · exact ⟨g, hg0, hg⟩
theorem exists_forall_mem_ord_sub_eq (s : Finset (Place k F)) (f : Place k F → F)
    (r : Place k F → ℤ) : ∃ g : F, ∀ P ∈ s, P.ord (g - f P) = r P := by
  obtain ⟨g, hg⟩ :=
    exists_forall_ord_sub_eq (P := fun P : {P // P ∈ s} ↦ (P : Place k F)) Subtype.val_injective
      (fun P ↦ f P) (fun P ↦ r P)
  exact ⟨g, fun P hP ↦ hg ⟨P, hP⟩⟩
theorem exists_forall_mem_valuation_sub_le (s : Finset (Place k F)) (f : Place k F → F)
    (r : Place k F → ℤ) :
    ∃ g : F, ∀ P ∈ s, P.valuation (g - f P) ≤ WithZero.exp (r P) := by
  obtain ⟨g, hg⟩ := exists_forall_mem_ord_sub_eq s f fun P ↦ -r P
  refine ⟨g, fun P hP ↦ ?_⟩
  rcases eq_or_ne (g - f P) 0 with h | h
  · simp [h]
  · rw [P.valuation_eq_exp_neg_ord h, hg P hP, neg_neg]
theorem exists_forall_mem_ord_eq (s : Finset (Place k F)) (r : Place k F → ℤ) :
    ∃ g : F, ∀ P ∈ s, P.ord g = r P := by
  simpa using exists_forall_mem_ord_sub_eq s 0 r
theorem exists_ne_zero_forall_mem_ord_eq (s : Finset (Place k F)) (r : Place k F → ℤ) :
    ∃ g : F, g ≠ 0 ∧ ∀ P ∈ s, P.ord g = r P := by
  obtain ⟨g, hg0, hg⟩ :=
    exists_ne_zero_forall_ord_eq (P := fun P : {P // P ∈ s} ↦ (P : Place k F))
      Subtype.val_injective fun P ↦ r P
  exact ⟨g, hg0, fun P hP ↦ hg ⟨P, hP⟩⟩
end Approximation
section Independence
variable (P : Place k F) (s : Finset (Place k F))
theorem exists_ord_eq_one_and_forall_mem_ord_eq_zero :
    ∃ t : F, P.ord t = 1 ∧ ∀ Q ∈ s, Q ≠ P → Q.ord t = 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_forall_mem_ord_eq (insert P s) fun Q ↦ if Q = P then 1 else 0
  refine ⟨t, ?_, fun Q hQ hQP ↦ ?_⟩
  · simpa using ht P (Finset.mem_insert_self P s)
  · simpa [hQP] using ht Q (Finset.mem_insert_of_mem hQ)
theorem exists_residue_eq_and_forall_mem_ord_eq (y : P.ResidueField) (r : Place k F → ℤ) :
    ∃ g : F, ∃ hg : g ∈ P.integers,
      IsLocalRing.residue P.integers ⟨g, hg⟩ = y ∧ ∀ Q ∈ s, Q ≠ P → Q.ord g = r Q := by
  classical
  obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective (R := P.integers) y
  obtain ⟨g, hg⟩ := exists_forall_mem_ord_sub_eq (insert P s)
    (fun Q ↦ if Q = P then (z : F) else 0) (fun Q ↦ if Q = P then 1 else r Q)
  have hgP : P.ord (g - (z : F)) = 1 := by simpa using hg P (Finset.mem_insert_self P s)
  have hsub : g - (z : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hmem : g ∈ P.integers := by
    have hrw : g = g - (z : F) + (z : F) := by ring
    rw [hrw]
    exact add_mem hsub z.2
  refine ⟨g, hmem, ?_, fun Q hQ hQP ↦ ?_⟩
  · have hne : g - (z : F) ≠ 0 := fun h ↦ by simp [h] at hgP
    have hvaluation : P.valuation (g - (z : F)) < 1 := by
      rw [P.valuation_eq_exp_neg_ord hne, hgP, ← WithZero.exp_zero (M := ℤ),
        WithZero.exp_lt_exp]
      norm_num
    have key : IsLocalRing.residue P.integers (⟨g, hmem⟩ - z) = 0 := by
      rw [P.residue_eq_zero_iff_valuation_lt_one]
      simpa only [AddSubgroupClass.coe_sub] using hvaluation
    rw [map_sub, sub_eq_zero] at key
    rw [key, hz]
  · simpa [hQP] using hg Q (Finset.mem_insert_of_mem hQ)
variable {P}
theorem exists_ord_pos_and_ord_neg {Q : Place k F} (h : P ≠ Q) :
    ∃ g : F, 0 < P.ord g ∧ Q.ord g < 0 := by
  classical
  obtain ⟨g, hg⟩ :=
    exists_forall_mem_ord_eq ({P, Q} : Finset (Place k F)) fun R ↦ if R = P then 1 else -1
  refine ⟨g, ?_, ?_⟩
  · have hgP : P.ord g = 1 := by simpa using hg P (Finset.mem_insert_self P {Q})
    omega
  · have hgQ : Q.ord g = -1 := by simpa [h.symm] using hg Q (by simp)
    omega
theorem exists_mem_integers_notMem_integers {Q : Place k F} (h : P ≠ Q) :
    ∃ g : F, g ∈ P.integers ∧ g ∉ Q.integers := by
  obtain ⟨g, hgP, hgQ⟩ := exists_ord_pos_and_ord_neg h
  exact ⟨g, P.mem_integers_iff_ord_nonneg.mpr hgP.le,
    fun hg ↦ absurd (Q.mem_integers_iff_ord_nonneg.mp hg) (by omega)⟩
end Independence
section Residues
variable {ι : Type*} [Finite ι] {P : ι → Place k F}
theorem exists_forall_valuation_sub_lt_one (hP : Function.Injective P) (z : ι → F) :
    ∃ g : F, ∀ i, (P i).valuation (g - z i) < 1 := by
  obtain ⟨g, hg⟩ := exists_forall_ord_sub_eq hP z fun _ ↦ 1
  refine ⟨g, fun i ↦ ?_⟩
  have hi := hg i
  have hne : g - z i ≠ 0 := fun h ↦ by simp [h] at hi
  rw [(P i).valuation_eq_exp_neg_ord hne, hi, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num
theorem exists_forall_residue_eq (hP : Function.Injective P) (y : ∀ i, (P i).ResidueField) :
    ∃ g : F, ∃ hg : ∀ i, g ∈ (P i).integers,
      ∀ i, IsLocalRing.residue (P i).integers ⟨g, hg i⟩ = y i := by
  choose z hz using fun i ↦ IsLocalRing.residue_surjective (y i)
  obtain ⟨g, hg⟩ := exists_forall_valuation_sub_lt_one hP fun i ↦ (z i : F)
  have hsub : ∀ i, g - (z i : F) ∈ (P i).integers := fun i ↦
    (P i).mem_integers_iff.mpr (hg i).le
  have hmem : ∀ i, g ∈ (P i).integers := by
    intro i
    have : g = g - (z i : F) + (z i : F) := by ring
    rw [this]
    exact add_mem (hsub i) (z i).2
  refine ⟨g, hmem, fun i ↦ ?_⟩
  have key : IsLocalRing.residue (P i).integers (⟨g, hmem i⟩ - z i) = 0 := by
    rw [(P i).residue_eq_zero_iff_valuation_lt_one]
    simpa using hg i
  rw [map_sub, sub_eq_zero] at key
  rw [key, hz i]
end Residues
end TauCeti.Place
end
end
