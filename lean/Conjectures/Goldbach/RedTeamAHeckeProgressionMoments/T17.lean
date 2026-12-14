import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T16

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
section
section
open scoped WithZero
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable (k F)
private theorem exists_linearIndependent_residue (P' : Place k' F') :
    ∃ z : Fin (relativeDegree k F P') → P'.integers,
      LinearIndependent (P'.restrict k F).ResidueField
        fun j ↦ IsLocalRing.residue P'.integers (z j) := by
  set B := Module.finBasisOfFinrankEq (P'.restrict k F).ResidueField P'.ResidueField
    (relativeDegree_def k F P').symm
  choose z hz using fun j : Fin (relativeDegree k F P') ↦
    IsLocalRing.residue_surjective (R := P'.integers) (B j)
  exact ⟨z, by simpa only [hz] using B.linearIndependent⟩
private theorem sum_block_ne_zero_and_ord_le (P' : Place k' F') {ι : Type*} [Fintype ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι × Fin (ramificationIdx F P') → (P'.restrict k F).integers)
    {j₀ : ι} {l₀ : Fin (ramificationIdx F P')} (hb₀ : IsUnit (b (j₀, l₀)))
    {t : F'} (ht : P'.ord t = 1) :
    (∑ q : ι × Fin (ramificationIdx F P'),
        algebraMap F F' ((b q : F)) * ((s q.1 : F') * t ^ (q.2 : ℕ))) ≠ 0 ∧
      P'.ord (∑ q : ι × Fin (ramificationIdx F P'),
        algebraMap F F' ((b q : F)) * ((s q.1 : F') * t ^ (q.2 : ℕ))) ≤ ((l₀ : ℕ) : ℤ) := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hb₀ne : ((b (j₀, l₀) : F)) ≠ 0 := by
    intro h
    refine hb₀.ne_zero ?_
    ext
    simpa using h
  set A : Fin (ramificationIdx F P') → F' := fun l ↦
    ∑ j, algebraMap F F' ((b (j, l) : F)) * (s j : F') with hA
  have hAdvd : ∀ l, (ramificationIdx F P' : ℤ) ∣ P'.ord (A l) := fun l ↦
    ramificationIdx_dvd_ord_sum_of_linearIndependent_residue k F P' s hind _
  have hA₀ne : A l₀ ≠ 0 :=
    sum_ne_zero_of_linearIndependent_residue k F P' s hind (fun j ↦ ((b (j, l₀) : F)))
      (i₁ := j₀) hb₀ne
  have hA₀ord : P'.ord (A l₀) = 0 :=
    ord_sum_eq_zero_of_isUnit k F P' s hind (fun j ↦ b (j, l₀)) (i₀ := j₀) hb₀
  set T : Fin (ramificationIdx F P') → F' := fun l ↦ A l * t ^ (l : ℕ) with hT
  have hTord : ∀ l, T l ≠ 0 →
      ∃ m : ℤ, P'.ord (T l) = (ramificationIdx F P' : ℤ) * m + (l : ℕ) := by
    intro l hl
    have hAl : A l ≠ 0 := fun h ↦ hl (by simp [hT, h])
    obtain ⟨m, hm⟩ := hAdvd l
    exact ⟨m, by rw [hT, P'.ord_mul hAl (pow_ne_zero _ ht0), P'.ord_pow, hm, ht, mul_one]⟩
  have hT₀ : T l₀ ≠ 0 := by rw [hT]; exact mul_ne_zero hA₀ne (pow_ne_zero _ ht0)
  have hsum : (∑ q : ι × Fin (ramificationIdx F P'),
      algebraMap F F' ((b q : F)) * ((s q.1 : F') * t ^ (q.2 : ℕ))) = ∑ l, T l := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hT, hA]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  refine ⟨sum_ne_zero_of_ord_eq_mul_add_natCast P' T hTord hT₀, ?_⟩
  calc P'.ord (∑ l, T l) ≤ P'.ord (T l₀) :=
        ord_sum_le_of_ord_eq_mul_add_natCast P' T hTord hT₀
    _ = ((l₀ : ℕ) : ℤ) := by
        rw [hT, P'.ord_mul hA₀ne (pow_ne_zero _ ht0), P'.ord_pow, hA₀ord, ht, mul_one, zero_add]
private theorem linearIndependent_mul_pow_of_forall_linearIndependent_residue {ι : Type*}
    [Finite ι] {Q : ι → Place k' F'} {P : Place k F}
    (hQP : ∀ i, (Q i).restrict k F = P)
    {τ : ι → F'} (hτone : ∀ i, (Q i).ord (τ i) = 1)
    (hτint : ∀ i m, m ≠ i → 0 ≤ (Q m).ord (τ i))
    {w : ∀ i, Fin (relativeDegree k F (Q i)) → F'} (hwmem : ∀ i j, w i j ∈ (Q i).integers)
    (hwN : ∀ (i : ι) (j : Fin (relativeDegree k F (Q i))) (m : ι), m ≠ i →
      (ramificationIdx F (Q m) : ℤ) ≤ (Q m).ord (w i j))
    (hindres : ∀ i, LinearIndependent ((Q i).restrict k F).ResidueField
      fun j ↦ IsLocalRing.residue (Q i).integers (⟨w i j, hwmem i j⟩ : (Q i).integers)) :
    LinearIndependent F
      (fun p : Σ i : ι, Fin (relativeDegree k F (Q i)) × Fin (ramificationIdx F (Q i)) ↦
        w p.1 p.2.1 * τ p.1 ^ (p.2.2 : ℕ)) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  set V : (Σ i : ι, Fin (relativeDegree k F (Q i)) × Fin (ramificationIdx F (Q i))) → F' :=
    fun p ↦ w p.1 p.2.1 * τ p.1 ^ (p.2.2 : ℕ) with hV
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hex
  obtain ⟨p₁, hp₁⟩ := not_forall.mp hex
  obtain ⟨⟨i₀, j₀, l₀⟩, hg₀, hbP⟩ := P.exists_ne_zero_forall_div_mem_integers g hp₁
  have hbmem : ∀ p, g p / g ⟨i₀, j₀, l₀⟩ ∈ ((Q i₀).restrict k F).integers := fun p ↦ by
    rw [hQP i₀]
    exact hbP p
  set b : (Σ i : ι, Fin (relativeDegree k F (Q i)) × Fin (ramificationIdx F (Q i))) →
    ((Q i₀).restrict k F).integers := fun p ↦ ⟨g p / g ⟨i₀, j₀, l₀⟩, hbmem p⟩
  have hbcoe : ∀ p, ((b p : F)) = g p / g ⟨i₀, j₀, l₀⟩ := fun _ ↦ rfl
  have hb₀ : b ⟨i₀, j₀, l₀⟩ = 1 := Subtype.ext (by simp [hbcoe, div_self hg₀])
  set Z : ι → F' := fun i ↦
    ∑ q : Fin (relativeDegree k F (Q i)) × Fin (ramificationIdx F (Q i)),
      algebraMap F F' ((b ⟨i, q⟩ : F)) * V ⟨i, q⟩ with hZ
  have hZsum : ∑ i, Z i = 0 := by
    have hgsum : ∑ p, algebraMap F F' ((b p : F)) * V p = 0 := by
      have hterm : ∑ p, algebraMap F F' ((b p : F)) * V p =
          (algebraMap F F' (g ⟨i₀, j₀, l₀⟩))⁻¹ * ∑ p, g p • V p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hbcoe, div_eq_inv_mul, map_mul, map_inv₀, Algebra.smul_def]
        ring
      rw [hterm, hg, mul_zero]
    calc ∑ i, Z i = ∑ p, algebraMap F F' ((b p : F)) * V p := by
          simp only [hZ]
          rw [Finset.sum_sigma', Finset.univ_sigma_univ]
      _ = 0 := hgsum
  obtain ⟨hZne, hZord⟩ : Z i₀ ≠ 0 ∧ (Q i₀).ord (Z i₀) ≤ ((l₀ : ℕ) : ℤ) := by
    have hblock := sum_block_ne_zero_and_ord_le k F (Q i₀)
      (fun j ↦ (⟨w i₀ j, hwmem i₀ j⟩ : (Q i₀).integers)) (hindres i₀)
      (fun q ↦ b ⟨i₀, q⟩) (j₀ := j₀) (l₀ := l₀) (hb₀ ▸ isUnit_one) (hτone i₀)
    simpa only [hZ, hV] using hblock
  have hZm : ∀ m, m ≠ i₀ →
      (Q i₀).valuation (Z m) ≤ WithZero.exp (-(ramificationIdx F (Q i₀) : ℤ)) := by
    intro m hm
    simp only [hZ]
    refine Valuation.map_sum_le _ fun q _ ↦ ?_
    have hb1 : (Q i₀).valuation (algebraMap F F' ((b ⟨m, q⟩ : F))) ≤ 1 := by
      refine (Q i₀).mem_integers_iff.mp ((Q i₀).mem_integers_iff_ord_nonneg.mpr ?_)
      rw [ord_algebraMap_restrict k F (Q i₀) ((b ⟨m, q⟩ : F))]
      exact mul_nonneg (by positivity)
        (((Q i₀).restrict k F).mem_integers_iff_ord_nonneg.mp (b ⟨m, q⟩).2)
    have hwval : (Q i₀).valuation (w m q.1) ≤
        WithZero.exp (-(ramificationIdx F (Q i₀) : ℤ)) := by
      have hne : w m q.1 ≠ 0 := by
        intro h
        have hh := hwN m q.1 i₀ (Ne.symm hm)
        have he := ramificationIdx_pos (F := F) (Q i₀)
        rw [h, ord_zero] at hh
        omega
      rw [(Q i₀).valuation_eq_exp_neg_ord hne]
      exact WithZero.exp_le_exp.2 (neg_le_neg (hwN m q.1 i₀ (Ne.symm hm)))
    have hτval : (Q i₀).valuation (τ m ^ (q.2 : ℕ)) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one' ((Q i₀).mem_integers_iff.mp
        ((Q i₀).mem_integers_iff_ord_nonneg.mpr (hτint m i₀ (Ne.symm hm)))) _
    simp only [hV]
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' hb1).trans ((mul_le_of_le_one_right' hτval).trans hwval)
  have hlt : ∀ m ∈ (Finset.univ : Finset ι) \ {i₀},
      (Q i₀).valuation (Z m) < (Q i₀).valuation (Z i₀) := by
    intro m hmem
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hmem
    refine lt_of_le_of_lt (hZm m hmem.2) ?_
    rw [(Q i₀).valuation_eq_exp_neg_ord hZne, WithZero.exp_lt_exp]
    omega
  have hval := (Q i₀).valuation.map_sum_eq_of_lt (Finset.mem_univ i₀) hlt
  rw [hZsum, map_zero] at hval
  exact ((Valuation.ne_zero_iff _).mpr hZne) hval.symm
private theorem sum_relativeDegree_mul_ramificationIdx_le_finrank {ι : Type*} [Fintype ι]
    {Q : ι → Place k' F'} (hQ : Function.Injective Q) {P : Place k F}
    (hQP : ∀ i, (Q i).restrict k F = P) :
    ∑ i, relativeDegree k F (Q i) * ramificationIdx F (Q i) ≤ Module.finrank F F' := by
  classical
  set N : ℕ := Module.finrank F F' with hNdef
  obtain ⟨τ, hτ⟩ : ∃ τ : ι → F', ∀ i m, (Q m).ord (τ i) = if m = i then 1 else 0 := by
    choose τ hτ using fun i : ι ↦ exists_forall_ord_eq hQ fun m ↦ if m = i then (1 : ℤ) else 0
    exact ⟨τ, hτ⟩
  choose z hz using fun i : ι ↦ exists_linearIndependent_residue k F (Q i)
  have happrox : ∀ (i : ι) (j : Fin (relativeDegree k F (Q i))), ∃ x : F',
      (Q i).ord (x - (z i j : F')) = 1 ∧ ∀ m, m ≠ i → (Q m).ord x = (N : ℤ) := by
    intro i j
    obtain ⟨x, hx⟩ := exists_forall_ord_sub_eq hQ (fun m ↦ if m = i then (z i j : F') else 0)
      fun m ↦ if m = i then 1 else (N : ℤ)
    exact ⟨x, by simpa using hx i, fun m hm ↦ by simpa [hm] using hx m⟩
  choose w hw hwN using happrox
  have hwmem : ∀ i j, w i j ∈ (Q i).integers := by
    intro i j
    have h1 : (Q i).valuation (w i j - (z i j : F')) ≤ 1 :=
      (Q i).mem_integers_iff.mp ((Q i).mem_integers_iff_ord_nonneg.mpr (by rw [hw i j]; omega))
    have h2 : (Q i).valuation ((z i j : F')) ≤ 1 := (Q i).mem_integers_iff.mp (z i j).2
    have h3 := (Q i).valuation.map_add_le h1 h2
    rw [show w i j - (z i j : F') + (z i j : F') = w i j by ring] at h3
    exact (Q i).mem_integers_iff.mpr h3
  have hindres : ∀ i, LinearIndependent ((Q i).restrict k F).ResidueField
      fun j ↦ IsLocalRing.residue (Q i).integers (⟨w i j, hwmem i j⟩ : (Q i).integers) := by
    intro i
    have hwres : ∀ j, IsLocalRing.residue (Q i).integers ⟨w i j, hwmem i j⟩ =
        IsLocalRing.residue (Q i).integers (z i j) := by
      intro j
      have hdord : (Q i).ord (((⟨w i j, hwmem i j⟩ : (Q i).integers) - z i j :
          (Q i).integers) : F') = 1 := hw i j
      have hd0 : (((⟨w i j, hwmem i j⟩ : (Q i).integers) - z i j : (Q i).integers) : F') ≠ 0 := by
        intro h
        rw [h, ord_zero] at hdord
        omega
      have hzero := ((Q i).residue_eq_zero_iff_ord_pos hd0).mpr (by rw [hdord]; omega)
      rwa [map_sub, sub_eq_zero] at hzero
    simpa only [hwres] using hz i
  have hind :=
    linearIndependent_mul_pow_of_forall_linearIndependent_residue k F hQP
      (fun i ↦ by simpa using hτ i i) (fun i m hm ↦ by simp [hτ i m, hm]) hwmem
      (fun i j m hm ↦ by
        rw [hwN i j m hm, hNdef]
        exact_mod_cast ramificationIdx_le_finrank F (Q m)) hindres
  simpa [Fintype.card_sigma, Fintype.card_prod] using hind.fintype_card_le_finrank
theorem sum_ramificationIdx_mul_relativeDegree_le_finrank (P : Place k F)
    (s : Finset (Place k' F')) (hs : ∀ P' ∈ s, P'.restrict k F = P) :
    ∑ P' ∈ s, ramificationIdx F P' * relativeDegree k F P' ≤ Module.finrank F F' := by
  have key := sum_relativeDegree_mul_ramificationIdx_le_finrank k F
    (Q := fun P' : {P' // P' ∈ s} ↦ (P' : Place k' F')) Subtype.val_injective
    (P := P) fun P' ↦ hs P' P'.2
  rw [← Finset.sum_coe_sort s fun P' ↦ ramificationIdx F P' * relativeDegree k F P']
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun P' _ ↦ mul_comm _ _)) key
private theorem one_le_ramificationIdx_mul_relativeDegree (P' : Place k' F') :
    1 ≤ ramificationIdx F P' * relativeDegree k F P' := by
  simpa using Nat.mul_le_mul (ramificationIdx_pos F P') (one_le_relativeDegree k F P')
theorem finite_setOf_restrict_eq (P : Place k F) :
    {P' : Place k' F' | P'.restrict k F = P}.Finite := by
  rw [← Set.not_infinite]
  intro hinf
  obtain ⟨t, hts, hcard⟩ := hinf.exists_subset_card_eq (Module.finrank F F' + 1)
  have hle := sum_ramificationIdx_mul_relativeDegree_le_finrank k F P t fun P' hP' ↦ hts hP'
  have hge := Finset.card_nsmul_le_sum t
    (fun P' ↦ ramificationIdx F P' * relativeDegree k F P') 1
    fun P' _ ↦ one_le_ramificationIdx_mul_relativeDegree k F P'
  simp only [smul_eq_mul, mul_one] at hge
  omega
instance finite_restrict_eq (P : Place k F) :
    Finite {P' : Place k' F' // P'.restrict k F = P} :=
  (finite_setOf_restrict_eq k F P).to_subtype
theorem ncard_setOf_restrict_eq_le_finrank (P : Place k F) :
    {P' : Place k' F' | P'.restrict k F = P}.ncard ≤ Module.finrank F F' := by
  have hfin := finite_setOf_restrict_eq (k' := k') (F' := F') k F P
  have hle := sum_ramificationIdx_mul_relativeDegree_le_finrank k F P hfin.toFinset
    fun P' hP' ↦ hfin.mem_toFinset.mp hP'
  have hge := Finset.card_nsmul_le_sum hfin.toFinset
    (fun P' ↦ ramificationIdx F P' * relativeDegree k F P') 1
    fun P' _ ↦ one_le_ramificationIdx_mul_relativeDegree k F P'
  simp only [smul_eq_mul, mul_one] at hge
  rw [Set.ncard_eq_toFinset_card _ hfin]
  omega
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.AffineModel.Extension
section
section
open IsDedekindDomain
namespace TauCeti
namespace Place
universe u u' v v' w w'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable {R : Type w} [CommRing R] [Algebra R F]
variable {S : Type w'} [CommRing S] [Algebra S F']
variable [Algebra R S] [Algebra R F'] [IsScalarTower R S F'] [IsScalarTower R F F']
section Chart
include F F'
variable [IsDedekindDomain R] [IsDedekindDomain S] [IsFractionRing R F]
private theorem isTorsionFree : Module.IsTorsionFree R S :=
  .of_smul_eq_zero fun r s hrs ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at hrs
    exact hrs.imp
      (fun h ↦ algebraMap_injective_of_field_isFractionRing R S F F' (by rw [h, map_zero])) id
end Chart
variable [Algebra.IsIntegral F F']
section Restrict
variable (k F) (P' : Place k' F')
section FiniteOnModel
variable (hS : ∀ s : S, algebraMap S F' s ∈ P'.integers)
include hS
theorem algebraMap_mem_integers_restrict (r : R) :
    algebraMap R F r ∈ (P'.restrict k F).integers := by
  rw [mem_integers_restrict_iff, ← IsScalarTower.algebraMap_apply R F F',
    IsScalarTower.algebraMap_apply R S F']
  exact hS _
variable [IsFractionRing R F] [IsFractionRing S F']
theorem center_liesOver :
    (P'.center hS).asIdeal.LiesOver
      ((P'.restrict k F).center (R := R) (algebraMap_mem_integers_restrict k F P' hS)).asIdeal := by
  constructor
  · refine Ideal.ext fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have hr' : algebraMap R S r ≠ 0 :=
      fun h ↦ hr (algebraMap_injective_of_field_isFractionRing R S F F' (by rw [h, map_zero]))
    rw [Ideal.mem_under, mem_center_asIdeal_iff_ord_pos _ _ hr,
      mem_center_asIdeal_iff_ord_pos _ _ hr', ← IsScalarTower.algebraMap_apply R S F',
      IsScalarTower.algebraMap_apply R F F', ord_algebraMap_pos_iff k F P']
section Dedekind
variable [IsDedekindDomain R] [IsDedekindDomain S]
include k in
theorem ramificationIdx_eq_ramificationIdx_center :
    ramificationIdx F P' = (P'.center hS).asIdeal.ramificationIdx R := by
  have := isTorsionFree (F := F) (F' := F') (R := R) (S := S)
  have := center_liesOver (R := R) k F P' hS
  set hR := algebraMap_mem_integers_restrict (R := R) k F P' hS
  set 𝔭 := (P'.restrict k F).center hR
  refine ramificationIdx_eq_of_forall_ord_eq k F P' fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : algebraMap F F' x ≠ 0 := by simpa using hx
  have key := HeightOneSpectrum.valuation_liesOver F' 𝔭 (P'.center hS) x
  rw [(P'.restrict k F).valuation_center hR, P'.valuation_center hS,
    (P'.restrict k F).valuation_eq_exp_neg_ord hx, ← WithZero.exp_nsmul, nsmul_eq_mul] at key
  rw [P'.ord_eq_iff_valuation_eq_exp_neg hx', ← key]
  ring_nf
section ResidueDegree
variable [Algebra k R] [IsScalarTower k R F] [Algebra k' S] [IsScalarTower k' S F']
theorem relativeDegree_eq_inertiaDeg_center :
    relativeDegree k F P' = (P'.center hS).asIdeal.inertiaDeg R := by
  have := center_liesOver (R := R) k F P' hS
  set hR := algebraMap_mem_integers_restrict (R := R) k F P' hS
  rw [Ideal.inertiaDeg_eq_of_isMaximal ((P'.restrict k F).center hR).asIdeal
    (P'.center hS).asIdeal, relativeDegree_def]
  refine (Algebra.finrank_eq_of_equiv_equiv
    ((P'.restrict k F).quotientAlgEquivResidueField hR).toRingEquiv
    (P'.quotientAlgEquivResidueField hS).toRingEquiv ?_).symm
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ ?_)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, Ideal.Quotient.algebraMap_mk_of_liesOver,
    quotientAlgEquivResidueField_mk, residueHom_apply,
    IsLocalRing.ResidueField.algebraMap_residue]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_algebraMap_integers, ← IsScalarTower.algebraMap_apply R F F',
    IsScalarTower.algebraMap_apply R S F']
end ResidueDegree
end Dedekind
end FiniteOnModel
end Restrict
section FiniteExtension
variable [IsDedekindDomain R] [IsFractionRing R F] [Algebra k R] [IsScalarTower k R F]
variable (k F) (𝔭 : HeightOneSpectrum R)
variable [Module.Finite R S]
theorem algebraMap_mem_integers_of_restrict_eq_ofPrime {P' : Place k' F'}
    (h : P'.restrict k F = ofPrime k F 𝔭) (s : S) : algebraMap S F' s ∈ P'.integers := by
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  refine P'.mem_integers_of_isIntegral (R := R) (fun r ↦ ?_)
    ((Algebra.IsIntegral.isIntegral (R := R) s).map (IsScalarTower.toAlgHom R S F'))
  rw [IsScalarTower.algebraMap_apply R F F', ← mem_integers_restrict_iff k F P', h]
  exact algebraMap_mem_integers_ofPrime k F 𝔭 r
private theorem center_restrict_eq {P' : Place k' F'} (h : P'.restrict k F = ofPrime k F 𝔭) :
    (P'.restrict k F).center (algebraMap_mem_integers_restrict (R := R) k F P'
      (algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 h)) = 𝔭 :=
  ((P'.restrict k F).eq_center _ (by rw [h, valuation_ofPrime])).symm
variable [IsFractionRing S F']
private theorem center_liesOver_of_restrict_eq_ofPrime {P' : Place k' F'}
    (h : P'.restrict k F = ofPrime k F 𝔭) :
    (P'.center (algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 h)).asIdeal.LiesOver
      𝔭.asIdeal := by
  have hlies := center_liesOver (R := R) k F P'
    (algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 h)
  rwa [center_restrict_eq (S := S) k F 𝔭 h] at hlies
end FiniteExtension
section OfPrime
variable [IsDedekindDomain R] [IsDedekindDomain S] [IsFractionRing R F] [IsFractionRing S F']
variable [Algebra k' S] [IsScalarTower k' S F']
variable (k F)
include k in
theorem ramificationIdx_ofPrime (𝔓 : HeightOneSpectrum S) :
    ramificationIdx F (ofPrime k' F' 𝔓) = 𝔓.asIdeal.ramificationIdx R := by
  rw [ramificationIdx_eq_ramificationIdx_center (R := R) k F (ofPrime k' F' 𝔓)
    (algebraMap_mem_integers_ofPrime k' F' 𝔓), center_ofPrime]
variable [Algebra k R] [IsScalarTower k R F]
variable (𝔭 : HeightOneSpectrum R)
include k in
theorem restrict_ofPrime (𝔓 : HeightOneSpectrum S) [𝔓.asIdeal.LiesOver 𝔭.asIdeal] :
    (ofPrime k' F' 𝔓).restrict k F = ofPrime k F 𝔭 := by
  have hS := algebraMap_mem_integers_ofPrime k' F' 𝔓
  have hlies := center_liesOver (R := R) k F (ofPrime k' F' 𝔓) hS
  rw [center_ofPrime] at hlies
  have h𝔭 : ((ofPrime k' F' 𝔓).restrict k F).center
      (algebraMap_mem_integers_restrict (R := R) k F (ofPrime k' F' 𝔓) hS) = 𝔭 :=
    HeightOneSpectrum.ext (hlies.over.trans (Ideal.over_def 𝔓.asIdeal 𝔭.asIdeal).symm)
  rw [← h𝔭, ofPrime_center]
theorem relativeDegree_ofPrime (𝔓 : HeightOneSpectrum S) :
    relativeDegree k F (ofPrime k' F' 𝔓) = 𝔓.asIdeal.inertiaDeg R := by
  rw [relativeDegree_eq_inertiaDeg_center (R := R) k F (ofPrime k' F' 𝔓)
    (algebraMap_mem_integers_ofPrime k' F' 𝔓), center_ofPrime]
variable [Module.Finite R S]
noncomputable def restrictOfPrimeEquivPrimesOver :
    {P' : Place k' F' // P'.restrict k F = ofPrime k F 𝔭} ≃ 𝔭.asIdeal.primesOver S :=
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  { toFun P' :=
      ⟨(P'.1.center (algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 P'.2)).asIdeal,
        inferInstance, center_liesOver_of_restrict_eq_ofPrime k F 𝔭 P'.2⟩
    invFun 𝔓 :=
      ⟨ofPrime k' F' ⟨𝔓.1, 𝔓.2.1, Ideal.ne_bot_of_mem_primesOver (A := R) 𝔭.ne_bot 𝔓.2⟩,
        have := 𝔓.2.2
        restrict_ofPrime k F 𝔭 _⟩
    left_inv P' := Subtype.ext (ofPrime_center k' F' P'.1 (algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 P'.2))
    right_inv _𝔓 := Subtype.ext (congrArg HeightOneSpectrum.asIdeal (center_ofPrime k' F' _)) }
@[simp]
theorem restrictOfPrimeEquivPrimesOver_apply_coe
    (P' : {P' : Place k' F' // P'.restrict k F = ofPrime k F 𝔭}) :
    (restrictOfPrimeEquivPrimesOver k F 𝔭 P').1 =
      (P'.1.center (algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 P'.2)).asIdeal :=
  (rfl)
@[simp]
theorem restrictOfPrimeEquivPrimesOver_symm_apply_coe (𝔓 : HeightOneSpectrum S)
    (h𝔓 : 𝔓.asIdeal ∈ 𝔭.asIdeal.primesOver S) :
    ((restrictOfPrimeEquivPrimesOver k F 𝔭).symm ⟨𝔓.asIdeal, h𝔓⟩).1 = ofPrime k' F' 𝔓 :=
  (rfl)
section Sum
variable (S)
include S in
theorem sum_ramificationIdx_mul_relativeDegree_eq_finrank {s : Finset (Place k' F')}
    (hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = ofPrime k F 𝔭) :
    ∑ P' ∈ s, ramificationIdx F P' * relativeDegree k F P' = Module.finrank F F' := by
  have := isTorsionFree (F := F) (F' := F') (R := R) (S := S)
  have : Fintype (𝔭.asIdeal.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) 𝔭.asIdeal).fintype
  have key : ∑ P' ∈ s, ramificationIdx F P' * relativeDegree k F P'
      = ∑ 𝔓 : 𝔭.asIdeal.primesOver S, 𝔓.1.ramificationIdx R * 𝔓.1.inertiaDeg R := by
    rw [← Finset.sum_coe_sort s fun P' ↦ ramificationIdx F P' * relativeDegree k F P']
    refine Fintype.sum_equiv
      ((Equiv.subtypeEquivRight hs).trans (restrictOfPrimeEquivPrimesOver k F 𝔭)) _ _ fun P' ↦ ?_
    have hSint := algebraMap_mem_integers_of_restrict_eq_ofPrime (S := S) k F 𝔭 ((hs P'.1).mp P'.2)
    rw [ramificationIdx_eq_ramificationIdx_center (R := R) k F P'.1 hSint,
      relativeDegree_eq_inertiaDeg_center (R := R) k F P'.1 hSint]
    simp
  rw [key, Ideal.sum_ramification_inertia_eq_finrank 𝔭.asIdeal S]
  exact (IsFractionRing.finrank_eq R F S F').symm
end Sum
end OfPrime
end Place
end TauCeti
end
end

-- TauCeti.Compat.A_LocalizationIdeal
section
section
end
end

-- TauCeti.RingTheory.Length
section
section
namespace TauCeti
section Ring
variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
theorem length_quotient_anti {P Q : Submodule A M} (h : P ≤ Q) :
    Module.length A (M ⧸ Q) ≤ Module.length A (M ⧸ P) := by
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti h
theorem length_quotient_eq_length_map_add_length_quotient_sup (N P : Submodule A M) :
    Module.length A (M ⧸ P) = Module.length A (N.map P.mkQ) + Module.length A (M ⧸ (P ⊔ N)) := by
  rw [← (Submodule.quotientQuotientEquivQuotientSup P N).length_eq]
  exact Module.length_eq_add_of_exact (N.map P.mkQ).subtype (N.map P.mkQ).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
theorem length_map_mkQ (N P : Submodule A M) :
    Module.length A (N.map P.mkQ) = Module.length A (↥N ⧸ Submodule.comap N.subtype P) := by
  have hker : LinearMap.ker (P.mkQ ∘ₗ N.subtype) = Submodule.comap N.subtype P := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hran : LinearMap.range (P.mkQ ∘ₗ N.subtype) = N.map P.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hran, ← hker]
  exact ((LinearMap.quotKerEquivRange (P.mkQ ∘ₗ N.subtype)).length_eq).symm
theorem length_le_of_forall_fg {c : ℕ∞} (h : ∀ N : Submodule A M, N.FG → Module.length A N ≤ c) :
    Module.length A M ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  lift c to ℕ using hc
  by_contra hlt
  rw [not_le] at hlt
  have hstep : ((c + 1 : ℕ) : ℕ∞) ≤ Module.length A M := by
    exact_mod_cast Order.add_one_le_of_lt hlt
  have hkd : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (Submodule A M) := by
    rw [← Module.coe_length]; exact_mod_cast hstep
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hkd
  have hx : ∀ i : Fin l.length, ∃ x : M, x ∈ l i.succ ∧ x ∉ l i.castSucc := fun i =>
    IsConcreteLE.exists_of_lt (l.strictMono (Fin.castSucc_lt_succ : i.castSucc < i.succ))
  choose x hx1 hx2 using hx
  set N : Submodule A M := Submodule.span A (Set.range x) with _
  have hxN : ∀ i, x i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmono : StrictMono (fun i => Submodule.comap N.subtype (l i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => by
      refine lt_of_le_of_ne (Submodule.comap_mono
        (l.strictMono (Fin.castSucc_lt_succ : i.castSucc < i.succ)).le) ?_
      intro hEq
      refine hx2 i ?_
      have hmem : (⟨x i, hxN i⟩ : N) ∈ Submodule.comap N.subtype (l i.castSucc) := by
        rw [hEq]; exact hx1 i
      simpa using hmem
  have hq : ((l.length : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (Submodule A N) :=
    Order.LTSeries.length_le_krullDim
      (LTSeries.mk l.length (fun i => Submodule.comap N.subtype (l i)) hmono)
  rw [← Module.coe_length, hl] at hq
  have hfin := h N (Submodule.fg_span (Set.finite_range x))
  have habs : ((c + 1 : ℕ) : ℕ∞) ≤ ((c : ℕ) : ℕ∞) := le_trans (by exact_mod_cast hq) hfin
  have : c + 1 ≤ c := by exact_mod_cast habs
  omega
theorem isFiniteLength_of_tower (R : Type*) [Ring R] [SMul R A] [Module R M]
    [IsScalarTower R A M] (h : IsFiniteLength R M) : IsFiniteLength A M := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower R inferInstance, isArtinian_of_tower R inferInstance⟩
theorem surjective_of_injective_of_length_eq {N : Type*} [AddCommGroup N] [Module A N]
    {f : M →ₗ[A] N} (hf : Function.Injective f) (hM : Module.length A M ≠ ⊤)
    (h : Module.length A M = Module.length A N) : Function.Surjective f := by
  have hlen := Module.length_eq_add_of_exact _ _ hf (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range f)
  rw [← h] at hlen
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← Module.length_eq_zero_iff (R := A)]
  exact WithTop.add_left_cancel hM (hlen.symm.trans (add_zero _).symm)
end Ring
section CommSemiring
open scoped Pointwise
variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
theorem map_lsmul_eq_smul (N : Submodule A M) (a : A) :
    N.map (LinearMap.lsmul A M a) = a • N := by
  rw [Submodule.pointwise_smul_def]
  exact congrArg (fun f : M →ₗ[A] M => Submodule.map f N) (LinearMap.ext fun _ => rfl)
theorem range_lsmul_eq_smul_top (a : A) :
    LinearMap.range (LinearMap.lsmul A M a) = a • (⊤ : Submodule A M) := by
  rw [← map_lsmul_eq_smul, Submodule.map_top]
@[simp]
theorem comap_subtype_map_lsmul (N : Submodule A M) (a : A) :
    Submodule.comap N.subtype (N.map (LinearMap.lsmul A M a))
      = LinearMap.range (LinearMap.lsmul A ↥N a) := by
  ext y
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map,
    LinearMap.mem_range, LinearMap.lsmul_apply]
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z : M), z.2, rfl⟩
end CommSemiring
section CommRing
open scoped Pointwise
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
theorem length_quotient_lsmul_congr {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N)
    (a : A) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M a))
      = Module.length A (N ⧸ LinearMap.range (LinearMap.lsmul A N a)) := by
  rw [range_lsmul_eq_smul_top, range_lsmul_eq_smul_top]
  exact (QuotSMulTop.congr a e).length_eq
theorem length_quotient_lsmul_le_of_forall_fg {a : A} {c : ℕ∞} (h : ∀ N : Submodule A M, N.FG →
      Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) ≤ c) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M a)) ≤ c := by
  set P : Submodule A M := LinearMap.range (LinearMap.lsmul A M a)
  refine length_le_of_forall_fg fun Q hQ => ?_
  obtain ⟨s, hs⟩ := hQ
  choose g hg using Submodule.mkQ_surjective P
  set N : Submodule A M := Submodule.span A (g '' (s : Set (M ⧸ P))) with hN
  have hNfg : N.FG := Submodule.fg_span (s.finite_toSet.image _)
  have hQeq : Q = N.map P.mkQ := by
    rw [hN, Submodule.map_span, ← hs, ← Set.image_comp]
    congr 1
    simp [hg]
  have hle : LinearMap.range (LinearMap.lsmul A ↥N a) ≤ Submodule.comap N.subtype P := by
    rintro y ⟨z, rfl⟩
    exact ⟨(z : M), rfl⟩
  calc Module.length A ↥Q = Module.length A ↥(N.map P.mkQ) := by rw [hQeq]
    _ = Module.length A (↥N ⧸ Submodule.comap N.subtype P) := length_map_mkQ N P
    _ ≤ Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) :=
        length_quotient_anti hle
    _ ≤ c := h N hNfg
theorem isFiniteLength_quotient_of_nonZeroDivisor_mem [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (I : Ideal A) {x : A} (hxI : x ∈ I) (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (A ⧸ I) := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
  exact (isFiniteLength_quotient_span_singleton A hx).of_surjective
    (f := Submodule.factor hle) (Submodule.factor_surjective hle)
theorem isFiniteLength_of_nonZeroDivisor_mem_annihilator [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Module.Finite A M] {x : A} (hxM : x ∈ Module.annihilator A M)
    (hx : x ∈ nonZeroDivisors A) : IsFiniteLength A M := by
  let _ := Module.quotientAnnihilator (R := A) (M := M)
  obtain ⟨-, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_of_nonZeroDivisor_mem (Module.annihilator A M) hxM hx)
  have : IsArtinianRing (A ⧸ Module.annihilator A M) := isArtinian_of_tower A inferInstance
  have : Module.Finite (A ⧸ Module.annihilator A M) M :=
    Module.Finite.of_restrictScalars_finite A _ M
  have : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ Module.annihilator A M)
      Ideal.Quotient.mk_surjective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, this⟩
theorem length_quotient_lsmul_ideal_eq_ord (I : Ideal A) (hI : IsFiniteLength A (A ⧸ I)) (a : A)
    (ha : a ∈ nonZeroDivisors A) :
    Module.length A (↥I ⧸ LinearMap.range (LinearMap.lsmul A ↥I a)) = Ring.ord A a := by
  have hord : Ring.ord A a = Module.length A (A ⧸ Ideal.span {a}) := rfl
  have hfin : Module.length A (A ⧸ I) ≠ ⊤ := Module.length_ne_top_iff.mpr hI
  have hexact : Module.length A (A ⧸ Submodule.map (LinearMap.lsmul A A a) I)
      = Module.length A (A ⧸ I) + Module.length A (A ⧸ Ideal.span {a}) := by
    rw [map_lsmul_eq_smul]
    exact Module.length_eq_add_of_exact (Ideal.mulQuot a I) (Ideal.quotOfMul a I)
      (Ideal.mulQuot_injective I ha) (Ideal.quotOfMul_surjective I)
      (Ideal.exact_mulQuot_quotOfMul I)
  have hleI : Submodule.map (LinearMap.lsmul A A a) I ⊔ I = I := by
    refine sup_eq_right.mpr ?_
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    simpa [LinearMap.lsmul_apply] using I.smul_mem a hx
  have hfilt := length_quotient_eq_length_map_add_length_quotient_sup I
    (Submodule.map (LinearMap.lsmul A A a) I)
  rw [hleI, length_map_mkQ, comap_subtype_map_lsmul, hexact] at hfilt
  rw [hord]
  exact (WithTop.add_left_cancel hfin (hfilt.trans (add_comm _ _))).symm
end CommRing
section LocalRing
open IsLocalRing
variable {A : Type*} [CommRing A] [IsLocalRing A]
@[simp]
theorem length_quotient_maximalIdeal_eq_one : Module.length A (A ⧸ maximalIdeal A) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
    (S := A ⧸ maximalIdeal A) Ideal.Quotient.mk_surjective]
  let _ := Ideal.Quotient.field (maximalIdeal A)
  exact instIsSimpleModule _
@[simp]
theorem length_residueField_eq_one : Module.length A (ResidueField A) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
    (S := ResidueField A) residue_surjective]
  exact instIsSimpleModule _
end LocalRing
end TauCeti
section
namespace Ideal
end Ideal
open Ideal
section NoetherianLocalRing
open IsLocalRing
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
theorem Ideal.isFiniteLength_quotient_of_radical_eq_maximalIdeal (I : Ideal A)
    (hI : I.radical = maximalIdeal A) : IsFiniteLength A (A ⧸ I) := by
  have hne : I ≠ ⊤ := by
    rintro htop
    have hone : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    exact (IsLocalRing.notMem_maximalIdeal (R := A)).mpr isUnit_one
      (hI.symm ▸ Ideal.le_radical hone)
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  let _ : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨n, hn⟩ : ∃ n, maximalIdeal A ^ n ≤ I :=
    Ideal.exists_pow_le_of_le_radical_of_fg (by rw [hI])
      (maximalIdeal A).fg_of_isNoetherianRing
  have hnil : IsNilpotent (maximalIdeal (A ⧸ I)) := by
    have hmap : (maximalIdeal A).map (Ideal.Quotient.mk I) = maximalIdeal (A ⧸ I) :=
      IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    rw [← hmap]
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk I)).mpr
      (hn.trans (le_of_eq Ideal.mk_ker.symm))
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  let _ : IsArtinianRing (A ⧸ I) :=
    isArtinianRing_iff_isNilpotent_maximalIdeal (A ⧸ I) |>.mpr hnil
  exact ⟨inferInstance,
    isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))⟩
theorem TauCeti.isFiniteLength_quotient_maximalIdeal_pow (n : ℕ) :
    IsFiniteLength A (A ⧸ maximalIdeal A ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : Subsingleton (A ⧸ maximalIdeal A ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact .of_subsingleton
  · exact isFiniteLength_quotient_of_radical_eq_maximalIdeal _ <| by
      rw [radical_pow _ hn, (maximalIdeal.isMaximal A).isPrime.radical]
theorem Ideal.isFiniteLength_quotient_smul_top_of_radical_eq_maximalIdeal (I : Ideal A)
    (hI : I.radical = maximalIdeal A) (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] : IsFiniteLength A (M ⧸ (I • ⊤ : Submodule A M)) := by
  have hA := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_of_radical_eq_maximalIdeal I hI)
  have : IsArtinianRing (A ⧸ I) := isArtinian_of_tower A hA.2
  have : Module.Finite (A ⧸ I) (M ⧸ (I • ⊤ : Submodule A M)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap (R := A ⧸ I) Ideal.Quotient.mk_surjective⟩
end NoetherianLocalRing
section Localization
variable {A : Type*} [CommRing A]
@[simp]
theorem Ideal.length_localizedModule_quotient_eq_one (𝔭 : Ideal A) [𝔭.IsPrime] :
    Module.length (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl (A ⧸ 𝔭)) = 1 := by
  have := IsLocalization.linearMap_compatibleSMul 𝔭.primeCompl (Localization.AtPrime 𝔭)
  let e := (IsLocalizedModule.linearEquiv 𝔭.primeCompl
    (𝔭.toLocalizedQuotient' (Localization.AtPrime 𝔭) 𝔭.primeCompl
      (Algebra.linearMap A (Localization.AtPrime 𝔭)))
    (LocalizedModule.mkLinearMap 𝔭.primeCompl (A ⧸ 𝔭))).restrictScalars (Localization.AtPrime 𝔭)
  rw [← e.length_eq, Ideal.localized'_eq_map, Localization.AtPrime.map_eq_maximalIdeal,
    TauCeti.length_quotient_maximalIdeal_eq_one]
end Localization
end
namespace TauCeti
section PositiveKrullDimension
variable {A : Type*} [CommRing A]
@[simp]
theorem length_self_eq_top_of_ringKrullDim_pos (hpos : 0 < ringKrullDim A) :
    Module.length A A = ⊤ := by
  by_contra h
  have hfin : IsFiniteLength A A := (Module.length_ne_top_iff).1 fun hc => h hc
  obtain ⟨-, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  have hle : ringKrullDim A ≤ 0 :=
    Ring.krullDimLE_iff.mp (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp hArt).2
  exact absurd hpos (not_lt_of_ge hle)
end PositiveKrullDimension
end TauCeti
namespace LinearMap
variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module S N] {σ : R →+* S} [RingHomSurjective σ]
theorem length_eq_of_bijective (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]
end LinearMap
namespace LinearEquiv
variable {A B N M : Type*} [CommRing A] [CommRing B] [AddCommGroup N] [Module A N]
  [AddCommGroup M] [Module B M] {σ : A →+* B} {σ' : B →+* A} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]
private noncomputable def localizedModuleComap (e : N ≃ₛₗ[σ] M) (𝔮 : Ideal B) [𝔮.IsPrime] :
    LocalizedModule (𝔮.comap σ).primeCompl N →ₛₗ[Localization.localRingHom (𝔮.comap σ) 𝔮 σ rfl]
      LocalizedModule 𝔮.primeCompl M where
  toFun x := x.liftOn (fun p ↦ LocalizedModule.mk (e p.1) ⟨σ p.2, p.2.2⟩) fun ⟨n, s⟩ ⟨n', s'⟩
      ⟨u, hu⟩ ↦ LocalizedModule.mk_eq.mpr ⟨⟨σ u, u.2⟩, by
        simpa [Submonoid.smul_def, map_smulₛₗ] using congrArg e hu⟩
  map_add' x y := by
    induction x using LocalizedModule.induction_on with | h n s => ?_
    induction y using LocalizedModule.induction_on with | h n' s' => ?_
    simp [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, Submonoid.smul_def, map_smulₛₗ]
    rfl
  map_smul' c x := by
    induction c using Localization.induction_on with | H p => ?_
    induction x using LocalizedModule.induction_on with | h n t => ?_
    simp [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, Localization.localRingHom_mk,
      map_smulₛₗ]
    rfl
private theorem localizedModuleComap_mk (e : N ≃ₛₗ[σ] M) (𝔮 : Ideal B) [𝔮.IsPrime] (n : N)
    (s : (𝔮.comap σ).primeCompl) :
    localizedModuleComap e 𝔮 (LocalizedModule.mk n s) = LocalizedModule.mk (e n) ⟨σ s, s.2⟩ :=
  rfl
theorem length_localizedModule_comap (e : N ≃ₛₗ[σ] M) (𝔮 : Ideal B) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime (𝔮.comap σ)) (LocalizedModule (𝔮.comap σ).primeCompl N) =
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl M) := by
  have hσ (b : B) : σ (σ' b) = b := RingHomInvPair.comp_apply_eq₂
  have hmem (t : 𝔮.primeCompl) : σ' t ∈ (𝔮.comap σ).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, hσ]
    exact t.2
  have : RingHomSurjective (Localization.localRingHom (𝔮.comap σ) 𝔮 σ rfl) :=
    ⟨(Localization.localRingEquiv (𝔮.comap σ) 𝔮 (RingHomInvPair.toRingEquiv σ σ') rfl).surjective⟩
  refine LinearMap.length_eq_of_bijective (localizedModuleComap e 𝔮) ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using LocalizedModule.induction_on with | h n s => ?_
    induction y using LocalizedModule.induction_on with | h n' s' => ?_
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (by simpa [localizedModuleComap_mk] using hxy)
    refine LocalizedModule.mk_eq.mpr ⟨⟨σ' u, hmem u⟩, e.injective ?_⟩
    simpa [Submonoid.smul_def, map_smulₛₗ, hσ] using hu
  · induction y using LocalizedModule.induction_on with | h m t => ?_
    exact ⟨LocalizedModule.mk (e.symm m) ⟨σ' t, hmem t⟩, by simp [localizedModuleComap_mk, hσ]⟩
end LinearEquiv
end
end

-- TauCeti.LinearAlgebra.Dual.Lemmas
section
section
namespace Module.Dual
open Module
section Semiring
variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
@[simp]
theorem ker_id_sub_smulRight (f : Dual K V) {x : V} (hfx : f x = 1) :
    LinearMap.ker (LinearMap.id - LinearMap.smulRight f x) = K ∙ x := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, sub_eq_zero, Submodule.mem_span_singleton]
  exact ⟨fun h => ⟨f y, h.symm⟩, by rintro ⟨c, rfl⟩; simp [hfx]⟩
end Semiring
section DivisionRing
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
theorem finrank_ker_inf_add_one {f : Dual K V} {U : Submodule K V} [FiniteDimensional K U]
    (hU : ¬ U ≤ LinearMap.ker f) :
    finrank K ↥(LinearMap.ker f ⊓ U) + 1 = finrank K U := by
  have hne : f.domRestrict U ≠ 0 := fun h => hU fun x hx => by
    simpa using LinearMap.congr_fun h ⟨x, hx⟩
  have hker : LinearMap.ker (f.domRestrict U) = (LinearMap.ker f ⊓ U).comap U.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  have hfin := finrank_ker_add_one_of_ne_zero hne
  rwa [hker, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at hfin
theorem ker_eq_of_le_of_finrank_add_one [FiniteDimensional K V] (f : Dual K V)
    (hf : f ≠ 0) {S : Submodule K V} (hle : S ≤ LinearMap.ker f)
    (hdim : finrank K S + 1 = finrank K V) : LinearMap.ker f = S := by
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hker := finrank_ker_add_one_of_ne_zero hf
  omega
theorem finrank_quotient_ker_eq_one_of_ne_zero {f : Dual K V} (hf : f ≠ 0) :
    finrank K (V ⧸ LinearMap.ker f) = 1 := by
  rw [(f.quotKerEquivOfSurjective (LinearMap.surjective_iff_ne_zero.2 hf)).finrank_eq,
    finrank_self]
theorem linearIndependent_sub_div_smul (f : Dual K V) {ι : Type*} {X : ι → V}
    (hX : LinearIndependent K X) (j : ι) :
    LinearIndependent K fun i : {i // i ≠ j} ↦ X i - (f (X i) / f (X j)) • X j := by
  classical
  have h := (linearIndependent_add_smul_iff (v := X)
    (c := Function.update (fun i ↦ -(f (X i) / f (X j))) j 0) (Function.update_self _ _ _)).2 hX
  convert h.comp Subtype.val Subtype.val_injective using 1
  (ext i; simp [Function.update_of_ne i.2, sub_eq_add_neg])
theorem span_sub_div_smul_eq_ker [FiniteDimensional K V] (f : Dual K V) {ι : Type*} [Fintype ι]
    {X : ι → V} (hX : LinearIndependent K X) (hcard : Fintype.card ι = finrank K V) {j : ι}
    (hj : f (X j) ≠ 0) :
    Submodule.span K (Set.range fun i : {i // i ≠ j} ↦ X i - (f (X i) / f (X j)) • X j) =
      LinearMap.ker f := by
  classical
  have hli := f.linearIndependent_sub_div_smul hX j
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp [hj]
  · have hker := finrank_ker_add_one_of_ne_zero fun h : f = 0 ↦ hj (by simp [h])
    rw [finrank_span_eq_card hli, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    exact Nat.sub_eq_of_eq_add hker.symm
end DivisionRing
end Module.Dual
namespace Submodule
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
theorem exists_dual_ker_eq_of_finrank_quotient_eq_one (W : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1) :
    ∃ ℓ : Module.Dual K V, ℓ ≠ 0 ∧ LinearMap.ker ℓ = W := by
  have : FiniteDimensional K (V ⧸ W) := Module.finite_of_finrank_pos (by omega)
  let e := LinearEquiv.ofFinrankEq (R := K) (V ⧸ W) K (by simpa using hW)
  refine ⟨e.toLinearMap.comp W.mkQ, ?_, ?_⟩
  · intro h
    have he : Function.Surjective (e.toLinearMap.comp W.mkQ) :=
      e.surjective.comp W.mkQ_surjective
    obtain ⟨v, hv⟩ := he 1
    simp [h] at hv
  · ext v
    simp
end Submodule
namespace Module.Finite
theorem of_finite_end (K S : Type*) [Field K] [AddCommGroup S] [Module K S]
    [Module.Finite K (Module.End K S)] : Module.Finite K S := by
  rcases subsingleton_or_nontrivial S with _ | _
  · infer_instance
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual K S, φ x ≠ 0 := by
    by_contra! h
    exact hx ((forall_dual_apply_eq_zero_iff K x).1 h)
  exact Module.Finite.of_surjective (LinearMap.applyₗ x)
    fun y ↦ ⟨(φ x)⁻¹ • φ.smulRight y, by simp [hφ]⟩
end Module.Finite
namespace LinearIndependent
open Module
section Biorthogonal
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
theorem exists_dual_forall_apply_eq_ite {v : ι → V} (hv : LinearIndependent K v) :
    ∃ f : ι → Dual K V, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  choose f hf using fun i ↦ LinearMap.exists_extend ((Finsupp.lapply i).comp hv.repr)
  refine ⟨f, fun i j ↦ ?_⟩
  have hj : v j ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨j, rfl⟩
  have := LinearMap.congr_fun (hf i) ⟨v j, hj⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this, LinearMap.comp_apply, hv.repr_eq_single j _ rfl,
    Finsupp.lapply_apply, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl
theorem exists_forall_apply_eq_ite_of_dual [FiniteDimensional K V] {f : ι → Dual K V}
    (hf : LinearIndependent K f) :
    ∃ v : ι → V, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := hf.exists_dual_forall_apply_eq_ite
  refine ⟨fun j ↦ (evalEquiv K V).symm (g j), fun i j ↦ ?_⟩
  rw [apply_evalEquiv_symm_apply, hg]
  exact if_congr eq_comm rfl rfl
end Biorthogonal
section Separation
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι]
theorem eq_zero_of_forall_apply_eq_zero {L : ι → Module.Dual K V} (hL : LinearIndependent K L)
    (hcard : Fintype.card ι = Module.finrank K V) {z : V} (hz : ∀ i, L i z = 0) : z = 0 := by
  have hspan := hL.span_eq_top_of_card_eq_finrank' <| by rwa [Subspace.dual_finrank_eq]
  have hz' : z ∈ (Submodule.span K (Set.range L)).dualCoannihilator := by
    rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
    rintro _ ⟨i, rfl⟩
    exact hz i
  rw [hspan] at hz'
  simpa using hz'
end Separation
theorem exists_sum_smul_eq_proj {K ι : Type*} [Field K] [Fintype ι]
    {l : ι → Module.Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ a : ι → ι → K, ∀ j, ∑ i, a j i • l i = LinearMap.proj j := by
  have hspan : Submodule.span K (Set.range l) = ⊤ :=
    hl.span_eq_top_of_card_eq_finrank' (by simp [Subspace.dual_finrank_eq])
  choose a ha using fun j : ι ↦ (Submodule.mem_span_range_iff_exists_fun K).mp
    (hspan ▸ Submodule.mem_top : LinearMap.proj (φ := fun _ : ι ↦ K) j ∈ _)
  exact ⟨a, ha⟩
theorem pi_bijective {K ι : Type*} [Field K] [Finite ι]
    {l : ι → Module.Dual K (ι → K)} (hl : LinearIndependent K l) :
    Function.Bijective (LinearMap.pi l) := by
  have := Fintype.ofFinite ι
  have hinj : Function.Injective (LinearMap.pi l) :=
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦
      hl.eq_zero_of_forall_apply_eq_zero (by simp) fun i ↦ congr_fun hx i
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem det_pi_ne_zero {K ι : Type*} [Field K] [Finite ι]
    {l : ι → Module.Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 :=
  (LinearMap.isUnit_iff_isUnit_det (LinearMap.pi l) |>.mp
    (Module.End.isUnit_iff (LinearMap.pi l) |>.mpr hl.pi_bijective)).ne_zero
end LinearIndependent
namespace Matrix
theorem of_apply_eq_mul_transpose_toMatrix'_pi {R κ ι μ : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (l : μ → Module.Dual R (ι → R)) (x : κ → ι → R) :
    Matrix.of (fun k i ↦ l i (x k)) = Matrix.of x * (LinearMap.toMatrix' (LinearMap.pi l))ᵀ := by
  ext k i
  conv_lhs => rw [of_apply, ← (Pi.basisFun R ι).sum_repr (x k), map_sum]
  simp [Matrix.mul_apply, LinearMap.toMatrix'_apply]
theorem det_of_apply_eq_det_mul_det_pi {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (l : ι → Module.Dual R (ι → R)) (x : ι → ι → R) :
    (Matrix.of fun k i ↦ l i (x k)).det = (Matrix.of x).det * LinearMap.det (LinearMap.pi l) := by
  rw [of_apply_eq_mul_transpose_toMatrix'_pi, det_mul, det_transpose, LinearMap.det_toMatrix']
end Matrix
end
end

-- TauCeti.RingTheory.IntegralClosure.NormalizationFinite
section
section
open scoped nonZeroDivisors
namespace TauCeti
section Kernel
variable {A : Type*} [CommRing A]
private theorem ker_mkQ_comp_codRestrict {V : Type*} [AddCommGroup V] [Module A V]
    (e : V →ₗ[A] V) (M : Submodule A V) (a : A) :
    LinearMap.ker ((LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)).mkQ ∘ₗ
        LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.2))
      = LinearMap.range (LinearMap.lsmul A ↥M a) ⊔ Submodule.comap M.subtype (LinearMap.ker e) := by
  set g : ↥M →ₗ[A] ↥(M.map e) :=
    LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.2)
  have hg : Function.Surjective g := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hmap : LinearMap.range (LinearMap.lsmul A ↥(M.map e) a) =
      (LinearMap.range (LinearMap.lsmul A ↥M a)).map g := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := hg z
      exact ⟨a • w, ⟨w, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨g w, by simp⟩
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, hmap, Submodule.comap_map_eq,
    LinearMap.ker_codRestrict, LinearMap.ker_comp]
end Kernel
section Domain
variable {A : Type*} [CommRing A] [IsDomain A]
variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
private theorem length_quotient_lsmul_fractionRing_le_ord [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] (J : Submodule A K) (hJ : J.FG) (a : A) (ha : a ≠ 0) :
    Module.length A (↥J ⧸ LinearMap.range (LinearMap.lsmul A ↥J a)) ≤ Ring.ord A a := by
  rcases eq_or_ne J ⊥ with rfl | hJ0
  · simp
  set I : FractionalIdeal A⁰ K := ⟨J, FractionalIdeal.isFractional_of_fg hJ⟩
  have hIJ : (I : Submodule A K) = J := rfl
  have hInum : I.num ≠ ⊥ := by
    intro hnum
    refine hJ0 ?_
    rw [← hIJ, FractionalIdeal.num_eq_zero_iff.mp hnum]
    simp
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hInum
  rw [← hIJ, length_quotient_lsmul_congr (FractionalIdeal.equivNumOfIsLocalization I) a]
  exact le_of_eq (length_quotient_lsmul_ideal_eq_ord I.num
    (isFiniteLength_quotient_of_nonZeroDivisor_mem I.num hyI
      (mem_nonZeroDivisors_of_ne_zero hy0))
    a (mem_nonZeroDivisors_of_ne_zero ha))
variable {V : Type*} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
private theorem length_quotient_lsmul_le_ord_of_le_span_singleton [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] (a : A) (ha : a ≠ 0) {x : V} (N : Submodule A V)
    (hN : N ≤ (K ∙ x).restrictScalars A) (hfg : N.FG) :
    Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) ≤ Ring.ord A a := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have hN0 : N = ⊥ := by
      refine le_bot_iff.mp fun y hy => ?_
      have hy' := hN hy
      rw [Submodule.restrictScalars_mem, Submodule.span_zero_singleton, Submodule.mem_bot] at hy'
      simpa using hy'
    subst hN0
    simp
  obtain ⟨φ, hφx⟩ := Module.Projective.exists_dual_eq_one K hx0
  set ι : ↥N →ₗ[A] K := (φ.restrictScalars A) ∘ₗ N.subtype with hιdef
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hzx : (z : V) ∈ K ∙ x := by
      rw [← Submodule.restrictScalars_mem (S := A)]; exact hN z.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzx
    have hz' : φ (z : V) = 0 := by simpa [hιdef] using hz
    rw [← hc, map_smul, hφx, smul_eq_mul, mul_one] at hz'
    exact Subtype.ext (by rw [← hc, hz', zero_smul]; simp)
  have hJfg : (LinearMap.range ι).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp (Module.Finite.iff_fg.mpr hfg)).map ι
  rw [length_quotient_lsmul_congr (LinearEquiv.ofInjective ι hιinj) a]
  exact length_quotient_lsmul_fractionRing_le_ord _ hJfg a ha
private theorem length_quotient_lsmul_le_mul_ord_of_finrank_le [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Module.Finite K V] (a : A) (ha : a ≠ 0) (n : ℕ) (U : Submodule K V)
    (hU : Module.finrank K U ≤ n) (M : Submodule A V) (hM : M ≤ U.restrictScalars A) (hfg : M.FG) :
    Module.length A (↥M ⧸ LinearMap.range (LinearMap.lsmul A ↥M a)) ≤ n * Ring.ord A a := by
  induction n generalizing U M with
  | zero =>
      have hU0 : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hU)
      have hM0 : M = ⊥ := by
        refine le_bot_iff.mp fun y hy => ?_
        have hyU := hM hy
        rw [hU0] at hyU
        simpa using hyU
      subst hM0
      simp
  | succ n ih =>
      rcases eq_or_ne M ⊥ with rfl | hM0
      · simp
      obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
      obtain ⟨φ, hφx⟩ := Module.Projective.exists_dual_eq_one K hx0
      set e : V →ₗ[K] V := LinearMap.id - LinearMap.smulRight φ x with hedef
      have hkere : LinearMap.ker e = K ∙ x := Module.Dual.ker_id_sub_smulRight φ hφx
      set eA : V →ₗ[A] V := e.restrictScalars A with heAdef
      have hkereA : LinearMap.ker eA = (K ∙ x).restrictScalars A := by
        rw [heAdef, LinearMap.ker_restrictScalars, hkere]
      have hxU : x ∈ U := hM hxM
      have hrkU' : Module.finrank K ↥(LinearMap.ker φ ⊓ U) ≤ n := by
        have := Module.Dual.finrank_ker_inf_add_one (f := φ) (U := U) fun h => by
          simpa [hφx] using LinearMap.mem_ker.mp (h hxU)
        omega
      set P : Submodule A ↥M := LinearMap.range (LinearMap.lsmul A ↥M a)
      set N : Submodule A ↥M := Submodule.comap M.subtype ((K ∙ x).restrictScalars A) with hNdef
      have : Module.Finite A ↥M := Module.Finite.iff_fg.mpr hfg
      have hNfg : N.FG := IsNoetherian.noetherian N
      have hterm1 : Module.length A (N.map P.mkQ) ≤ Ring.ord A a := by
        rw [length_map_mkQ]
        calc Module.length A (↥N ⧸ Submodule.comap N.subtype P)
            ≤ Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) := by
              refine length_quotient_anti ?_
              rintro y ⟨z, rfl⟩
              exact ⟨(z : ↥M), rfl⟩
          _ = Module.length A (↥(N.map M.subtype) ⧸
                LinearMap.range (LinearMap.lsmul A ↥(N.map M.subtype) a)) :=
              length_quotient_lsmul_congr
                (Submodule.equivMapOfInjective M.subtype (Submodule.subtype_injective M) N) a
          _ ≤ Ring.ord A a :=
              length_quotient_lsmul_le_ord_of_le_span_singleton a ha _
                (by rw [hNdef]; exact Submodule.map_comap_le _ _) (hNfg.map _)
      set M' : Submodule A V := M.map eA
      have hM'U : M' ≤ (LinearMap.ker φ ⊓ U).restrictScalars A := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨by simp [heAdef, hedef, hφx], by
          simpa [heAdef, hedef] using U.sub_mem (hM hy) (U.smul_mem _ hxU)⟩
      set Q : Submodule A ↥M' := LinearMap.range (LinearMap.lsmul A ↥M' a)
      set g : ↥M →ₗ[A] ↥M' :=
        LinearMap.codRestrict M' (eA ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.2)
      have hgsurj : Function.Surjective g := by
        rintro ⟨_, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
      have hker : LinearMap.ker (Q.mkQ ∘ₗ g) = P ⊔ N := by
        rw [ker_mkQ_comp_codRestrict eA M a, hkereA]
      have hterm2 : Module.length A (↥M ⧸ (P ⊔ N)) ≤ n * Ring.ord A a := by
        rw [← hker, (LinearMap.quotKerEquivOfSurjective (Q.mkQ ∘ₗ g)
          ((Submodule.mkQ_surjective Q).comp hgsurj)).length_eq]
        exact ih (LinearMap.ker φ ⊓ U) hrkU' M' hM'U (hfg.map eA)
      rw [length_quotient_eq_length_map_add_length_quotient_sup N P]
      calc Module.length A (N.map P.mkQ) + Module.length A (↥M ⧸ (P ⊔ N))
          ≤ Ring.ord A a + n * Ring.ord A a := add_le_add hterm1 hterm2
        _ = (n + 1 : ℕ) * Ring.ord A a := by push_cast; ring
theorem length_quotient_lsmul_le_finrank_mul_ord [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Module.Finite K V] (M : Submodule A V) (a : A) (ha : a ≠ 0) :
    Module.length A (↥M ⧸ LinearMap.range (LinearMap.lsmul A ↥M a))
      ≤ Module.finrank K V * Ring.ord A a := by
  refine length_quotient_lsmul_le_of_forall_fg fun N hN => ?_
  rw [length_quotient_lsmul_congr
    (Submodule.equivMapOfInjective M.subtype (Submodule.subtype_injective M) N) a]
  exact length_quotient_lsmul_le_mul_ord_of_finrank_le a ha (Module.finrank K V)
    (⊤ : Submodule K V) (le_of_eq (finrank_top K V)) (N.map M.subtype)
    (fun _ _ => Submodule.mem_top) (hN.map _)
theorem isFiniteLength_quotient_lsmul [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Module.Finite K V] (M : Submodule A V) (a : A) (ha : a ≠ 0) :
    IsFiniteLength A (↥M ⧸ LinearMap.range (LinearMap.lsmul A ↥M a)) :=
  Module.length_ne_top_iff.mp (ne_top_of_le_ne_top
    (WithTop.mul_ne_top (ENat.natCast_ne_top _)
      (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha)))
    (length_quotient_lsmul_le_finrank_mul_ord (K := K) M a ha))
end Domain
section Lifting
variable {A : Type*} [CommRing A]
private theorem fg_of_isNoetherian_quotient_lsmul {B : Type*} [CommRing B] [Algebra A B] (a : A)
    (𝔟 : Ideal B) (ha : algebraMap A B a ∈ 𝔟)
    (h : IsNoetherian A (B ⧸ LinearMap.range (LinearMap.lsmul A B a))) : 𝔟.FG := by
  set Q : Ideal B := Ideal.span {algebraMap A B a} with hQdef
  have hPQ : LinearMap.range (LinearMap.lsmul A B a) = Q.restrictScalars A := by
    ext y
    simp [hQdef, Ideal.mem_span_singleton', Algebra.smul_def, eq_comm, mul_comm]
  rw [hPQ] at h
  have : IsNoetherian B (B ⧸ Q) :=
    isNoetherian_of_tower A (isNoetherian_of_linearEquiv
      (Submodule.Quotient.restrictScalarsEquiv A Q))
  refine Submodule.fg_of_fg_map_of_fg_inf_ker Q.mkQ (IsNoetherian.noetherian _) ?_
  rw [Submodule.ker_mkQ, inf_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 ha)]
  exact Submodule.fg_span_singleton _
end Lifting
section IntegralClosure
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
variable {L : Type*} [CommRing L] [IsDomain L] [Algebra A L]
theorem IsIntegralClosure.isNoetherianRing (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Module K L] [IsScalarTower A K L] [Module.Finite K L] (C : Type*) [CommRing C] [Algebra A C]
    [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    IsNoetherianRing C := by
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A L
  have : IsDomain C := Function.Injective.isDomain (algebraMap C L)
    (IsIntegralClosure.algebraMap_injective C A L)
  rw [isNoetherianRing_iff_ideal_fg]
  intro 𝔟
  rcases eq_or_ne 𝔟 ⊥ with rfl | h0
  · exact Submodule.fg_bot
  obtain ⟨a, ha𝔟, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.IsIntegral.under_ne_bot (A := C) A h0)
  have hinj : Function.Injective ((Algebra.linearMap C L).restrictScalars A) :=
    IsIntegralClosure.algebraMap_injective C A L
  have hlen : Module.length A (C ⧸ LinearMap.range (LinearMap.lsmul A C a)) ≠ ⊤ := by
    rw [length_quotient_lsmul_congr (LinearEquiv.ofInjective _ hinj) a]
    exact Module.length_ne_top_iff.mpr (isFiniteLength_quotient_lsmul (K := K) _ a ha0)
  exact fg_of_isNoetherian_quotient_lsmul a 𝔟 (Ideal.mem_comap.mp ha𝔟)
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlen)).1
theorem integralClosure.isNoetherianRing (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Module K L] [IsScalarTower A K L] [Module.Finite K L] :
    IsNoetherianRing (integralClosure A L) :=
  TauCeti.IsIntegralClosure.isNoetherianRing (A := A) (L := L) K (integralClosure A L)
end IntegralClosure
end TauCeti
end
end

-- TauCeti.RingTheory.DedekindDomain.IntegralClosure
section
section
namespace TauCeti
theorem IsIntegralClosure.isDedekindDomain (A : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type*) [Field L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] (C : Type*) [CommRing C]
    [Algebra A C] [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    IsDedekindDomain C :=
  have : IsDomain C := Function.Injective.isDomain (algebraMap C L)
    (IsIntegralClosure.algebraMap_injective C A L)
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension A K L C
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A L
  { TauCeti.IsIntegralClosure.isNoetherianRing (A := A) (L := L) K C,
    Ring.DimensionLEOne.of_isIntegral A C,
    (isIntegrallyClosed_iff L).mpr fun {x} hx =>
      ⟨IsIntegralClosure.mk' C x (isIntegral_trans (R := A) _ hx),
        IsIntegralClosure.algebraMap_mk' _ _ _⟩ with : IsDedekindDomain C }
theorem integralClosure.isDedekindDomain (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Ring.DimensionLEOne A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type*) [Field L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] :
    IsDedekindDomain (integralClosure A L) :=
  IsIntegralClosure.isDedekindDomain A K L (integralClosure A L)
instance integralClosure.isDedekindDomain_fractionRing {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A] {L : Type*} [Field L] [Algebra A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    [Module.Finite (FractionRing A) L] :
    IsDedekindDomain (integralClosure A L) :=
  integralClosure.isDedekindDomain A (FractionRing A) L
theorem IsIntegralClosure.flat (A : Type*) [CommRing A] [IsDedekindDomain A] (L : Type*)
    [CommRing L] [Algebra A L] [Module.IsTorsionFree A L] (C : Type*) [CommRing C] [Module A C]
    [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] : Module.Flat A C :=
  have : Module.IsTorsionFree A C := IsIntegralClosure.isTorsionFree A L
  inferInstance
end TauCeti
end
end

-- TauCeti.Algebra.Module.LocalizedModule.Submodule
section
section
@[simp]
theorem IsLocalizedModule.mk'_mem_iff {R : Type*} [CommSemiring R] {S : Submonoid R}
    {A : Type*} [CommSemiring A] [Algebra R A] [IsLocalization S A]
    {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M'] [Module A M']
    [IsScalarTower R A M'] (f : M →ₗ[R] M') [IsLocalizedModule S f] {L : Submodule A M'}
    {x : M} {s : S} : IsLocalizedModule.mk' f x s ∈ L ↔ f x ∈ L := by
  rw [← IsLocalization.smul_mem_iff (s := s), IsLocalizedModule.mk'_cancel']
namespace Submodule
variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] (S : Submonoid A)
  (A' B' : Type*) [CommSemiring A'] [CommSemiring B'] [Algebra A A'] [IsLocalization S A']
  [Algebra B B'] [IsLocalization (Algebra.algebraMapSubmonoid B S) B'] [Algebra A' B']
  [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
@[simp]
theorem localized'_one :
    (1 : Submodule A B).localized' A' S (IsScalarTower.toAlgHom A B B').toLinearMap =
      (1 : Submodule A' B') := by
  rw [localized'_eq_span]
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := mem_one.mp hb
    rw [AlgHom.toLinearMap_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply A A' B']
    exact mem_one.mpr ⟨_, rfl⟩
  · rw [one_eq_span, span_le, Set.singleton_subset_iff]
    exact subset_span ⟨1, mem_one.mpr ⟨1, map_one _⟩, by simp⟩
section ClearDenominators
variable {R F E : Type*} [CommSemiring R] [CommSemiring F] [AddCommMonoid E] [Algebra R F]
  (S : Submonoid R) [IsLocalization S F] [Module F E] [Module R E] [IsScalarTower R F E]
  {M : Submodule R E}
theorem FG.exists_smul_mem_of_le_span {N : Submodule R E} (hN : N.FG)
    (hle : (N : Set E) ⊆ span F (M : Set E)) : ∃ r ∈ S, ∀ v ∈ N, r • v ∈ M := by
  induction N, hN using fg_induction with
  | singleton x =>
    obtain ⟨⟨r, hr⟩, hrx⟩ := multiple_mem_span_of_mem_localization_span S F (M : Set E) x
      (hle (mem_span_singleton_self x))
    rw [Submonoid.mk_smul, span_eq] at hrx
    refine ⟨r, hr, fun v hv => ?_⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
    rw [smul_comm]
    exact smul_mem _ c hrx
  | sup N₁ N₂ _ _ h₁ h₂ =>
    obtain ⟨r₁, hr₁, h₁⟩ := h₁ fun v hv => hle (mem_sup_left hv)
    obtain ⟨r₂, hr₂, h₂⟩ := h₂ fun v hv => hle (mem_sup_right hv)
    refine ⟨r₂ * r₁, mul_mem hr₂ hr₁, fun v hv => ?_⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_sup.1 hv
    rw [smul_add, mul_smul, mul_comm, mul_smul]
    exact add_mem (smul_mem _ r₂ (h₁ v₁ hv₁)) (smul_mem _ r₁ (h₂ v₂ hv₂))
end ClearDenominators
end Submodule
theorem LinearMap.localizedMap_injective_iff_subsingleton_localized_ker {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (S : Submonoid R)
    (φ : M →ₗ[R] N) :
    Function.Injective (LocalizedModule.map S φ) ↔
      Subsingleton (LocalizedModule S (LinearMap.ker φ)) := by
  have := LinearMap.toKerLocalized_isLocalizedModule (Localization S) S
    (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N) φ
  rw [(IsLocalizedModule.iso S (LinearMap.toKerIsLocalized S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S N) φ)).subsingleton_congr, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot, IsLocalizedModule.map_injective_iff_localizedModuleMap_injective]
end
end

-- TauCeti.FieldTheory.Normal.FixedField
section
section
namespace TauCeti
theorem IntermediateField.isPurelyInseparable_fixedField_top (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Normal F E] :
    IsPurelyInseparable F (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E))) := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hinj : Function.Injective
      (algebraMap (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E))) E) :=
    RingHom.injective _
  set y : E := (x : E) with hy
  have hint : IsIntegral F y := Normal.isIntegral ‹Normal F E› y
  have hyx : minpoly F y = minpoly F x := minpoly.algebraMap_eq hinj x
  have hsep : (minpoly F y).Separable := by rw [hyx]; exact hx
  have hall : ∀ z : E, Polynomial.aeval z (minpoly F y) = 0 → z = y := by
    intro z hz
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic y) hz
    rw [← hσ]
    exact (IntermediateField.mem_fixedField_iff _ _).mp x.2 σ (Subgroup.mem_top σ)
  set q : Polynomial E := (minpoly F y).map (algebraMap F E)
  have hq0 : q ≠ 0 := ((minpoly.monic hint).map (algebraMap F E)).ne_zero
  have hcard : Multiset.card q.roots = q.natDegree :=
    Polynomial.splits_iff_card_roots.mp (Normal.splits ‹Normal F E› y)
  have hnodup : q.roots.Nodup := Polynomial.nodup_roots (Polynomial.Separable.map hsep)
  have hsub : q.roots ⊆ {y} := by
    intro z hz
    rw [Polynomial.mem_roots hq0] at hz
    refine Multiset.mem_singleton.mpr (hall z ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hz
  have hle : Multiset.card q.roots ≤ 1 := by
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
  have h1 : 0 < (minpoly F y).natDegree := minpoly.natDegree_pos hint
  have h2 : q.natDegree = (minpoly F y).natDegree :=
    Polynomial.natDegree_map _
  have hnd : (minpoly F y).natDegree = 1 := by omega
  have hdeg : (minpoly F y).degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hnd]; rfl
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one F y hdeg
  refine ⟨a, hinj ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  simpa [hy] using ha
end TauCeti
end
end

-- TauCeti.RingTheory.IntegralClosure.Transfer
section
section
namespace TauCeti
theorem IsIntegralClosure.tower_bot {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra C B] [IsScalarTower R A B]
    [IsIntegralClosure C A B] [Algebra.IsIntegral R A] : IsIntegralClosure C R B :=
  ⟨IsIntegralClosure.algebraMap_injective C A B,
    fun hx ↦ IsIntegralClosure.isIntegral_iff.mp (hx.tower_top (A := A)),
    fun hx ↦ isIntegral_trans _ ((IsIntegralClosure.isIntegral_iff (R := A)).mpr hx)⟩
theorem IsIntegralClosure.finite_of_injective {A K' C C' : Type*} [CommRing A] [CommRing K']
    [Algebra A K'] [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] [CommRing C']
    [Algebra A C'] [Algebra C' K'] [IsScalarTower A C' K'] [IsIntegralClosure C' A K']
    [IsNoetherian A C'] (f : C →ₐ[A] K') (hf : Function.Injective f) : Module.Finite A C := by
  let _ : Algebra C K' := f.toRingHom.toAlgebra
  have : IsScalarTower A C K' := .of_algebraMap_eq' f.comp_algebraMap.symm
  refine Module.Finite.of_injective (IsIntegralClosure.lift A C' K' (S := C)).toLinearMap
    fun a b hab ↦ hf ?_
  simpa [RingHom.algebraMap_toAlgebra] using congrArg (algebraMap C' K') hab
end TauCeti
end
end

-- TauCeti.RingTheory.Localization.Away.FractionRing
section
section
namespace Localization.Away
variable {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [CommRing K] [Algebra R K]
  [IsFractionRing R K] {f : R}
noncomputable abbrev algebraOfIsFractionRing (hf : f ≠ 0) : Algebra (Localization.Away f) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
theorem isScalarTower_of_isFractionRing (hf : f ≠ 0) :
    letI := algebraOfIsFractionRing K hf
    IsScalarTower R (Localization.Away f) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _
theorem isFractionRing (hf : f ≠ 0) :
    letI := algebraOfIsFractionRing K hf
    IsFractionRing (Localization.Away f) K :=
  letI := algebraOfIsFractionRing K hf
  haveI := isScalarTower_of_isFractionRing K hf
  IsFractionRing.isFractionRing_of_isLocalization (.powers f) _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
end Localization.Away
end
end

-- TauCeti.RingTheory.Localization.FractionRing
section
section
namespace TauCeti.IsLocalization
theorem le_nonZeroDivisors_of_nontrivial {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Submonoid R) (S : Type*) [CommRing S] [Nontrivial S] [Algebra R S] [IsLocalization M S] :
    M ≤ nonZeroDivisors R :=
  le_nonZeroDivisors_of_noZeroDivisors fun h ↦
    not_subsingleton S (IsLocalization.subsingleton h)
end TauCeti.IsLocalization
namespace IsLocalization
open scoped nonZeroDivisors
theorem map_injective_of_injective_of_le_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S]
    {M : Submonoid R} {T : Submonoid S} (Rₘ Sₘ : Type*) [CommRing Rₘ] [CommRing Sₘ]
    [Algebra R Rₘ] [Algebra S Sₘ] [IsLocalization M Rₘ] [IsLocalization T Sₘ] {f : R →+* S}
    (hf : Function.Injective f) (hMT : M ≤ T.comap f) (hT : T ≤ S⁰) :
    Function.Injective (map Sₘ f hMT : Rₘ →+* Sₘ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, s, rfl⟩ := exists_mk'_eq M x
  obtain ⟨t, ht⟩ := (mk'_eq_zero_iff _ _).1 (by rwa [map_mk'] at hx)
  rw [(injective_iff_map_eq_zero f).1 hf _ (mem_nonZeroDivisors_iff_left.1 (hT t.2) _ ht),
    mk'_zero]
end IsLocalization
namespace TauCeti.IsFractionRing
variable {R : Type*} [CommRing R] (M : Submonoid R) (S T : Type*) [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
theorem of_isLocalization_of_isFractionRing [IsLocalization M S] [IsFractionRing S T]
    (hM : M ≤ nonZeroDivisors R) : IsFractionRing R T := by
  have := IsLocalization.localization_localization_isLocalization_of_has_all_units M
    (nonZeroDivisors S) T fun _ hx ↦ hx.mem_nonZeroDivisors
  rwa [le_antisymm (comap_nonZeroDivisors_le_of_injective (IsLocalization.injective S hM))
    (IsLocalization.nonZeroDivisors_le_comap M S)] at this
end TauCeti.IsFractionRing
namespace IsFractionRing
open scoped nonZeroDivisors
variable (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] [IsFractionRing A K]
theorem charZero_quotient (h : ∀ n : ℕ, n ≠ 0 → (n : A) ∈ A⁰) {I : Ideal K} (hI : I ≠ ⊤) :
    CharZero (K ⧸ I) := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  by_contra h0
  have hu : IsUnit (n : K) := by
    simpa using IsLocalization.map_units K ⟨(n : A), h n h0⟩
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  exact (hu.map (Ideal.Quotient.mk I)).ne_zero (by simpa using hn)
end IsFractionRing
end
end
