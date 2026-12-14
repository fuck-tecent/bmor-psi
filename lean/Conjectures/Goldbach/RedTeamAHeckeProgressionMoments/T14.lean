import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.NumberTheory.FunctionField
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T13

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.Henselian.Basic
section
section
open Polynomial
namespace TauCeti
open IsLocalRing
theorem HenselianRing.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := maximalIdeal R) f hf a₀ h₁ (h₂.map _)
instance IsAdicComplete.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R :=
  HenselianRing.henselianLocalRing R
namespace HenselianLocalRing
theorem exists_pow_eq_of_residue_pow_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) {x₀ u : R} (hx₀ : IsUnit x₀)
    (h : residue R x₀ ^ n = residue R u) :
    ∃ x : R, x ^ n = u ∧ residue R x = residue R x₀ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have heval : (X ^ n - C u).eval x₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [map_sub, map_pow, h]
  have hder : IsUnit ((X ^ n - C u).derivative.eval x₀) := by
    have hd : (X ^ n - C u).derivative.eval x₀ = (n : R) * x₀ ^ (n - 1) := by
      simp [derivative_X_pow]
    exact hd ▸ hn.mul (hx₀.pow _)
  obtain ⟨x, hx, hres⟩ := HenselianLocalRing.is_henselian _
    (monic_X_pow_sub_C u hn0) x₀ heval hder
  refine ⟨x, by simpa [sub_eq_zero] using hx, ?_⟩
  exact (Ideal.Quotient.eq).mpr hres
end HenselianLocalRing
end TauCeti
namespace Polynomial
private theorem eval_mul_mul_pow_eq {R : Type*} [CommRing R] (g : R[X]) {k : ℕ}
    (hk : g.natDegree = k + 1) {U V : R} (hVU : V * U = 1) :
    g.eval (g.coeff 0 * V) * U ^ (k + 1) = g.coeff 0 * (X ^ (k + 1) +
      ∑ i ∈ Finset.range (k + 1), C (g.coeff (i + 1) * g.coeff 0 ^ i) * X ^ (k - i)).eval U := by
  rw [eval_eq_sum_range, hk, Finset.sum_range_succ']
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, pow_zero, mul_one, add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : U ^ (k + 1) = U ^ (k - i) * U ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hi
    omega
  rw [hik]
  calc g.coeff (i + 1) * (g.coeff 0 * V) ^ (i + 1) * (U ^ (k - i) * U ^ (i + 1))
      = g.coeff 0 * (g.coeff (i + 1) * g.coeff 0 ^ i * U ^ (k - i)) * (V * U) ^ (i + 1) := by ring
    _ = g.coeff 0 * (g.coeff (i + 1) * g.coeff 0 ^ i * U ^ (k - i)) := by
      rw [hVU, one_pow, mul_one]
private theorem exists_mem_eval_eq_zero {R : Type*} [CommRing R] {J : Ideal R}
    [HenselianRing R J] (g : R[X]) (hcJ : g.coeff 0 ∈ J)
    (hu₁ : IsUnit (g.coeff 1)) : ∃ b ∈ J, g.eval b = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, J.zero_mem, Subsingleton.elim _ _⟩
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := J))
  set c := g.coeff 0 with hc
  set u := g.coeff 1 with hu
  obtain ⟨k, hk⟩ : ∃ k, g.natDegree = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ not_isUnit_zero (M₀ := R) ?_
    rwa [hu, coeff_eq_zero_of_natDegree_lt (by omega)] at hu₁
  set m : R[X] :=
    X ^ (k + 1) + ∑ i ∈ Finset.range (k + 1), C (g.coeff (i + 1) * c ^ i) * X ^ (k - i) with hm
  have hmonic : m.Monic := by
    refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ ↦ ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : k - i < k + 1))
  have hmap : m.map (Ideal.Quotient.mk J) = X ^ k * (X + C (Ideal.Quotient.mk J u)) := by
    have hc0 : Ideal.Quotient.mk J c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcJ
    simp [hm, Polynomial.map_sum, Finset.sum_range_succ', pow_succ, hc0, ← hu]
    ring
  obtain ⟨U, hU, hUu⟩ := HenselianRing.is_henselian (I := J) m hmonic (-u)
    (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, hmap]
      simp)
    (by
      rw [← eval_map_apply, ← derivative_map, hmap]
      simpa [derivative_mul, derivative_X_pow] using (hu₁.neg.map (Ideal.Quotient.mk J)).pow k)
  have hUunit : IsUnit U := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    rw [Ideal.Quotient.eq.mpr hUu]
    exact hu₁.neg.map _
  set V := hUunit.unit⁻¹
  have hVU : (V : R) * U = 1 := hUunit.val_inv_mul
  have hkey : g.eval (c * V) * U ^ (k + 1) = c * m.eval U := eval_mul_mul_pow_eq g hk hVU
  refine ⟨c * V, J.mul_mem_right _ hcJ, ?_⟩
  rw [hU.eq_zero, mul_zero] at hkey
  exact ((hUunit.pow (k + 1)).mul_left_eq_zero).1 hkey
theorem exists_isRoot_sub_mem {R : Type*} [CommRing R] {J : Ideal R} [HenselianRing R J]
    (f : R[X]) {a₀ : R} (h₁ : f.eval a₀ ∈ J)
    (h₂ : IsUnit (Ideal.Quotient.mk J (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ J := by
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := J))
  set g := f.comp (X + C a₀) with hg
  have hc : g.coeff 0 ∈ J := by simpa [hg, coeff_zero_eq_eval_zero] using h₁
  have hu : IsUnit (g.coeff 1) := by
    simpa only [hg, ← taylor_apply, taylor_coeff_one] using
      isUnit_of_map_unit (Ideal.Quotient.mk J) _ h₂
  obtain ⟨b, hb, hgb⟩ := exists_mem_eval_eq_zero g hc hu
  refine ⟨b + a₀, by simpa [IsRoot, hg, eval_comp] using hgb, by rwa [add_sub_cancel_right]⟩
end Polynomial
namespace TauCeti.HenselianLocalRing
open IsLocalRing
theorem exists_conic_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {a₁ a₂ z A X₀ Y₀ : R} (hb₂ : IsUnit (a₁ ^ 2 + 4 * a₂)) (hz : z ∈ maximalIdeal R)
    (hA : IsUnit A) (h₀ : Y₀ ^ 2 + a₁ * X₀ * Y₀ - a₂ * X₀ ^ 2 - z * X₀ ^ 3 - A ∈ maximalIdeal R) :
    ∃ X Y : R, Y ^ 2 + a₁ * X * Y - a₂ * X ^ 2 - z * X ^ 3 - A = 0 ∧
      X - X₀ ∈ maximalIdeal R ∧ Y - Y₀ ∈ maximalIdeal R := by
  by_cases hY : IsUnit (2 * Y₀ + a₁ * X₀)
  ·
    obtain ⟨Y, hY', hYY₀⟩ := Polynomial.exists_isRoot_sub_mem (J := maximalIdeal R)
      (X ^ 2 + C (a₁ * X₀) * X - C (a₂ * X₀ ^ 2 + z * X₀ ^ 3 + A)) (a₀ := Y₀)
      (by convert h₀ using 1; simp; ring) (by
        convert hY.map (Ideal.Quotient.mk (maximalIdeal R)) using 1
        simp [derivative_pow])
    refine ⟨X₀, Y, ?_, by simp, hYY₀⟩
    linear_combination (by simpa using hY'.eq_zero :
      Y ^ 2 + a₁ * X₀ * Y - (a₂ * X₀ ^ 2 + z * X₀ ^ 3 + A) = 0)
  ·
    have hX : IsUnit (-3 * z * X₀ ^ 2 - 2 * a₂ * X₀ + a₁ * Y₀) := by
      by_contra hX
      rw [← residue_ne_zero_iff_isUnit] at hb₂ hA
      rw [← residue_ne_zero_iff_isUnit, not_not] at hY hX
      have hz0 := (residue_eq_zero_iff _).2 hz
      have h00 := (residue_eq_zero_iff _).2 h₀
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hb₂ hY hX h00
      have hX₀ : residue R X₀ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hb₂
        linear_combination residue R a₁ * hY - 2 * hX - 6 * residue R X₀ ^ 2 * hz0
      have hY₀ : residue R Y₀ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hb₂
        linear_combination 2 * residue R a₂ * hY + residue R a₁ * hX +
          3 * residue R a₁ * residue R X₀ ^ 2 * hz0
      exact hA (by rw [hX₀, hY₀, hz0] at h00; linear_combination -h00)
    obtain ⟨X', hX', hXX₀⟩ := Polynomial.exists_isRoot_sub_mem (J := maximalIdeal R)
      (-C z * X ^ 3 - C a₂ * X ^ 2 + C (a₁ * Y₀) * X + C (Y₀ ^ 2 - A)) (a₀ := X₀)
      (by convert h₀ using 1; simp; ring) (by
        convert hX.map (Ideal.Quotient.mk (maximalIdeal R)) using 1
        congr 1
        simp [derivative_pow]
        ring)
    refine ⟨X', Y₀, ?_, hXX₀, by simp⟩
    linear_combination (by simpa using hX'.eq_zero :
      -(z * X' ^ 3) - a₂ * X' ^ 2 + a₁ * Y₀ * X' + (Y₀ ^ 2 - A) = 0)
end TauCeti.HenselianLocalRing
namespace TauCeti
namespace HenselianRing
variable {R : Type*} [CommRing R]
theorem exists_pow_eq_and_sub_one_mem_of_sub_one_mem {I J : Ideal R} [HenselianRing R J]
    (hI : I ≤ J) {n : ℕ} (hn : IsUnit (n : R)) {w : R} (hw : w - 1 ∈ I) :
    ∃ a : R, a ^ n = w ∧ a - 1 ∈ I := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1, Subsingleton.elim _ _, by simp⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have heval : (X ^ n - C w).eval (1 : R) ∈ J := by
    simpa using J.neg_mem_iff.mpr (hI hw)
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (X ^ n - C w)
    (monic_X_pow_sub_C w hn0) 1 heval
    (by simpa [derivative_X_pow] using hn.map (Ideal.Quotient.mk J))
  have hpow : a ^ n = w := by simpa [sub_eq_zero] using ha
  refine ⟨a, hpow, ?_⟩
  have ha_quot : Ideal.Quotient.mk J a = 1 := by
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact ha1
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := J))
  have hunit : IsUnit (∑ j ∈ Finset.range n, a ^ j) :=
    isUnit_of_map_unit (Ideal.Quotient.mk J) _
      (by simpa [ha_quot] using hn.map (Ideal.Quotient.mk J))
  obtain ⟨u, hu⟩ := hunit
  have hsub : a - 1 = ↑u⁻¹ * (w - 1) := by
    rw [← hpow, ← geom_sum_mul, ← hu, Units.inv_mul_cancel_left]
  rw [hsub]
  exact I.mul_mem_left _ hw
theorem exists_sq_add_eq_of_mem {J : Ideal R} [HenselianRing R J] {c : R} (hc : c ∈ J) :
    ∃ t ∈ J, t ^ 2 + t = c := by
  obtain ⟨t, ht, htJ⟩ := HenselianRing.is_henselian (X ^ 2 + X - C c)
    (by
      rw [add_sub_assoc]
      exact monic_X_pow_add (lt_of_le_of_lt (degree_X_sub_C_le c) (by decide)))
    0 (by simpa using J.neg_mem hc) (by simp)
  exact ⟨t, by simpa using htJ, by simpa [sub_eq_zero] using ht⟩
theorem isSquare_one_add_four_mul_of_mem {J : Ideal R} [HenselianRing R J]
    {c : R} (hc : c ∈ J) : IsSquare (1 + 4 * c) := by
  obtain ⟨t, -, ht⟩ := exists_sq_add_eq_of_mem hc
  refine ⟨1 + 2 * t, ?_⟩
  rw [← ht]
  ring
end HenselianRing
end TauCeti
end
end

-- TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
section
section
open WithZero
namespace TauCeti
variable {R K S : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommSemiring S] [Algebra S R]
  {v : IsDedekindDomain.HeightOneSpectrum R}
noncomputable abbrev adicCompletionIntegersAlgebra :
    Algebra S (v.adicCompletionIntegers K) :=
  Algebra.compHom _ (algebraMap S R)
noncomputable local instance (priority := 50) instAdiccompletionintegersalgebraAt601L9 {R0 K0 S0 : Type*} [CommRing R0] [IsDedekindDomain R0] [Field K0]
    [Algebra R0 K0] [IsFractionRing R0 K0] [CommSemiring S0] [Algebra S0 R0]
    {v0 : IsDedekindDomain.HeightOneSpectrum R0} : Algebra S0 (v0.adicCompletionIntegers K0) :=
  TauCeti.adicCompletionIntegersAlgebra
theorem adicCompletionIntegersIsScalarTower :
    IsScalarTower S R (v.adicCompletionIntegers K) :=
  .of_algebraMap_eq fun _ ↦ rfl
noncomputable local instance instAdiccompletionintegersisscalartowerAt601L13 {R0 K0 S0 : Type*} [CommRing R0] [IsDedekindDomain R0] [Field K0]
    [Algebra R0 K0] [IsFractionRing R0 K0] [CommSemiring S0] [Algebra S0 R0]
    {v0 : IsDedekindDomain.HeightOneSpectrum R0} : IsScalarTower S0 R0 (v0.adicCompletionIntegers K0) :=
  TauCeti.adicCompletionIntegersIsScalarTower
theorem isUniformizer_adicCompletion_iff {x : v.adicCompletion K} :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer x ↔
      Valued.v x = exp (-1) := by
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)]
  rfl
end TauCeti
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
instance adicCompletion_charZero [CharZero K] (v : HeightOneSpectrum R) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
@[simp]
lemma under_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).under R = v.asIdeal := by
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
theorem isUnit_algebraMap_adicCompletionIntegers_iff (v : HeightOneSpectrum R) (r : R) :
    IsUnit (algebraMap R (v.adicCompletionIntegers K) r) ↔ r ∉ v.asIdeal := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← Ideal.mem_under,
    v.under_maximalIdeal_adicCompletionIntegers]
theorem natCard_quotient_span_algebraMap_adicCompletionIntegers (v : HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) :
    Nat.card (v.adicCompletionIntegers K ⧸
      Ideal.span {algebraMap R (v.adicCompletionIntegers K) r}) = 1 := by
  rw [Ideal.span_singleton_eq_top.mpr ((v.isUnit_algebraMap_adicCompletionIntegers_iff r).mpr hr),
    Nat.card_eq_one_iff_unique]
  exact ⟨Ideal.Quotient.subsingleton_iff.mpr rfl, inferInstance⟩
theorem exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow
    (v : HeightOneSpectrum R) {r : R} (hr : r ≠ 0) :
    ∃ e : ℕ, Ideal.span {algebraMap R (v.adicCompletionIntegers K) r} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  refine exists_maximalIdeal_pow_eq_of_principal _ (IsPrincipalIdealRing.principal _) _ ?_
  rw [Ne, Ideal.span_singleton_eq_bot,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R (v.adicCompletionIntegers K))]
  exact hr
section SingleCompletion
variable (v : HeightOneSpectrum R)
@[simp]
theorem algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (r : R) :
    algebraMap K (v.adicCompletion K) (algebraMap R K r) =
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (algebraMap R (v.adicCompletionIntegers K) r) := by
  rw [ValuationSubring.algebraMap_apply, algebraMap_adicCompletionIntegers_apply,
    algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply]
theorem exists_isUnit_adicCompletionIntegers_of_valuation_eq_one {c : K}
    (hc : v.valuation K c = 1) :
    ∃ u : v.adicCompletionIntegers K, IsUnit u ∧
      (u : v.adicCompletion K) = algebraMap K (v.adicCompletion K) c := by
  have hv : Valued.v (algebraMap K (v.adicCompletion K) c) = 1 := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
    simpa using hc
  exact ⟨⟨_, (mem_adicCompletionIntegers _ K v).mpr hv.le⟩,
    adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hv, rfl⟩
theorem valued_algebraMap_eq_exp_neg_one_of_irreducible {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  exact TauCeti.isUniformizer_adicCompletion_iff.mp huni
@[simp]
theorem map_asIdeal_adicCompletionIntegers :
    Ideal.map (algebraMap R (v.adicCompletionIntegers K)) v.asIdeal =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap,
      ← Ideal.under_def, v.under_maximalIdeal_adicCompletionIntegers]
  · obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    have hπmem : π ∈ v.asIdeal := by
      rw [← v.intValuation_lt_one_iff_mem, hπ]
      simp
    have hπval : Valued.v
        (algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K) = exp (-1) := by
      rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
        valuation_of_algebraMap, hπ]
    have hπuni : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer
        (algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K) := by
      exact TauCeti.isUniformizer_adicCompletion_iff.mpr hπval
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
      (v.adicCompletionIntegers K)
    have hϖuni : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer
        (ϖ : v.adicCompletion K) :=
      Valuation.isUniformizer_of_maximalIdeal_eq_span _ hϖ.maximalIdeal_eq
    rw [hϖ.maximalIdeal_eq]
    have hassoc : Associated ϖ (algebraMap R (v.adicCompletionIntegers K) π) :=
      Valuation.associated_of_isUniformizer hϖuni hπuni
    rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem _ hπmem))
@[simp]
theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  have hπn : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) ^ n =
      exp (-(n : ℤ)) := by
    rw [v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ, ← exp_nsmul]
    simp
  rw [← hπn]
  exact Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπ n) x
theorem mem_asIdeal_pow_iff_valued_algebraMap_le {r : R} {n : ℕ} :
    r ∈ v.asIdeal ^ n ↔ Valued.v (algebraMap R (v.adicCompletion K) r) ≤ exp (-(n : ℤ)) := by
  rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap, intValuation_le_pow_iff_mem]
theorem exists_ne_zero_mem_maximalIdeal_valued_lt {a b : v.adicCompletionIntegers K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ s : v.adicCompletionIntegers K,
      s ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ∧ s ≠ 0 ∧
        Valued.v (s : v.adicCompletion K) < Valued.v (a : v.adicCompletion K) ∧
        Valued.v (s : v.adicCompletion K) < Valued.v (b : v.adicCompletion K) ∧
        Valued.v (s : v.adicCompletion K) < 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπv : Valued.v (π : v.adicCompletion K) = exp (-1) := by
    rw [← Algebra.algebraMap_ofSubsemiring_apply
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).valuationSubring π]
    exact v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
  have haval0 : Valued.v (a : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact ha0
  have hbval0 : Valued.v (b : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact hb0
  obtain ⟨n, hna, hnb⟩ := exists_exp_neg_natCast_lt_and_lt haval0 hbval0
  let s : v.adicCompletionIntegers K := π ^ (n + 1)
  have hsv : Valued.v (s : v.adicCompletion K) = exp (-((n + 1 : ℕ) : ℤ)) := by
    simp only [s]
    push_cast
    rw [map_pow, hπv, ← exp_nsmul, nsmul_eq_mul]
    congr 1
    omega
  have hsm : s ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    have h := v.mem_maximalIdeal_pow_iff (K := K) (x := s) (n := 1)
    rw [pow_one] at h
    apply h.mpr
    rw [hsv]
    exact exp_le_exp.mpr (by omega)
  have hs0 : s ≠ 0 := pow_ne_zero _ hπ.ne_zero
  refine ⟨s, hsm, hs0, ?_, ?_, ?_⟩
  · rw [hsv]
    exact (exp_lt_exp.mpr (by omega)).trans hna
  · rw [hsv]
    exact (exp_lt_exp.mpr (by omega)).trans hnb
  · rw [hsv, ← exp_zero, exp_lt_exp]
    omega
instance isTopologicalRing_adicCompletionIntegers :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)
theorem isOpen_setOf_valued_le {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    IsOpen {z : v.adicCompletion K | Valued.v z ≤ γ} := by
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K γ
  have hr0 : Valued.v.restrict z ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, hz]
    exact hγ
  have h : {y : v.adicCompletion K | Valued.v y ≤ γ} =
      {y : v.adicCompletion K | Valued.v.restrict y ≤ Valued.v.restrict z} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Valuation.restrict_le_iff, hz]
  rw [h]
  exact Valued.isOpen_closedBall _ hr0
theorem isOpen_maximalIdeal_pow_adicCompletionIntegers (n : ℕ) :
    IsOpen ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) := by
  have h : ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
        Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) =
      (fun x : v.adicCompletionIntegers K ↦ (x : v.adicCompletion K)) ⁻¹'
        {y : v.adicCompletion K | Valued.v y ≤ exp (-(n : ℤ))} :=
    Set.ext fun x ↦ v.mem_maximalIdeal_pow_iff (K := K)
  rw [h]
  exact (v.isOpen_setOf_valued_le (K := K) exp_ne_zero).preimage continuous_subtype_val
theorem exists_maximalIdeal_pow_subset_of_mem_nhds {s : Set (v.adicCompletionIntegers K)}
    (hs : s ∈ nhds 0) : ∃ n : ℕ, ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) ⊆ s := by
  obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
  rw [ZeroMemClass.coe_zero] at ht
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, exp m < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    refine ⟨log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) - 1, ?_⟩
    conv_rhs => rw [← exp_log (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)]
    exact exp_lt_exp.mpr (by lia)
  refine ⟨(-m).toNat, fun x hx ↦ hts ?_⟩
  refine Set.mem_preimage.mpr (hγ ?_)
  have h1 := v.mem_maximalIdeal_pow_iff (K := K) |>.mp hx
  refine Set.mem_ofPred.mpr ((Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr
    (h1.trans_lt ?_))
  calc exp (-(((-m).toNat : ℤ))) ≤ exp m := exp_le_exp.mpr (by lia)
    _ < _ := hm
theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
  isAdic_iff.mpr ⟨isOpen_maximalIdeal_pow_adicCompletionIntegers (K := K) v,
    fun _ hs ↦ exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) v hs⟩
instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup
instance isAdicComplete_adicCompletionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) :=
  (IsAdic.isAdicComplete_iff (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K))).mpr
    ⟨inferInstance, inferInstance⟩
theorem exists_valued_sub_le (x : v.adicCompletionIntegers K) (n : ℕ) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) ≤
      exp (-(n : ℤ)) := by
  let U : Set (v.adicCompletionIntegers K) := (· - x) ⁻¹'
    ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K))
  have hU : IsOpen (((↑) : v.adicCompletionIntegers K → v.adicCompletion K) '' U) :=
    (Valued.isOpen_valuationSubring _).isOpenMap_subtype_val _
      ((v.isOpen_maximalIdeal_pow_adicCompletionIntegers n).preimage (continuous_sub_right x))
  obtain ⟨z, y, hy, hyz⟩ := (denseRange_algebraMap (K := K) v).exists_mem_open hU
    ⟨x, x, by simp [U], rfl⟩
  have hz : v.valuation K z ≤ 1 := by
    have hy1 : Valued.v (algebraMap K (v.adicCompletion K) z) ≤ 1 :=
      hyz ▸ (mem_adicCompletionIntegers R K v).mp y.2
    rwa [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation'] at hy1
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz (Units.mk0 (exp (-(n : ℤ))) exp_ne_zero)
  refine ⟨a, ?_⟩
  have hxy : Valued.v ((x : v.adicCompletion K) - y) ≤ exp (-(n : ℤ)) := by
    have hy' := (v.mem_maximalIdeal_pow_iff (K := K)).mp hy
    rwa [AddSubgroupClass.coe_sub, Valuation.map_sub_swap] at hy'
  have hza : Valued.v ((y : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) ≤
      exp (-(n : ℤ)) := by
    rw [hyz, IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
      Algebra.algebraMap_self, RingHom.id_apply, Valuation.map_sub_swap]
    exact ha.le
  rw [← sub_add_sub_cancel _ (y : v.adicCompletion K)]
  exact Valuation.map_add_le _ hxy hza
theorem denseRange_algebraMap_adicCompletionIntegers :
    DenseRange (algebraMap R (v.adicCompletionIntegers K)) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_closure_iff_nhds']
  intro U hU
  have hzero : (fun z : v.adicCompletionIntegers K ↦ x - z) ⁻¹' U ∈ nhds 0 := by
    apply (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨n, hn⟩ := v.exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) hzero
  obtain ⟨a, ha⟩ := v.exists_valued_sub_le (K := K) x n
  refine ⟨⟨algebraMap R (v.adicCompletionIntegers K) a, ⟨a, rfl⟩⟩, ?_⟩
  have hdiff : x - algebraMap R (v.adicCompletionIntegers K) a ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
    rw [v.mem_maximalIdeal_pow_iff (K := K)]
    push_cast [IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K)
      (v.adicCompletion K)]
    exact ha
  simpa only [Set.mem_preimage, sub_sub_cancel] using hn hdiff
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_le (K := K) x 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    push_cast [IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K)
      (v.adicCompletion K)]
    rw [Valuation.map_sub_swap]
    exact ha.trans_lt (by simp)
instance finite_residueField_adicCompletionIntegers [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
@[simp]
theorem residueFieldEquivAdicCompletionIntegers_apply_mk (a : R) :
    v.residueFieldEquivAdicCompletionIntegers (K := K) (Ideal.Quotient.mk v.asIdeal a) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (algebraMap R (v.adicCompletionIntegers K) a) := (rfl)
end SingleCompletion
variable (K) in
noncomputable def adicCompletionIntegersSubmodule (v : HeightOneSpectrum R) :
    Submodule R (v.adicCompletion K) :=
  { carrier := v.adicCompletionIntegers K, add_mem' := add_mem
    zero_mem' := zero_mem _
    smul_mem' r x hx := by
      rw [Algebra.smul_def]
      exact mul_mem (coe_mem_adicCompletionIntegers v r) hx
  }
variable (K) in
@[simp]
theorem mem_adicCompletionIntegersSubmodule {v : HeightOneSpectrum R} {x : v.adicCompletion K} :
    x ∈ v.adicCompletionIntegersSubmodule K ↔ x ∈ v.adicCompletionIntegers K :=
  Iff.rfl
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti
noncomputable local instance (priority := 50) instAdiccompletionintegersalgebraAt601L317 {R0 K0 S0 : Type*} [CommRing R0] [IsDedekindDomain R0] [Field K0]
    [Algebra R0 K0] [IsFractionRing R0 K0] [CommSemiring S0] [Algebra S0 R0]
    {v0 : IsDedekindDomain.HeightOneSpectrum R0} : Algebra S0 (v0.adicCompletionIntegers K0) :=
  TauCeti.adicCompletionIntegersAlgebra
noncomputable local instance instAdiccompletionintegersisscalartowerAt601L318 {R0 K0 S0 : Type*} [CommRing R0] [IsDedekindDomain R0] [Field K0]
    [Algebra R0 K0] [IsFractionRing R0 K0] [CommSemiring S0] [Algebra S0 R0]
    {v0 : IsDedekindDomain.HeightOneSpectrum R0} : IsScalarTower S0 R0 (v0.adicCompletionIntegers K0) :=
  TauCeti.adicCompletionIntegersIsScalarTower
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
noncomputable def residueFieldAlgEquivAdicCompletionIntegers
    (S : Type*) [CommRing S] [Algebra S R] {v : IsDedekindDomain.HeightOneSpectrum R} :
    (R ⧸ v.asIdeal) ≃ₐ[S] IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  AlgEquiv.ofRingEquiv (f := v.residueFieldEquivAdicCompletionIntegers (K := K))
    (fun c ↦ v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := K)
      (algebraMap S R c))
@[simp]
theorem residueFieldAlgEquivAdicCompletionIntegers_apply
    (S : Type*) [CommRing S] [Algebra S R] {v : IsDedekindDomain.HeightOneSpectrum R}
    (x : R ⧸ v.asIdeal) :
    residueFieldAlgEquivAdicCompletionIntegers (K := K) S x =
      v.residueFieldEquivAdicCompletionIntegers (K := K) x := (rfl)
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.AdicCompletion
section
section
open IsDedekindDomain WithZero
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
local instance : IsLinearTopology (v.adicCompletionIntegers K) (v.adicCompletionIntegers K) :=
  v.isAdic_maximalIdeal_adicCompletionIntegers (K := K) ▸ Ideal.isLinearTopology (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
local instance : Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)⟩
variable (W : WeierstrassCurve (v.adicCompletionIntegers K))
instance isIntegral_baseChange_adicCompletion :
    WeierstrassCurve.IsIntegral
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).valuationSubring
        (W.baseChange (v.adicCompletion K)) :=
  ⟨W, rfl⟩
private theorem valued_coe_isUnit {a : (v.adicCompletionIntegers K)} (ha : IsUnit a) :
    Valued.v (a : (v.adicCompletion K)) = 1 :=
  (Valuation.integer.integers
    (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one.mp ha
private theorem valued_formalInverseEval {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :
    Valued.v (W.formalInverseEval t : (v.adicCompletion K)) = Valued.v (t : (v.adicCompletion K)) := by
  have hE : PowerSeries.HasEval t :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isTopologicallyNilpotent_of_mem ht
  rw [WeierstrassCurve.formalInverseEval_eq W hE]
  push_cast
  rw [Valuation.map_neg, map_mul, valued_coe_isUnit v
      (WeierstrassCurve.isUnit_formalInverseDenomInvEval W hE), mul_one]
private theorem valued_formalWEval {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :
    Valued.v (W.formalWEval t : (v.adicCompletion K)) = Valued.v (t : (v.adicCompletion K)) ^ 3 := by
  have hE : PowerSeries.HasEval t :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isTopologicallyNilpotent_of_mem ht
  rw [WeierstrassCurve.formalWEval_eq_pow_mul_formalUEval W hE]
  push_cast
  rw [map_mul, map_pow, valued_coe_isUnit v
      (WeierstrassCurve.isUnit_formalUEval W hE), mul_one]
private theorem ne_of_valued_lt {a b : (v.adicCompletionIntegers K)}
    (h : Valued.v (a : (v.adicCompletion K)) < Valued.v (b : (v.adicCompletion K))) : a ≠ b :=
  fun hab ↦ h.ne (by rw [hab])
private theorem eq_two_of_formalInverseEval_self {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0)
    (hfix : t = W.formalInverseEval t) :
    2 = W.a₁ * t + W.a₃ * W.formalWEval t := by
  have hE : PowerSeries.HasEval t :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isTopologicallyNilpotent_of_mem ht
  have h := WeierstrassCurve.formalInverseEval_mul_formalInverseDenomEval W hE
  rw [← hfix, WeierstrassCurve.formalInverseDenomEval_eq W hE] at h
  apply mul_left_cancel₀ ht0
  linear_combination h
private theorem ne_formalInverseEval_self {t : (v.adicCompletionIntegers K)} (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0)
    (h2 : Valued.v (t : (v.adicCompletion K)) < Valued.v ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K))) :
    t ≠ W.formalInverseEval t := by
  intro hfix
  have hw_le : Valued.v (W.formalWEval t : (v.adicCompletion K)) ≤ Valued.v (t : (v.adicCompletion K)) := by
    rw [valued_formalWEval v W ht]
    calc
      Valued.v (t : (v.adicCompletion K)) ^ 3 = Valued.v (t : (v.adicCompletion K)) * Valued.v (t : (v.adicCompletion K)) ^ 2 :=
        pow_succ' _ 2
      _ ≤ Valued.v (t : (v.adicCompletion K)) * 1 :=
        mul_le_mul' le_rfl (pow_le_one' t.property 2)
      _ = Valued.v (t : (v.adicCompletion K)) := mul_one _
  have hcoe := congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K)))
    (eq_two_of_formalInverseEval_self v W ht ht0 hfix)
  push_cast at hcoe
  have hval : Valued.v ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K)) ≤ Valued.v (t : (v.adicCompletion K)) := by
    rw [hcoe]
    refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' W.a₁.property le_rfl).trans_eq (one_mul _)
    · rw [map_mul]
      exact (mul_le_mul' W.a₃.property hw_le).trans_eq (one_mul _)
  exact (not_le_of_gt h2) hval
private theorem exists_aux_param [(W.baseChange (v.adicCompletion K)).IsElliptic] {t : (v.adicCompletionIntegers K)}
    (ht : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) (ht0 : t ≠ 0) :
    ∃ s : (v.adicCompletionIntegers K), s ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ∧ s ≠ 0 ∧ s ≠ t ∧ s ≠ W.formalInverseEval t ∧
      s ≠ W.formalInverseEval s := by
  by_cases htwo : (2 : (v.adicCompletion K)) = 0
  ·
    have htwo' : ((2 : (v.adicCompletionIntegers K)) : (v.adicCompletion K)) = 0 := htwo
    have ha₁a₃ : (W.a₁ : (v.adicCompletion K)) ≠ 0 ∨ (W.a₃ : (v.adicCompletion K)) ≠ 0 := by
      simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        Algebra.algebraMap_ofSubsemiring_apply]
        using (W.baseChange (v.adicCompletion K)).a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero
          (W.baseChange (v.adicCompletion K)).isUnit_Δ.ne_zero htwo
    by_cases ha₁ : (W.a₁ : (v.adicCompletion K)) = 0
    · have ha₃ := ha₁a₃.resolve_left (fun h ↦ h ha₁)
      have ha₃O : W.a₃ ≠ 0 := fun h ↦ ha₃ (by simp [h])
      obtain ⟨s, hsm, hs0, hst, _, _⟩ :=
        v.exists_ne_zero_mem_maximalIdeal_valued_lt ht0 ha₃O
      refine ⟨s, hsm, hs0, ne_of_valued_lt v hst,
        ne_of_valued_lt v (valued_formalInverseEval v W ht ▸ hst), ?_⟩
      intro hfix
      have hcoe := congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K)))
        (eq_two_of_formalInverseEval_self v W hsm hs0 hfix)
      push_cast at hcoe
      rw [htwo', ha₁, zero_mul, zero_add] at hcoe
      have hw0 : (W.formalWEval s : (v.adicCompletion K)) ≠ 0 :=
        W.algebraMap_formalWEval_ne_zero
          ((Fact.out : IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).isTopologicallyNilpotent_of_mem hsm)
          ((FaithfulSMul.algebraMap_injective (v.adicCompletionIntegers K) (v.adicCompletion K)).ne hs0)
      exact (mul_ne_zero ha₃ hw0) hcoe.symm
    · have ha₁O : W.a₁ ≠ 0 := fun h ↦ ha₁ (by simp [h])
      obtain ⟨s, hsm, hs0, hst, hsa₁, hsone⟩ :=
        v.exists_ne_zero_mem_maximalIdeal_valued_lt ht0 ha₁O
      refine ⟨s, hsm, hs0, ne_of_valued_lt v hst,
        ne_of_valued_lt v (valued_formalInverseEval v W ht ▸ hst), ?_⟩
      intro hfix
      have hcoe := congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K)))
        (eq_two_of_formalInverseEval_self v W hsm hs0 hfix)
      push_cast at hcoe
      rw [htwo'] at hcoe
      have hsval0 : Valued.v (s : (v.adicCompletion K)) ≠ 0 := by
        exact (map_eq_zero (Valued.v :
          Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).not.mpr
            (fun h ↦ hs0 (ZeroMemClass.coe_eq_zero.mp h))
      have hsq : Valued.v (s : (v.adicCompletion K)) ^ 2 < Valued.v (W.a₁ : (v.adicCompletion K)) := by
        calc
          Valued.v (s : (v.adicCompletion K)) ^ 2 = Valued.v (s : (v.adicCompletion K)) * Valued.v (s : (v.adicCompletion K)) :=
            pow_two _
          _ < 1 * Valued.v (s : (v.adicCompletion K)) :=
            mul_lt_mul_of_pos_right hsone (pos_iff_ne_zero.mpr hsval0)
          _ = Valued.v (s : (v.adicCompletion K)) := one_mul _
          _ < Valued.v (W.a₁ : (v.adicCompletion K)) := hsa₁
      have hw_le : Valued.v (W.a₃ * W.formalWEval s : (v.adicCompletion K)) ≤
          Valued.v (s : (v.adicCompletion K)) ^ 3 := by
        rw [map_mul, valued_formalWEval v W hsm]
        exact (mul_le_mul' W.a₃.property le_rfl).trans_eq (one_mul _)
      have hval : Valued.v (W.a₃ * W.formalWEval s : (v.adicCompletion K)) <
          Valued.v (W.a₁ * s : (v.adicCompletion K)) := hw_le.trans_lt (by
        rw [map_mul, pow_succ]
        exact mul_lt_mul_of_pos_right hsq (pos_iff_ne_zero.mpr hsval0))
      have heq : (W.a₁ * s : (v.adicCompletion K)) = -(W.a₃ * W.formalWEval s : (v.adicCompletion K)) :=
        eq_neg_of_add_eq_zero_left hcoe.symm
      exact hval.ne (by rw [heq, Valuation.map_neg])
  ·
    have htwoO : (2 : (v.adicCompletionIntegers K)) ≠ 0 := fun h ↦ htwo (congrArg (fun a : (v.adicCompletionIntegers K) ↦ (a : (v.adicCompletion K))) h)
    obtain ⟨s, hsm, hs0, hst, hs2, _⟩ :=
      v.exists_ne_zero_mem_maximalIdeal_valued_lt ht0 htwoO
    refine ⟨s, hsm, hs0, ne_of_valued_lt v hst,
      ne_of_valued_lt v (valued_formalInverseEval v W ht ▸ hst),
      ne_formalInverseEval_self v W hsm hs0 hs2⟩
private theorem exists_aux_point [(W.baseChange (v.adicCompletion K)).IsElliptic]
    {P : FormalGroupPoint W (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))} (hP0 : P ≠ 0) :
    ∃ U : FormalGroupPoint W (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)), U ≠ 0 ∧ U ≠ P ∧ U ≠ -P ∧ -U ≠ P ∧
      -U ≠ -P ∧ U ≠ -U := by
  have hPval0 : P.val ≠ 0 := fun h ↦ hP0 (FormalGroupPoint.ext (by simpa using h))
  obtain ⟨u, hu, hu0, huP, huInvP, huInv⟩ := exists_aux_param v W P.property hPval0
  let U : FormalGroupPoint W (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := ⟨u, hu⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hu0 (congrArg FormalGroupPoint.val h)
  · exact fun h ↦ huP (congrArg FormalGroupPoint.val h)
  · exact fun h ↦ huInvP (by simpa [U] using congrArg FormalGroupPoint.val h)
  · intro h
    apply huInvP
    simpa [U] using congrArg FormalGroupPoint.val (congrArg Neg.neg h)
  · intro h
    apply huP
    simpa [U] using congrArg FormalGroupPoint.val (neg_injective h)
  · exact fun h ↦ huInv (by simpa [U] using congrArg FormalGroupPoint.val h)
section AdicCompletion
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
private theorem exists_aux_point_simple
    {P : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))}
    (hPneg : P ≠ -P) :
    ∃ U : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)),
      U ≠ P ∧ U ≠ -P ∧ U ≠ -U := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hPneg (by simp)
  obtain ⟨U, _, hUP, hUnP, _, _, hUnegn⟩ := exists_aux_point u C hP0
  exact ⟨U, hUP, hUnP, hUnegn⟩
open Classical in
@[simp]
theorem formalPoint_add_adicCompletion
    (P Q : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) :
    C.formalPoint (K := u.adicCompletion F)
        (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F))
        (P + Q).property =
      C.formalPoint (K := u.adicCompletion F)
          (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F))
          P.property +
        C.formalPoint (K := u.adicCompletion F)
          (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F))
          Q.property :=
  formalPoint_add (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) C
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP) P Q
open Classical in
noncomputable def formalPointHomAdicCompletion :
    FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) →+
      (C.baseChange (u.adicCompletion F)).toAffine.Point :=
  C.formalPointHom (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP)
open Classical in
@[simp]
theorem formalPointHomAdicCompletion_apply
    (P : FormalGroupPoint C (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) :
    C.formalPointHomAdicCompletion u P =
      C.formalPoint (K := u.adicCompletion F)
        (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) P.property :=
  formalPointHom_apply (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) C
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP) P
open Classical in
theorem formalPointHomAdicCompletion_injective :
    Function.Injective (C.formalPointHomAdicCompletion u) :=
  formalPointHom_injective (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) C
    (fun P hP ↦ exists_aux_point_simple u C (P := P) hP)
end AdicCompletion
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
section
section
namespace WeierstrassCurve
section AdicCompletion
open IsDedekindDomain
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)
local instance : IsLinearTopology (u.adicCompletionIntegers F) (u.adicCompletionIntegers F) :=
  u.isAdic_maximalIdeal_adicCompletionIntegers (K := F) ▸ Ideal.isLinearTopology (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))
local instance : Fact (IsAdic (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) :=
  ⟨u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)⟩
variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]
open scoped Classical in
theorem one_lt_valuation_xCoord_formalPoint {t : (u.adicCompletionIntegers F)} (ht : t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F))) (ht0 : t ≠ 0) :
    1 < Valued.v ((C.formalPoint (K := (u.adicCompletion F))
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht).xCoord) := by
  have hkey := congrArg (Valued.v (R := (u.adicCompletion F))) (C.xCoord_formalPoint_mul_eq_one (K := (u.adicCompletion F))
    (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht ht0)
  rw [map_mul, map_one] at hkey
  have hcoe : ∀ z : (u.adicCompletionIntegers F), algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) z = (z : (u.adicCompletion F)) :=
    fun z ↦ Algebra.algebraMap_ofSubsemiring_apply _ z
  have hsmall : Valued.v (algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) (t ^ 2 * C.formalUEval t)) < 1 := by
    rw [hcoe]
    push_cast
    rw [map_mul, map_pow]
    calc Valued.v (t : (u.adicCompletion F)) ^ 2 * Valued.v ((C.formalUEval t : (u.adicCompletionIntegers F)) : (u.adicCompletion F))
        ≤ Valued.v (t : (u.adicCompletion F)) ^ 2 * 1 := mul_le_mul' le_rfl (C.formalUEval t).property
      _ = Valued.v (t : (u.adicCompletion F)) * Valued.v (t : (u.adicCompletion F)) := by rw [mul_one, sq]
      _ ≤ 1 * Valued.v (t : (u.adicCompletion F)) := mul_le_mul' t.property le_rfl
      _ = Valued.v (t : (u.adicCompletion F)) := one_mul _
      _ < 1 := (Valuation.mem_maximalIdeal_iff _ Valued.v).mp ht
  by_contra hle
  push Not at hle
  refine absurd hkey (ne_of_lt ?_)
  calc Valued.v ((C.formalPoint (K := (u.adicCompletion F))
          (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht).xCoord) *
        Valued.v (algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) (t ^ 2 * C.formalUEval t))
      ≤ 1 * Valued.v (algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) (t ^ 2 * C.formalUEval t)) :=
        mul_le_mul' hle le_rfl
    _ = Valued.v (algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) (t ^ 2 * C.formalUEval t)) := one_mul _
    _ < 1 := hsmall
open scoped Classical in
theorem exists_formalPoint_eq_of_one_lt_valuation_xCoord
    {P : (C.baseChange (u.adicCompletion F)).toAffine.Point} (hP : 1 < Valued.v (Affine.Point.xCoord P)) :
    ∃ t : (u.adicCompletionIntegers F), ∃ ht : t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)), C.formalPoint (K := (u.adicCompletion F))
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht = P := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [Affine.Point.xCoord_some] at hP
  have : WeierstrassCurve.IsIntegral (Valued.v : Valuation (u.adicCompletion F) (WithZero
    (Multiplicative ℤ))).valuationSubring (C.baseChange (u.adicCompletion F)) := ⟨C, rfl⟩
  have hlt : Valued.v x < Valued.v y := Affine.valuation_x_lt_valuation_y Valued.v hns.left hP
  have hy1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v y := hP.trans hlt
  have hyv0 : (0 : WithZero (Multiplicative ℤ)) < Valued.v y := zero_lt_one.trans hy1
  have htv : Valued.v (-(x / y)) < 1 := by
    rw [Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ hyv0).mpr hlt
  have hsv : Valued.v (-y⁻¹) < 1 := by
    rw [Valuation.map_neg, map_inv₀]
    exact (inv_lt_one₀ hyv0).mpr hy1
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy1
  obtain ⟨t, htm, hct⟩ : ∃ t : (u.adicCompletionIntegers F), t ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ∧ algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) t = -(x / y) :=
    ⟨⟨-(x / y), (HeightOneSpectrum.mem_adicCompletionIntegers A F u).mpr htv.le⟩,
      (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr htv,
      Algebra.algebraMap_ofSubsemiring_apply _ _⟩
  obtain ⟨s, hsm, hcs⟩ : ∃ s : (u.adicCompletionIntegers F), s ∈ (IsLocalRing.maximalIdeal (u.adicCompletionIntegers F)) ∧ algebraMap (u.adicCompletionIntegers F) (u.adicCompletion F) s = -y⁻¹ :=
    ⟨⟨-y⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers A F u).mpr hsv.le⟩,
      (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr hsv,
      Algebra.algebraMap_ofSubsemiring_apply _ _⟩
  refine ⟨t, htm, C.formalPoint_eq_some (K := (u.adicCompletion F)) _ htm hsm hns ?_ ?_⟩
  · rw [hct]
    field_simp
  · rw [hcs]
    field_simp
open scoped Classical in
@[simp]
theorem range_formalPointHomAdicCompletion :
    Set.range (C.formalPointHomAdicCompletion u) =
      {P | P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P)} := by
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    rw [formalPointHomAdicCompletion_apply]
    rcases eq_or_ne Q.val 0 with h | h
    · exact Or.inl (C.formalPoint_of_param_eq_zero _ Q.property h)
    · exact Or.inr (C.one_lt_valuation_xCoord_formalPoint u Q.property h)
  · rintro (rfl | hP)
    · exact ⟨0, map_zero _⟩
    · obtain ⟨t, ht, hteq⟩ := C.exists_formalPoint_eq_of_one_lt_valuation_xCoord u hP
      exact ⟨⟨t, ht⟩, by rw [formalPointHomAdicCompletion_apply]; exact hteq⟩
open scoped Classical in
theorem valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_notMem_range
    {P : (C.baseChange (u.adicCompletion F)).toAffine.Point}
    (hP : P ∉ (C.formalPointHomAdicCompletion u).range) :
    Valued.v (Affine.Point.xCoord P) ≤ 1 ∧ Valued.v (Affine.Point.yCoord P) ≤ 1 := by
  have hmem : P ∈ (C.formalPointHomAdicCompletion u).range ↔
      P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P) :=
    Set.ext_iff.mp (C.range_formalPointHomAdicCompletion u) P
  rw [hmem] at hP
  push Not at hP
  obtain ⟨hP0, hx⟩ := hP
  have : WeierstrassCurve.IsIntegral (Valued.v : Valuation (u.adicCompletion F) (WithZero
    (Multiplicative ℤ))).valuationSubring (C.baseChange (u.adicCompletion F)) := ⟨C, rfl⟩
  exact Affine.valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two Valued.v
    (Affine.Point.nonsingular_coords hP0).left (hx.trans_lt (by simp))
end AdicCompletion
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.PolePoints
section
section
open IsDedekindDomain WeierstrassCurve
namespace WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem one_lt_valuation_xCoord_add (P : TauCeti.Place F K) {Q₁ Q₂ : (W⁄K).toAffine.Point}
    (h₁ : 1 < P.valuation Q₁.xCoord) (h₂ : 1 < P.valuation Q₂.xCoord) (h : Q₁ + Q₂ ≠ 0) :
    1 < P.valuation (Q₁ + Q₂).xCoord := by
  classical
  set u : HeightOneSpectrum P.integers := TauCeti.Place.center (R := P.integers) P fun r ↦ r.2
  have hu : u.valuation K = P.valuation := P.valuation_center _
  have hval : ∀ x : K, Valued.v (algebraMap K (u.adicCompletion K) x) = P.valuation x := fun x ↦
    (u.valuedAdicCompletion_eq_valuation' x).trans (by rw [hu])
  have hF : ∀ c : F, algebraMap F (u.adicCompletion K) c ∈ u.adicCompletionIntegers K := fun c ↦ by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      IsScalarTower.algebraMap_apply F K (u.adicCompletion K), hval]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  let _ : Algebra F (u.adicCompletionIntegers K) :=
    ((algebraMap F (u.adicCompletion K)).codRestrict _ hF).toAlgebra
  have : IsScalarTower F (u.adicCompletionIntegers K) (u.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLinearTopology (u.adicCompletionIntegers K) (u.adicCompletionIntegers K) :=
    u.isAdic_maximalIdeal_adicCompletionIntegers (K := K) ▸ Ideal.isLinearTopology _
  have : Fact (IsAdic (IsLocalRing.maximalIdeal (u.adicCompletionIntegers K))) :=
    ⟨u.isAdic_maximalIdeal_adicCompletionIntegers (K := K)⟩
  set C : WeierstrassCurve (u.adicCompletionIntegers K) := W⁄(u.adicCompletionIntegers K)
  have hC : C.baseChange (u.adicCompletion K) = W⁄(u.adicCompletion K) :=
    W.map_baseChange (IsScalarTower.toAlgHom F (u.adicCompletionIntegers K) (u.adicCompletion K))
  have : (C.baseChange (u.adicCompletion K)).IsElliptic := by rw [hC]; infer_instance
  have key : ∀ V : WeierstrassCurve (u.adicCompletion K), V = C.baseChange (u.adicCompletion K) →
      ∀ R₁ R₂ : V.toAffine.Point, 1 < Valued.v R₁.xCoord → 1 < Valued.v R₂.xCoord →
        R₁ + R₂ ≠ 0 → 1 < Valued.v (R₁ + R₂).xCoord := by
    rintro V rfl R₁ R₂ hR₁ hR₂ hR
    have hmem : ∀ R : (C.baseChange (u.adicCompletion K)).toAffine.Point, 1 < Valued.v R.xCoord →
        R ∈ (C.formalPointHomAdicCompletion u).range := fun R hR ↦ by
      rw [← SetLike.mem_coe, AddMonoidHom.coe_range, range_formalPointHomAdicCompletion]
      exact Or.inr hR
    have hsum := (C.formalPointHomAdicCompletion u).range.add_mem (hmem R₁ hR₁) (hmem R₂ hR₂)
    rw [← SetLike.mem_coe, AddMonoidHom.coe_range, range_formalPointHomAdicCompletion,
      Set.mem_ofPred_eq] at hsum
    exact hsum.resolve_left hR
  let ι : K →ₐ[F] u.adicCompletion K := IsScalarTower.toAlgHom F K _
  have hx : ∀ Q : (W⁄K).toAffine.Point, Valued.v (Point.map ι Q).xCoord = P.valuation Q.xCoord :=
    fun Q ↦ by rw [Point.xCoord_map, IsScalarTower.coe_toAlgHom', hval]
  have := key _ hC.symm (Point.map ι Q₁) (Point.map ι Q₂) (by rwa [hx]) (by rwa [hx])
    (by rw [← map_add]; exact fun h0 ↦ h ((Point.map_injective ι) (h0.trans (map_zero _).symm)))
  rwa [← map_add, hx] at this
def polePoints (P : TauCeti.Place F K) : AddSubgroup (W⁄K).toAffine.Point :=
  { carrier := {Q | Q = 0 ∨ 1 < P.valuation Q.xCoord}, add_mem' := by
      rintro Q₁ Q₂ (rfl | h₁) (rfl | h₂)
      · exact Or.inl (zero_add 0)
      · rw [zero_add]; exact Or.inr h₂
      · rw [add_zero]; exact Or.inr h₁
      · rcases eq_or_ne (Q₁ + Q₂) 0 with h | h
        · exact Or.inl h
        · exact Or.inr (one_lt_valuation_xCoord_add W P h₁ h₂ h)
    zero_mem' := Or.inl rfl
    neg_mem' := by
      rintro Q (rfl | h)
      · exact Or.inl neg_zero
      · exact Or.inr (by rwa [Point.xCoord_neg])
  }
@[simp]
theorem mem_polePoints_iff (P : TauCeti.Place F K) (Q : (W⁄K).toAffine.Point) :
    Q ∈ polePoints W P ↔ Q = 0 ∨ 1 < P.valuation Q.xCoord :=
  Iff.rfl
section Constant
variable [DecidableEq F]
theorem baseChange_mem_polePoints_iff (P : TauCeti.Place F K) (Q : (W⁄F).toAffine.Point) :
    Point.baseChange (W' := W) F K Q ∈ polePoints W P ↔ Q = 0 := by
  rw [mem_polePoints_iff, map_eq_zero_iff _ (Point.map_injective (W' := W) _), or_iff_left_iff_imp]
  intro h
  rw [Point.xCoord_map, Algebra.ofId_apply] at h
  exact absurd h (not_lt.mpr (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _))
theorem eq_of_sub_mem_polePoints (P : TauCeti.Place F K) {A : (W⁄K).toAffine.Point}
    {Q Q' : (W⁄F).toAffine.Point} (hQ : A - Point.baseChange (W' := W) F K Q ∈ polePoints W P)
    (hQ' : A - Point.baseChange (W' := W) F K Q' ∈ polePoints W P) : Q = Q' := by
  have := sub_mem hQ' hQ
  rw [sub_sub_sub_cancel_left, ← map_sub, baseChange_mem_polePoints_iff] at this
  exact sub_eq_zero.mp this
end Constant
end WeierstrassCurve.Affine
end
end

-- TauCeti.Algebra.GroupWithZero.Hom
section
section
variable {A B G : Type*} [MulOneClass A] [MulZeroOneClass B] [IsLeftCancelMulZero B]
  [FunLike G A B] [MulHomClass G A B]
namespace MulHomClass
theorem forall_apply_eq_zero_or_map_one (p : G) : (∀ x, p x = 0) ∨ p 1 = 1 := by
  by_cases h1 : p 1 = 0
  · exact .inl fun x => by rw [← mul_one x, map_mul, h1, mul_zero]
  · exact .inr <| mul_left_cancel₀ h1 <| by rw [← map_mul, mul_one, mul_one]
theorem map_one_of_exists_apply_ne_zero {p : G} (hp : ∃ x, p x ≠ 0) : p 1 = 1 :=
  (forall_apply_eq_zero_or_map_one p).resolve_left (not_forall.2 hp)
end MulHomClass
end
end

-- TauCeti.Algebra.Algebra.Hom
section
section
theorem AlgHom.algebraMap_toAlgebra_apply {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : A) :
    @algebraMap A B _ _ f.toRingHom.toAlgebra z = f z := by
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
section ToIntAlgHom
variable {R : Type*} {S : Type*} {T : Type*} [Ring R] [Ring S] [Ring T]
@[simp]
theorem RingHom.toIntAlgHom_id : (RingHom.id R).toIntAlgHom = AlgHom.id ℤ R :=
  AlgHom.ext fun _ ↦ rfl
@[simp]
theorem RingHom.toIntAlgHom_comp (f : S →+* T) (g : R →+* S) :
    (f.comp g).toIntAlgHom = f.toIntAlgHom.comp g.toIntAlgHom :=
  AlgHom.ext fun _ ↦ rfl
@[simp]
theorem RingHom.toIntAlgHom_toRingHom (f : R →+* S) : (f.toIntAlgHom : R →+* S) = f :=
  RingHom.ext fun _ ↦ rfl
@[simp]
theorem AlgHom.toRingHom_toIntAlgHom (φ : R →ₐ[ℤ] S) : ((φ : R →+* S)).toIntAlgHom = φ :=
  AlgHom.ext fun _ ↦ rfl
end ToIntAlgHom
theorem AlgHom.units_map_units_map_algebraMap {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (q : Rˣ) :
    Units.map ((f : A →+* B) : A →* B) (Units.map (algebraMap R A : R →* A) q) =
      Units.map (algebraMap R B : R →* B) q :=
  Units.ext (f.commutes q)
instance AlgHom.kernelIsMaximal {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (f : H →ₐ[k] k) : (RingHom.ker (f : H →+* k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (f : H →+* k)
    (fun r ↦ ⟨algebraMap k H r, f.commutes r⟩)
section FinrankEq
variable {K L M : Type*} [Field K] [DivisionRing L] [Semiring M] [Algebra K L] [Algebra K M]
  [FiniteDimensional K L] [Module.Finite K M]
noncomputable def AlgHom.algEquivOfFinrankEq (f : L →ₐ[K] M)
    (hfin : Module.finrank K L = Module.finrank K M) : L ≃ₐ[K] M :=
  letI := Algebra.semiringToRing (A := M) K
  haveI : Nontrivial M := Module.nontrivial_of_finrank_pos (R := K) (hfin ▸ Module.finrank_pos)
  AlgEquiv.ofBijective f
    ⟨f.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := f.toLinearMap)).mp f.injective⟩
@[simp]
theorem AlgHom.algEquivOfFinrankEq_apply (f : L →ₐ[K] M)
    (hfin : Module.finrank K L = Module.finrank K M) (x : L) :
    f.algEquivOfFinrankEq hfin x = f x :=
  AlgEquiv.ofBijective_apply f _ x
end FinrankEq
section Ranges
variable {k A R S : Type*} [CommSemiring k]
  [Semiring A] [Algebra k A] [Semiring R] [Algebra k R] [Semiring S] [Algebra k S]
theorem AlgHom.range_comp_left_of_injective (ψ : R →ₐ[k] S) (hψ : Function.Injective ψ) :
    Set.range (fun x : A →ₐ[k] R ↦ ψ.comp x) =
      {x | ∀ a, x a ∈ Set.range ψ} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ a
    exact ⟨y a, rfl⟩
  · intro hx
    let y := (AlgEquiv.ofInjective ψ hψ).symm.toAlgHom.comp (x.codRestrict ψ.range hx)
    refine ⟨y, ?_⟩
    ext a
    exact congrArg Subtype.val ((AlgEquiv.ofInjective ψ hψ).apply_symm_apply
      (⟨x a, hx a⟩ : ψ.range))
theorem AlgHom.range_comp_left_eq_of_adjoin_eq_top (ψ : R →ₐ[k] S)
    (hψ : Function.Injective ψ) {ι : Type*} {a : ι → A}
    (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    Set.range (fun x : A →ₐ[k] R ↦ ψ.comp x) =
      {x | ∀ i, x (a i) ∈ Set.range ψ} := by
  rw [AlgHom.range_comp_left_of_injective ψ hψ]
  ext x
  constructor
  · exact fun hx i ↦ hx (a i)
  · intro hx b
    have hle : Algebra.adjoin k (Set.range a) ≤ ψ.range.comap x :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hx i)
    exact hle (ha ▸ Algebra.mem_top)
end Ranges
theorem AlgHom.range_comp_right_of_surjective {k A B R : Type*}
    [CommSemiring k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring R] [Algebra k R] (φ : B →ₐ[k] A) (hφ : Function.Surjective φ) :
    Set.range (fun x : A →ₐ[k] R ↦ x.comp φ) =
      {x | ∀ b ∈ RingHom.ker φ, x b = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ b hb
    simp only [AlgHom.comp_apply, RingHom.mem_ker.mp hb, map_zero]
  · intro hx
    let g : {g : B →+* R // RingHom.ker φ ≤ RingHom.ker g} := ⟨x.toRingHom, hx⟩
    let y := φ.toRingHom.liftOfSurjective hφ g
    have hy (b : B) : y (φ b) = x b :=
      RingHom.liftOfSurjective_comp_apply φ.toRingHom hφ g b
    refine ⟨{ y with commutes' := ?_ }, AlgHom.ext hy⟩
    intro c
    exact (congrArg y (φ.commutes c)).symm.trans ((hy _).trans (x.commutes c))
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
section
section
open IntermediateField Polynomial
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
noncomputable def degree (φ : Isogeny W₁ W₂) : ℕ :=
  Module.finrank φ.fieldPullback.fieldRange W₁.FunctionField
theorem degree_def (φ : Isogeny W₁ W₂) :
    φ.degree = Module.finrank φ.fieldPullback.fieldRange W₁.FunctionField := (rfl)
open scoped RatFunc in
instance finiteDimensional (φ : Isogeny W₁ W₂) :
    FiniteDimensional φ.fieldPullback.fieldRange W₁.FunctionField := by
  set t := φ.pullback (algebraMap F[X] W₂.CoordinateRing X) with ht_def
  have hle : F⟮t⟯ ≤ φ.fieldPullback.fieldRange :=
    adjoin_simple_le_iff.2
      ⟨algebraMap W₂.CoordinateRing W₂.FunctionField (algebraMap F[X] W₂.CoordinateRing X), by
        simp [ht_def]⟩
  have : FiniteDimensional F⟮t⟯ W₁.FunctionField :=
    FunctionField.finiteDimensional_of_adjoin_transcendental φ.transcendental_pullback_X
  let _ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F⟮t⟯ φ.fieldPullback.fieldRange W₁.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      rw [RingHom.algebraMap_toAlgebra]
      exact (IntermediateField.coe_inclusion hle z).symm
  exact Module.Finite.of_restrictScalars_finite F⟮t⟯ _ _
theorem degree_eq_finrank (φ : Isogeny W₁ W₂) [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    φ.degree = Module.finrank W₂.FunctionField W₁.FunctionField :=
  φ.degree_def.trans (φ.fieldPullback.finrank_fieldRange h)
theorem degree_pos (φ : Isogeny W₁ W₂) : 0 < φ.degree := by
  rw [degree_def]
  exact Module.finrank_pos
theorem finiteDimensional_functionField (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    FiniteDimensional W₂.FunctionField W₁.FunctionField :=
  FiniteDimensional.of_finrank_pos (φ.degree_eq_finrank h ▸ φ.degree_pos)
@[simp]
theorem degree_ne_zero (φ : Isogeny W₁ W₂) : φ.degree ≠ 0 :=
  φ.degree_pos.ne'
instance (φ : Isogeny W₁ W₂) : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
theorem degree_eq_one_iff (φ : Isogeny W₁ W₂) :
    φ.degree = 1 ↔ Function.Surjective φ.fieldPullback := by
  rw [degree_def, IntermediateField.finrank_eq_one_iff_eq_top, AlgHom.fieldRange_eq_top]
@[simp]
theorem degree_id (W : WeierstrassCurve.Affine F) : (id W).degree = 1 :=
  (degree_eq_one_iff _).2 <| by rw [id_fieldPullback]; exact Function.surjective_id
@[simp]
theorem degree_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).degree = ψ.degree * φ.degree := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := ψ.fieldPullback.toRingHom.toAlgebra
  let _ := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
  have htower : IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
    isScalarTower_fieldPullback ψ φ
  have hφ : ∀ z, algebraMap _ _ z = φ.fieldPullback z :=
    φ.fieldPullback.algebraMap_toAlgebra_apply
  have hψ : ∀ z, algebraMap _ _ z = ψ.fieldPullback z :=
    ψ.fieldPullback.algebraMap_toAlgebra_apply
  have hc : ∀ z, algebraMap _ _ z = (ψ.comp φ).fieldPullback z :=
    (ψ.comp φ).fieldPullback.algebraMap_toAlgebra_apply
  rw [φ.degree_eq_finrank hφ, ψ.degree_eq_finrank hψ, (ψ.comp φ).degree_eq_finrank hc]
  exact (Module.finrank_mul_finrank W₃.FunctionField W₂.FunctionField W₁.FunctionField).symm
@[simp]
theorem finrank_map_ratFuncRange_fieldPullback (φ : Isogeny W₁ W₂) :
    Module.finrank ((WeierstrassCurve.Affine.ratFuncRange W₂).map φ.fieldPullback)
      W₁.FunctionField = 2 * φ.degree :=
  (WeierstrassCurve.Affine.finrank_map_ratFuncRange W₂ φ.fieldPullback).trans
    (congrArg (2 * ·) (φ.degree_def).symm)
theorem degree_eq_one_of_comp_eq_id {ψ : Isogeny W₂ W₁} {φ : Isogeny W₁ W₂}
    (h : ψ.comp φ = id W₁) : ψ.degree = 1 ∧ φ.degree = 1 := by
  have hmul : ψ.degree * φ.degree = 1 := by rw [← degree_comp, h, degree_id]
  exact ⟨Nat.eq_one_of_mul_eq_one_right hmul, Nat.eq_one_of_mul_eq_one_left hmul⟩
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
section
section
section
namespace TauCeti.Isogeny
end TauCeti.Isogeny
open TauCeti TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
def NonUnitalAlgHom.MapsInfinityOfMapOne
    (p : W₂.CoordinateRing →ₙₐ[F] W₁.FunctionField) : Prop :=
  ∀ h : p 1 = 1,
    CoordinatePullback.MapsInfinity (AlgHom.ofLinearMap ⟨⟨p, map_add p⟩, map_smul p⟩ h (map_mul p))
@[simp]
theorem NonUnitalAlgHom.mapsInfinityOfMapOne_iff
    {p : W₂.CoordinateRing →ₙₐ[F] W₁.FunctionField} :
    p.MapsInfinityOfMapOne ↔ ∀ h : p 1 = 1,
      CoordinatePullback.MapsInfinity
        (AlgHom.ofLinearMap ⟨⟨p, map_add p⟩, map_smul p⟩ h (map_mul p)) :=
  (Iff.rfl)
structure TauCeti.Isogeny.Hom (W₁ W₂ : WeierstrassCurve.Affine F) where
  toNonUnitalAlgHom : W₂.CoordinateRing →ₙₐ[F] W₁.FunctionField
  mapsInfinity_of_map_one : toNonUnitalAlgHom.MapsInfinityOfMapOne
namespace TauCeti.Isogeny.Hom
theorem ext {U V : WeierstrassCurve.Affine F} {a b : Hom U V}
    (h : a.toNonUnitalAlgHom = b.toNonUnitalAlgHom) : a = b := by
  cases a with
  | mk x hx =>
    cases b with
    | mk y hy =>
      change x = y at h
      subst y
      rfl
noncomputable instance : Zero (Hom W₁ W₂) where
  zero := ⟨0, by simp [NonUnitalAlgHom.MapsInfinityOfMapOne]⟩
@[simp]
theorem toNonUnitalAlgHom_zero : (0 : Hom W₁ W₂).toNonUnitalAlgHom = 0 := (rfl)
noncomputable def ofIsogeny (φ : Isogeny W₁ W₂) : Hom W₁ W₂ where
  toNonUnitalAlgHom := (φ.pullback : W₂.CoordinateRing →ₙₐ[F] W₁.FunctionField)
  mapsInfinity_of_map_one _ := φ.mapsInfinity
@[simp]
theorem ofIsogeny_apply (φ : Isogeny W₁ W₂) (x : W₂.CoordinateRing) :
    (ofIsogeny φ).toNonUnitalAlgHom x = φ.pullback x :=
  (rfl)
theorem toNonUnitalAlgHom_ofIsogeny (φ : Isogeny W₁ W₂) :
    (ofIsogeny φ).toNonUnitalAlgHom = (φ.pullback : W₂.CoordinateRing →ₙₐ[F] W₁.FunctionField) :=
  (rfl)
theorem ofIsogeny_injective : Function.Injective (ofIsogeny (W₁ := W₁) (W₂ := W₂)) :=
  fun _ _ h => Isogeny.ext (AlgHom.ext fun x => congrArg (fun g => g.toNonUnitalAlgHom x) h)
@[simp]
theorem ofIsogeny_ne_zero (φ : Isogeny W₁ W₂) : ofIsogeny φ ≠ 0 := fun h => by
  simpa using congrArg (fun g : Hom W₁ W₂ => g.toNonUnitalAlgHom 1) h
noncomputable def toIsogeny {h : Hom W₁ W₂} (hz : h ≠ 0) : Isogeny W₁ W₂ :=
  ⟨_, h.mapsInfinity_of_map_one (MulHomClass.map_one_of_exists_apply_ne_zero (not_forall.mp
    fun hall => hz (Hom.ext (NonUnitalAlgHom.ext fun x => by simp [hall]))))⟩
@[simp]
theorem toIsogeny_pullback_apply {h : Hom W₁ W₂} (hz : h ≠ 0) (x : W₂.CoordinateRing) :
    (toIsogeny hz).pullback x = h.toNonUnitalAlgHom x :=
  (rfl)
@[simp]
theorem ofIsogeny_toIsogeny {h : Hom W₁ W₂} (hz : h ≠ 0) : ofIsogeny (toIsogeny hz) = h :=
  Hom.ext (NonUnitalAlgHom.ext fun x =>
    (ofIsogeny_apply _ x).trans (toIsogeny_pullback_apply hz x))
@[simp]
theorem toIsogeny_ofIsogeny (φ : Isogeny W₁ W₂) :
    toIsogeny (ofIsogeny_ne_zero φ) = φ :=
  ofIsogeny_injective (ofIsogeny_toIsogeny _)
theorem eq_zero_or_exists_ofIsogeny (h : Hom W₁ W₂) :
    h = 0 ∨ ∃ φ : Isogeny W₁ W₂, h = ofIsogeny φ :=
  (em _).imp_right fun hz => ⟨toIsogeny hz, (ofIsogeny_toIsogeny hz).symm⟩
noncomputable def degree (h : Hom W₁ W₂) : ℕ := by
  classical exact if hz : h = 0 then 0 else (toIsogeny hz).degree
@[simp]
theorem degree_zero : (0 : Hom W₁ W₂).degree = 0 := by
  classical simp [degree]
@[simp]
theorem degree_ofIsogeny (φ : Isogeny W₁ W₂) : (ofIsogeny φ).degree = φ.degree := by
  simp [degree]
@[simp]
theorem degree_eq_zero_iff (h : Hom W₁ W₂) : h.degree = 0 ↔ h = 0 := by
  refine ⟨fun hd => ?_, fun hz => hz ▸ degree_zero⟩
  rcases h.eq_zero_or_exists_ofIsogeny with hz | ⟨φ, hφ⟩
  · exact hz
  · rw [hφ, degree_ofIsogeny] at hd
    exact absurd hd φ.degree_ne_zero
variable {W₃ : WeierstrassCurve.Affine F}
noncomputable def comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) : Hom W₁ W₃ := by
  classical
  exact if hg : g = 0 then 0 else if hf : f = 0 then 0 else
    ofIsogeny ((toIsogeny hg).comp (toIsogeny hf))
@[simp]
theorem zero_comp (f : Hom W₁ W₂) : (0 : Hom W₂ W₃).comp f = 0 := by
  simp [comp]
@[simp]
theorem comp_zero (g : Hom W₂ W₃) : g.comp (0 : Hom W₁ W₂) = 0 := by
  simp [comp]
@[simp]
theorem ofIsogeny_comp_ofIsogeny (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ofIsogeny ψ).comp (ofIsogeny φ) = ofIsogeny (ψ.comp φ) := by
  classical
  rw [comp]
  split
  · exact absurd ‹ofIsogeny ψ = 0› (ofIsogeny_ne_zero ψ)
  · split
    · exact absurd ‹ofIsogeny φ = 0› (ofIsogeny_ne_zero φ)
    · rw [toIsogeny_ofIsogeny, toIsogeny_ofIsogeny]
@[simp]
theorem comp_eq_zero_iff {g : Hom W₂ W₃} {f : Hom W₁ W₂} :
    g.comp f = 0 ↔ g = 0 ∨ f = 0 := by
  refine ⟨fun hc => ?_, ?_⟩
  swap
  · rintro (rfl | rfl)
    · exact zero_comp f
    · exact comp_zero g
  by_contra! hn
  obtain ⟨ψ, rfl⟩ := g.eq_zero_or_exists_ofIsogeny.resolve_left hn.1
  obtain ⟨φ, rfl⟩ := f.eq_zero_or_exists_ofIsogeny.resolve_left hn.2
  exact ofIsogeny_ne_zero _ (ofIsogeny_comp_ofIsogeny ψ φ ▸ hc)
@[simp]
theorem degree_comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).degree = g.degree * f.degree := by
  rcases g.eq_zero_or_exists_ofIsogeny with rfl | ⟨ψ, rfl⟩
  · rw [zero_comp, degree_zero, degree_zero, zero_mul]
  · rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
    · rw [comp_zero, degree_zero, degree_zero, mul_zero]
    · rw [ofIsogeny_comp_ofIsogeny, degree_ofIsogeny, degree_ofIsogeny, degree_ofIsogeny,
        Isogeny.degree_comp]
@[simp]
theorem comp_assoc {W₄ : WeierstrassCurve.Affine F} (h : Hom W₃ W₄) (g : Hom W₂ W₃)
    (f : Hom W₁ W₂) : (h.comp g).comp f = h.comp (g.comp f) := by
  rcases h.eq_zero_or_exists_ofIsogeny with rfl | ⟨χ, rfl⟩
  · simp
  · rcases g.eq_zero_or_exists_ofIsogeny with rfl | ⟨ψ, rfl⟩
    · simp
    · rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
      · simp
      · simp [Isogeny.comp_assoc]
noncomputable def id (W : WeierstrassCurve.Affine F) : Hom W W :=
  ofIsogeny (Isogeny.id W)
theorem id_def (W : WeierstrassCurve.Affine F) :
    id W = ofIsogeny (Isogeny.id W) := (rfl)
@[simp]
theorem id_comp (f : Hom W₁ W₂) : (id W₂).comp f = f := by
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · rw [comp_zero]
  · rw [id, ofIsogeny_comp_ofIsogeny, Isogeny.id_comp]
@[simp]
theorem comp_id (f : Hom W₁ W₂) : f.comp (id W₁) = f := by
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · rw [zero_comp]
  · rw [id, ofIsogeny_comp_ofIsogeny, Isogeny.comp_id]
@[simp]
theorem degree_id (W : WeierstrassCurve.Affine F) : (id W).degree = 1 := by
  rw [id, degree_ofIsogeny, Isogeny.degree_id]
noncomputable instance : MonoidWithZero (Hom W₁ W₁) where
  mul g f := g.comp f
  one := id W₁
  mul_assoc h g f := comp_assoc h g f
  one_mul := id_comp
  mul_one := comp_id
  zero_mul := zero_comp
  mul_zero := comp_zero
instance : NoZeroDivisors (Hom W₁ W₁) where
  eq_zero_or_eq_zero_of_mul_eq_zero := comp_eq_zero_iff.mp
@[simp]
theorem mul_def (g f : Hom W₁ W₁) : g * f = g.comp f := (rfl)
@[simp]
theorem one_def : (1 : Hom W₁ W₁) = id W₁ := (rfl)
instance instNontrivialEnd : Nontrivial (Hom W₁ W₁) :=
  ⟨⟨0, id W₁, fun h => zero_ne_one (α := ℕ) (by rw [← degree_zero (W₁ := W₁) (W₂ := W₁), h,
    degree_id])⟩⟩
end TauCeti.Isogeny.Hom
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.TautologicalPoint
section
section
open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace TauCeti
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
namespace CoordinatePullback
variable [W₂.IsElliptic]
noncomputable def tautologicalPoint (p : CoordinatePullback W₁ W₂) :
    (W₂⁄W₁.FunctionField).toAffine.Point :=
  Point.mk (CoordinateRing.equation_of_algHom p)
theorem tautologicalPoint_ne_zero (p : CoordinatePullback W₁ W₂) : p.tautologicalPoint ≠ 0 :=
  Point.some_ne_zero _
@[simp]
theorem xCoord_tautologicalPoint (p : CoordinatePullback W₁ W₂) :
    Point.xCoord p.tautologicalPoint = p (AdjoinRoot.of W₂.polynomial X) :=
  Point.xCoord_some _
@[simp]
theorem yCoord_tautologicalPoint (p : CoordinatePullback W₁ W₂) :
    Point.yCoord p.tautologicalPoint = p (AdjoinRoot.root W₂.polynomial) :=
  Point.yCoord_some _
theorem evalAlgHom_tautologicalPoint (p : CoordinatePullback W₁ W₂) :
    CoordinateRing.evalAlgHom (Point.nonsingular_coords (tautologicalPoint_ne_zero p)).left = p :=
  CoordinateRing.algHom_ext
    (by rw [CoordinateRing.evalAlgHom_of_X, xCoord_tautologicalPoint])
    (by rw [CoordinateRing.evalAlgHom_root, yCoord_tautologicalPoint])
theorem tautologicalPoint_injective :
    Function.Injective (tautologicalPoint (W₁ := W₁) (W₂ := W₂)) := fun p q h =>
  CoordinateRing.algHom_ext
    (by rw [← xCoord_tautologicalPoint, h, xCoord_tautologicalPoint])
    (by rw [← yCoord_tautologicalPoint, h, yCoord_tautologicalPoint])
@[simp]
theorem tautologicalPoint_id (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    (CoordinatePullback.id W).tautologicalPoint = W.genericPoint := by
  rw [tautologicalPoint, genericPoint_eq_some]
  congr 1
@[simp]
theorem tautologicalPoint_comp {W₀ : WeierstrassCurve.Affine F} (p : CoordinatePullback W₁ W₂)
    (σ : W₁.FunctionField →ₐ[F] W₀.FunctionField) :
    tautologicalPoint (σ.comp p) = Point.map σ p.tautologicalPoint :=
  by
  rw [← Point.some_coords (tautologicalPoint_ne_zero p), Point.map_some,
    ← Point.some_coords (tautologicalPoint_ne_zero (σ.comp p))]
  simp only [xCoord_tautologicalPoint, yCoord_tautologicalPoint, AlgHom.comp_apply]
theorem map_tautologicalPoint_eq_of_apply_eq {Ω : Type*} [Field Ω] [Algebra F Ω] [DecidableEq Ω]
    (p : CoordinatePullback W₁ W₂) (σ τ : W₁.FunctionField →ₐ[F] Ω)
    (hx : σ (p (AdjoinRoot.of W₂.polynomial X)) = τ (p (AdjoinRoot.of W₂.polynomial X)))
    (hy : σ (p (AdjoinRoot.root W₂.polynomial)) = τ (p (AdjoinRoot.root W₂.polynomial))) :
    Point.map σ p.tautologicalPoint = Point.map τ p.tautologicalPoint := by
  rw [← Point.some_coords (tautologicalPoint_ne_zero p), Point.map_some, Point.map_some,
    Point.some.injEq]
  simp only [xCoord_tautologicalPoint, yCoord_tautologicalPoint]
  exact ⟨hx, hy⟩
end CoordinatePullback
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
section
section
open WeierstrassCurve.Affine.CoordinateRing
namespace TauCeti
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
namespace Isogeny
noncomputable def negPullback : CoordinatePullback W W :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    ((conj W).toAlgHom.restrictScalars F)
@[simp]
theorem negPullback_apply (x : W.CoordinateRing) :
    negPullback W x = algebraMap W.CoordinateRing W.FunctionField (conj W x) :=
  (rfl)
theorem mapsInfinity_negPullback : (negPullback W).MapsInfinity :=
  CoordinatePullback.mapsInfinity_of_pow (negPullback W) Nat.one_pos fun z =>
    ⟨conj W z, by rw [negPullback_apply, conj_conj, pow_one]⟩
noncomputable def negIsogeny : Isogeny W W where
  pullback := negPullback W
  mapsInfinity := mapsInfinity_negPullback W
@[simp]
theorem negIsogeny_pullback : (negIsogeny W).pullback = negPullback W := (rfl)
@[simp]
theorem negIsogeny_comp_negIsogeny : (negIsogeny W).comp (negIsogeny W) = id W := by
  refine Isogeny.ext (AlgHom.ext fun x => ?_)
  simp [comp_pullback, fieldPullback_algebraMap, id_pullback]
@[simp]
theorem degree_negIsogeny : (negIsogeny W).degree = 1 :=
  (degree_eq_one_of_comp_eq_id (negIsogeny_comp_negIsogeny W)).1
@[simp]
theorem fieldPullback_negIsogeny_genericX :
    (negIsogeny W).fieldPullback (genericX W) = genericX W := by
  conv_lhs => rw [genericX_def, fieldPullback_algebraMap, negIsogeny_pullback, negPullback_apply,
    AdjoinRoot.mk_C, conj_mk_C]
  rw [genericX_def, AdjoinRoot.mk_C]
@[simp]
theorem fieldPullback_negIsogeny_genericY :
    (negIsogeny W).fieldPullback (genericY W) =
      (W⁄W.FunctionField).toAffine.negY (genericX W) (genericY W) := by
  conv_lhs => rw [genericY_def, fieldPullback_algebraMap, negIsogeny_pullback, negPullback_apply,
    AdjoinRoot.mk_X, conj_mk_Y]
  rw [← evalEval_genericX_genericY, ← map_negPolynomial, evalEval_negPolynomial]
  simp only [WeierstrassCurve.baseChange]
@[simp]
theorem tautologicalPoint_negPullback [W.IsElliptic] :
    (negPullback W).tautologicalPoint = -W.genericPoint := by
  have hg : W.genericPoint ≠ 0 := by
    rw [genericPoint_eq_some]; exact Point.some_ne_zero _
  refine Point.eq_of_coords (CoordinatePullback.tautologicalPoint_ne_zero _)
    (neg_ne_zero.mpr hg) ?_ ?_
  · rw [CoordinatePullback.xCoord_tautologicalPoint, Point.xCoord_neg, xCoord_genericPoint,
      negPullback_apply, conj_mk_C, genericX_def, AdjoinRoot.mk_C]
  · rw [CoordinatePullback.yCoord_tautologicalPoint, Point.yCoord_neg hg,
      xCoord_genericPoint, yCoord_genericPoint,
      negPullback_apply, conj_mk_Y, ← evalEval_genericX_genericY,
      ← map_negPolynomial, evalEval_negPolynomial]
    simp only [WeierstrassCurve.baseChange]
namespace Hom
variable {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
noncomputable instance instNeg : Neg (Hom W₁ W₂) :=
  ⟨fun f => (ofIsogeny (negIsogeny W₂)).comp f⟩
theorem neg_def (f : Hom W₁ W₂) : -f = (ofIsogeny (negIsogeny W₂)).comp f := (rfl)
@[simp]
theorem neg_zero : -(0 : Hom W₁ W₂) = 0 := by
  rw [neg_def, comp_zero]
@[simp]
theorem neg_ofIsogeny (φ : Isogeny W₁ W₂) :
    -(ofIsogeny φ) = ofIsogeny ((negIsogeny W₂).comp φ) := by
  rw [neg_def, ofIsogeny_comp_ofIsogeny]
noncomputable instance : InvolutiveNeg (Hom W₁ W₂) where
  neg_neg f := by
    rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
    · rw [neg_zero, neg_zero]
    · rw [neg_ofIsogeny, neg_ofIsogeny, ← Isogeny.comp_assoc, negIsogeny_comp_negIsogeny,
        Isogeny.id_comp]
@[simp]
theorem neg_comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) : (-g).comp f = -(g.comp f) := by
  rw [neg_def, neg_def, comp_assoc]
@[simp]
theorem degree_neg (f : Hom W₁ W₂) : (-f).degree = f.degree := by
  rw [neg_def, degree_comp, degree_ofIsogeny, degree_negIsogeny, one_mul]
@[simp]
theorem ofIsogeny_negIsogeny : ofIsogeny (negIsogeny W) = -1 := by
  rw [neg_def, one_def, comp_id]
end Hom
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.BaseChange
section
section
open Polynomial
namespace WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K]
theorem isEquiv_comap_infinityPlace_map (W : Affine F) (f : F →+* K) :
    ((infinityPlace (W.map f)).comap (FunctionField.map W f)).IsEquiv
      (infinityPlace W) := by
  let v := (infinityPlace (W.map f)).comap (FunctionField.map W f)
  have : v.IsTrivialOn F := {
    eq_one a ha := by
      change infinityPlace (W.map f)
          (FunctionField.map W f (algebraMap F W.FunctionField a)) = 1
      rw [FunctionField.map_algebraMap]
      exact Valuation.IsTrivialOn.eq_one (v := infinityPlace (W.map f)) (f a)
        (by simpa only [map_zero] using f.injective.ne ha) }
  apply isEquiv_infinityPlace_of_one_lt (v := v)
  change 1 < infinityPlace (W.map f)
    (FunctionField.map W f (algebraMap F[X] W.FunctionField Polynomial.X))
  rw [FunctionField.map_algebraMap_X]
  exact one_lt_infinityPlace_X (W.map f)
end WeierstrassCurve.Affine
end
end
