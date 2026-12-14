import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitHermiteCount.RootSetUnion

/-
SPDX-License-Identifier: Apache-2.0
Based on The Tau Ceti contributors. Adapted to Mathlib minimal polynomials and Mahler measure.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Height/Counting.lean
-/

namespace Goldbach.TauCeti

open Polynomial

theorem minpoly_norm_coeff_le_of_house_le_two {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) (hhouse : NumberField.house x ≤ 2) (i : ℕ) :
    |((minpoly ℤ x).coeff i : ℝ)| ≤ (4 : ℝ) ^ (minpoly ℚ x).natDegree := by
  let p := minpoly ℤ x
  let q := p.map (algebraMap ℤ ℂ)
  have hmon : q.Monic := (minpoly.monic hx).map _
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hmap : (minpoly ℚ x).map (algebraMap ℚ ℂ) = q := by
    rw [hmin, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have hdeg : q.natDegree = (minpoly ℚ x).natDegree := by
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hroot (z : ℂ) (hz : z ∈ q.roots) : ‖z‖ ≤ 2 := by
    have hmem : z ∈ (minpoly ℚ x).rootSet ℂ := by
      simpa only [Polynomial.rootSet_def, Polynomial.aroots_def, Finset.mem_coe,
        Multiset.mem_toFinset, hmap] using hz
    obtain ⟨φ, rfl⟩ := (NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x).symm.subset hmem
    exact (NumberField.norm_embedding_le_house x φ).trans hhouse
  have hmahler : q.mahlerMeasure ≤ (2 : ℝ) ^ q.natDegree := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmon.leadingCoeff, norm_one, one_mul]
    have hprod : (q.roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod ≤
        (2 : ℝ) ^ q.roots.card := by
      have bound := Multiset.prod_map_le_prod_map₀ (s := q.roots)
        (fun z : ℂ => max (1 : ℝ) ‖z‖) (fun _ => (2 : ℝ))
        (fun z _ => zero_le_one.trans (le_max_left 1 ‖z‖))
        (fun z hz => max_le (by norm_num : (1 : ℝ) ≤ 2) (hroot z hz))
      simpa only [Multiset.map_const', Multiset.prod_replicate] using bound
    exact hprod.trans (pow_le_pow_right₀ (by norm_num) (Polynomial.card_roots' q))
  have hchoose : (q.natDegree.choose i : ℝ) ≤ (2 : ℝ) ^ q.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow q.natDegree i
  calc
    |((minpoly ℤ x).coeff i : ℝ)| = ‖q.coeff i‖ := by
      simp [q, p, Polynomial.coeff_map, Complex.norm_intCast]
    _ ≤ (q.natDegree.choose i : ℝ) * q.mahlerMeasure :=
      Polynomial.norm_coeff_le_choose_mul_mahlerMeasure i q
    _ ≤ (2 : ℝ) ^ q.natDegree * (2 : ℝ) ^ q.natDegree :=
      mul_le_mul hchoose hmahler (Polynomial.mahlerMeasure_nonneg _) (by positivity)
    _ = (4 : ℝ) ^ (minpoly ℚ x).natDegree := by rw [← mul_pow, hdeg]; norm_num

theorem exact_degree_count (K : Type*) [Field K] [NumberField K] (k : ℕ) :
    {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree = k ∧ NumberField.house x ≤ 2}.Finite ∧
    {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree = k ∧ NumberField.house x ≤ 2}.ncard ≤
      k * (2 * 4 ^ k + 1) ^ k := by
  classical
  let N : ℕ := 4 ^ k
  let s : Fin (k + 1) → Finset ℤ := Fin.lastCases {1} fun _ => Finset.Icc (-(N : ℤ)) N
  have hsub : {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree = k ∧ NumberField.house x ≤ 2} ⊆
      ⋃ (p : ℤ[X]) (_ : p.natDegree ≤ k ∧ ∀ i : Fin (k + 1), p.coeff i ∈ s i),
        (((p.map (Int.castRingHom K)).roots.toFinset : Finset K) : Set K) := by
    rintro x ⟨hx, hxk, hhouse⟩
    have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
    have hint : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    have hdeg : (minpoly ℤ x).natDegree = k := by
      rw [hmin, Polynomial.natDegree_map_eq_of_injective hint] at hxk
      exact hxk
    have hroot := Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hx, minpoly.aeval ℤ x⟩
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, algebraMap_int_eq] at hroot
    refine Set.mem_iUnion₂.2 ⟨minpoly ℤ x, ⟨hdeg.le, Fin.lastCases ?_ fun i => ?_⟩, hroot⟩
    · dsimp only [s]
      rw [Fin.lastCases_last, Fin.val_last, ← hdeg, coeff_natDegree, (minpoly.monic hx).leadingCoeff]
      exact Finset.mem_singleton_self 1
    · have h := minpoly_norm_coeff_le_of_house_le_two hx hhouse i
      rw [hxk] at h
      have hc : |(minpoly ℤ x).coeff i| ≤ (N : ℤ) := by
        exact_mod_cast h
      dsimp only [s]
      rw [Fin.lastCases_castSucc, Fin.val_castSucc, Finset.mem_Icc, ← abs_le]
      exact hc
  have hfin := TauCeti.Polynomial.finite_biUnion_roots_natDegree_le_coeff_mem_pi (Int.castRingHom K) k
    fun i => (s i).finite_toSet
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans <|
    (TauCeti.Polynomial.ncard_biUnion_roots_natDegree_le_coeff_mem_pi_le _ k s).trans_eq ?_⟩
  have hN : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  have hstep (i : Fin k) : (s i.castSucc).card = 2 * N + 1 := by
    simpa only [s, Fin.lastCases_castSucc] using hN
  have hlast : (s (Fin.last k)).card = 1 := by
    simp only [s, Fin.lastCases_last, Finset.card_singleton]
  rw [Fin.prod_univ_castSucc, hlast]
  simp only [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one, N,
    Nat.mul_comm]

theorem bounded_house_count (K : Type*) [Field K] [NumberField K] (d : ℕ) :
    {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ NumberField.house x ≤ 2}.Finite ∧
    {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ NumberField.house x ≤ 2}.ncard ≤
      ∑ k ∈ Finset.range (d + 1), k * (2 * 4 ^ k + 1) ^ k := by
  have hk := exact_degree_count K
  have hsub : {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ NumberField.house x ≤ 2} ⊆
      ⋃ k ∈ Finset.range (d + 1),
        {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree = k ∧ NumberField.house x ≤ 2} := by
    rintro x ⟨hx, hd, hhouse⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le hd, hx, rfl, hhouse⟩
  have hfin := (Finset.range (d + 1)).finite_toSet.biUnion fun k _ => (hk k).1
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  exact (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun k _ => (hk k).2)

end Goldbach.TauCeti
