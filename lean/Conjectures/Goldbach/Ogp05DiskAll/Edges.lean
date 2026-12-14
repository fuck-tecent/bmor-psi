import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Padding
import Conjectures.Goldbach.Ogp00ElliottAll.Trace12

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

section MBoundsIntegerEdges

open Finset

noncomputable def directedIntegerEdge (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h d q : G) (n m : G) : ℝ := by
  classical
  exact if q ∈ Q ∧ m = n + (h * q * d : G) ∧ eligible q ∧ (q : G) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra m
    then L * u q * center n / (g n * g m) else 0

noncomputable def integerEdgeMatrix {ι : Type*} [Fintype ι]
    (site : ι → G) (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h d : G) (i j : ι) : ℝ :=
  ∑ q ∈ Q, (directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) +
    directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i))

lemma integerEdgeMatrix_symmetric {ι : Type*} [Fintype ι]
    (site : ι → G) (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h d : G) (i j : ι) :
    integerEdgeMatrix site Q u eligible g center L K extra h d i j =
      integerEdgeMatrix site Q u eligible g center L K extra h d j i := by
  simp only [integerEdgeMatrix, add_comm]

lemma sum_indicator_site_le {ι : Type*} [Fintype ι]
    (site : ι → G) (hinj : Function.Injective site) (n : G)
    (C : ℝ) (hC : 0 ≤ C) : (∑ i, if site i = n then C else 0) ≤ C := by
  classical
  by_cases hex : ∃ i, site i = n
  · obtain ⟨i, hi⟩ := hex
    have heq (j : ι) : site j = n ↔ j = i := by
      constructor
      · intro hj
        exact hinj (hj.trans hi.symm)
      · rintro rfl
        exact hi
    simp [heq]
  · have hn (i : ι) : site i ≠ n := fun hi => hex ⟨i, hi⟩
    simpa [hn] using hC

lemma padding_dvd_along_edge (h q d : G) (n m : G)
    (hm : m = n + (h * q * d : G)) : (q : G) ∣ m ↔ (q : G) ∣ n := by
  rw [hm]
  apply dvd_add_left
  norm_cast
  exact dvd_mul_of_dvd_left (dvd_mul_left q h) d

lemma centeredTuple_padding_periodic (P : Finset G) (h d : G)
    (hd : ∀ p ∈ P, p ∣ d) (q : G) (n : G) :
    centeredTuple P (n + (h * q * d : G)) = centeredTuple P n := by
  apply centeredTuple_add
  intro p hp
  exact_mod_cast dvd_mul_of_dvd_right (hd p hp) (h * q)

lemma centeredTuple_abs_le_one (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (n : G) :
    |centeredTuple P n| ≤ 1 := by
  rw [centeredTuple_abs]
  apply prod_le_one₀
  · intro p _
    exact centerMagnitude_nonneg _ _
  · intro p hp
    have hp1 : (1 : ℝ) ≤ gnorm p := by exact_mod_cast (hP p hp).one_lt.le
    apply centerMagnitude_le_one
    · positivity
    · exact (inv_le_one₀ (by positivity)).mpr hp1

end MBoundsIntegerEdges
section MBoundsIntegerEdgeRows

open Finset

variable (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
  (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)

lemma directedIntegerEdge_forward_bound
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (q : G) (hq : q ∈ Q) (n m : G) :
    |directedIntegerEdge Q u eligible g center L K extra h d q n m| * g m / g n ≤
      if m = n + (h * q * d : G) then
        |center n| * retainedPaddingAtom Q u eligible g L K extra n q else 0 := by
  classical
  unfold directedIntegerEdge
  by_cases he : q ∈ Q ∧ m = n + (h * q * d : G) ∧ eligible q ∧ (q : G) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧ integerEdgeKeep Q u eligible g L K extra m
  · rw [ite_eq_left he]
    have hkeep : eligible q ∧ (q : G) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2.1⟩
    rw [ite_eq_left he.2.1, retainedPaddingAtom, ite_eq_left hkeep]
    simp only [abs_div, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hu q hq),
      abs_of_pos (hg n), abs_of_pos (hg m)]
    apply le_of_eq
    field_simp [(hg n).ne', (hg m).ne']
  · rw [ite_eq_right he, abs_zero, zero_mul, zero_div]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (retainedPaddingAtom_nonneg Q u eligible g L K extra n q hL (hu q hq))
    · exact le_rfl

lemma directedIntegerEdge_backward_bound
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (q : G) (hq : q ∈ Q) (n m : G) :
    |directedIntegerEdge Q u eligible g center L K extra h d q m n| * g m / g n ≤
      if m = n - (h * q * d : G) then
        |center n| * retainedPaddingAtom Q u eligible g L K extra n q else 0 := by
  classical
  unfold directedIntegerEdge
  by_cases he : q ∈ Q ∧ n = m + (h * q * d : G) ∧ eligible q ∧ (q : G) ∣ m ∧
      integerEdgeKeep Q u eligible g L K extra m ∧ integerEdgeKeep Q u eligible g L K extra n
  · rw [ite_eq_left he]
    have hm : m = n - (h * q * d : G) := by linear_combination -he.2.1
    have hdiv : (q : G) ∣ n := (padding_dvd_along_edge h q d m n he.2.1).mpr he.2.2.2.1
    have hkeep : eligible q ∧ (q : G) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.1, hdiv, he.2.2.2.2.2⟩
    have hc : center m = center n := by rw [he.2.1, hperiod q hq m]
    rw [ite_eq_left hm, retainedPaddingAtom, ite_eq_left hkeep, hc]
    simp only [abs_div, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hu q hq),
      abs_of_pos (hg n), abs_of_pos (hg m)]
    apply le_of_eq
    field_simp [(hg n).ne', (hg m).ne']
  · rw [ite_eq_right he, abs_zero, zero_mul, zero_div]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (retainedPaddingAtom_nonneg Q u eligible g L K extra n q hL (hu q hq))
    · exact le_rfl

lemma directedIntegerEdge_forward_row
    {ι : Type*} [Fintype ι] (site : ι → G) (hinj : Function.Injective site)
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (q : G) (hq : q ∈ Q) (i : ι) :
    (∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| *
      g (site j) / g (site i)) ≤
      |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
  apply le_trans (sum_le_sum (fun j _ =>
    directedIntegerEdge_forward_bound Q u eligible g center L K extra h d hL hu hg q hq _ _))
  exact sum_indicator_site_le site hinj _ _ (mul_nonneg (abs_nonneg _)
    (retainedPaddingAtom_nonneg Q u eligible g L K extra _ q hL (hu q hq)))

lemma directedIntegerEdge_backward_row
    {ι : Type*} [Fintype ι] (site : ι → G) (hinj : Function.Injective site)
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (q : G) (hq : q ∈ Q) (i : ι) :
    (∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)| *
      g (site j) / g (site i)) ≤
      |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
  apply le_trans (sum_le_sum (fun j _ =>
    directedIntegerEdge_backward_bound Q u eligible g center L K extra h d hL hu hg hperiod q hq _ _))
  exact sum_indicator_site_le site hinj _ _ (mul_nonneg (abs_nonneg _)
    (retainedPaddingAtom_nonneg Q u eligible g L K extra _ q hL (hu q hq)))

theorem integerEdgeMatrix_weighted_row
    {ι : Type*} [Fintype ι] (site : ι → G) (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (i : ι) :
    ∑ j, |integerEdgeMatrix site Q u eligible g center L K extra h d i j| *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  have habs (j : ι) : |integerEdgeMatrix site Q u eligible g center L K extra h d i j| ≤
      ∑ q ∈ Q, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun q _ => abs_add_le _ _)
  calc
    _ ≤ ∑ j, (∑ q ∈ Q, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|)) *
        g (site j) / g (site i) := by
      apply sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (habs j) (hg _).le) (hg _).le
    _ = ∑ q ∈ Q, ∑ j, (|directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| +
        |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)|) *
        g (site j) / g (site i) := by
      simp only [sum_mul, sum_div]
      rw [sum_comm]
    _ = ∑ q ∈ Q,
        ((∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)| * g (site j) / g (site i)) +
          ∑ j, |directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i)| * g (site j) / g (site i)) := by
      simp only [add_mul, add_div, sum_add_distrib]
    _ ≤ ∑ q ∈ Q, 2 * |center (site i)| * retainedPaddingAtom Q u eligible g L K extra (site i) q := by
      apply sum_le_sum
      intro q hq
      have hf := directedIntegerEdge_forward_row Q u eligible g center L K extra h d site hinj hL.le hu hg q hq i
      have hb := directedIntegerEdge_backward_row Q u eligible g center L K extra h d site hinj hL.le hu hg hperiod q hq i
      exact (add_le_add hf hb).trans_eq (by ring)
    _ = 2 * |center (site i)| * (∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra (site i) q) :=
      (mul_sum ..).symm
    _ ≤ 2 * |center (site i)| * K := mul_le_mul_of_nonneg_left
      (retainedPaddingAtom_sum_le Q u eligible g L K extra _ hL hK) (by positivity)
    _ = _ := by ring

lemma integerEdgeMatrix_center_invariant
    {ι : Type*} [Fintype ι] (site : ι → G)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (i j : ι)
    (hA : integerEdgeMatrix site Q u eligible g center L K extra h d i j ≠ 0) :
    center (site i) = center (site j) := by
  classical
  by_contra hc
  apply hA
  unfold integerEdgeMatrix
  apply sum_eq_zero
  intro q hq
  have hf : directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) = 0 := by
    unfold directedIntegerEdge
    split_ifs with he
    · exact False.elim (hc (by rw [he.2.1, hperiod q hq (site i)]))
    · rfl
  have hb : directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i) = 0 := by
    unfold directedIntegerEdge
    split_ifs with he
    · exact False.elim (hc (by rw [he.2.1, hperiod q hq (site j)]))
    · rfl
  simp only [hf, hb, add_zero]

end MBoundsIntegerEdgeRows

section MBoundsIntegerEdgeOperators

open Finset

variable {ι : Type*} [Fintype ι]

theorem integerEdgeMatrix_localized_square
    (site : ι → G) (hinj : Function.Injective site)
    (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (v : ι → ℂ) :
    (∑ i, ‖∑ j, (integerEdgeMatrix site Q u eligible g center L K extra h d i j : ℂ) * v j‖ ^ 2) ≤
      4 * K ^ 2 * ∑ i, |center (site i)| ^ 2 * ‖v i‖ ^ 2 := by
  have hbound := weighted_matrix_localized_square
    (fun i j => (integerEdgeMatrix site Q u eligible g center L K extra h d i j : ℂ))
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _)
    (fun i j => by rw [integerEdgeMatrix_symmetric site Q u eligible g center L K extra h d i j])
    (fun i j hij => congrArg abs (integerEdgeMatrix_center_invariant Q u eligible g center L K extra h d
      site hperiod i j (fun hz => hij (by simp [hz]))))
    (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      integerEdgeMatrix_weighted_row Q u eligible g center L K extra h d site hinj hL hK hu hg hperiod i) v
  convert hbound using 1
  ring

theorem centeredIntegerEdge_operator_norm_le
    (site : ι → G) (hinj : Function.Injective site)
    (Q P : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hP : ∀ p ∈ P, IsPrimaryPrime p) (hd : ∀ p ∈ P, p ∣ d)
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hT : ∀ v i, T v i = ∑ j,
      (integerEdgeMatrix site Q u eligible g (centeredTuple P) L K extra h d i j : ℂ) * v j) :
    ‖T‖ ≤ 2 * K := by
  have hperiod : ∀ q ∈ Q, ∀ n, centeredTuple P (n + (h * q * d : G)) = centeredTuple P n :=
    fun q _ n => centeredTuple_padding_periodic P h d hd q n
  apply weighted_operator_norm_le T
    (fun i j => (integerEdgeMatrix site Q u eligible g (centeredTuple P) L K extra h d i j : ℂ))
    hT (fun i => g (site i)) (fun i => |centeredTuple P (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _) (fun i => centeredTuple_abs_le_one P hP _)
  · intro i j
    rw [integerEdgeMatrix_symmetric site Q u eligible g (centeredTuple P) L K extra h d i j]
  · intro i j hij
    exact congrArg abs (integerEdgeMatrix_center_invariant Q u eligible g (centeredTuple P) L K extra h d
      site hperiod i j (fun hz => hij (by simp [hz])))
  · intro i
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      integerEdgeMatrix_weighted_row Q u eligible g (centeredTuple P) L K extra h d
        site hinj hL hK hu hg hperiod i

end MBoundsIntegerEdgeOperators

section MBoundsMaskedIntegerEdges

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def maskedIntegerEdgeMatrix
    (site : ι → G) (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (gate : ι → ι → Prop) : ι → ι → ℂ :=
  maskMatrix gate (fun i j => (integerEdgeMatrix site Q u eligible g center L K extra h d i j : ℂ))

lemma maskedIntegerEdgeMatrix_symmetric
    (site : ι → G) (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (gate : ι → ι → Prop) (hgate : ∀ i j, gate i j ↔ gate j i) (i j : ι) :
    maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j =
      star (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate j i) := by
  classical
  simp only [maskedIntegerEdgeMatrix, maskMatrix, hgate i j]
  split_ifs
  · simp only [Complex.star_def, Complex.conj_ofReal]
    rw [integerEdgeMatrix_symmetric site Q u eligible g center L K extra h d i j]
  · simp

lemma maskedIntegerEdgeMatrix_weighted_row
    (site : ι → G) (hinj : Function.Injective site)
    (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (gate : ι → ι → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n) (i : ι) :
    ∑ j, ‖maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j‖ *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  apply maskMatrix_weighted_row gate _ (fun i => g (site i)) (fun i => |center (site i)|)
    (2 * K) (fun i => hg _)
  intro k
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    integerEdgeMatrix_weighted_row Q u eligible g center L K extra h d site hinj hL hK hu hg hperiod k

lemma maskedIntegerEdgeMatrix_level
    (site : ι → G) (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (gate : ι → ι → Prop)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n) (i j : ι)
    (hij : maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j ≠ 0) :
    |center (site i)| = |center (site j)| := by
  apply maskMatrix_level gate _ (fun i => |center (site i)|) _ i j hij
  intro k m hkm
  exact congrArg abs (integerEdgeMatrix_center_invariant Q u eligible g center L K extra h d
    site hperiod k m (fun hz => hkm (by simp [hz])))

theorem maskedIntegerEdgeMatrix_localized_square
    (site : ι → G) (hinj : Function.Injective site)
    (Q : Finset G) (u : G → ℝ) (eligible : G → Prop)
    (g center : G → ℝ) (L K : ℝ) (extra : G → Prop) (h d : G)
    (gate : ι → ι → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n)
    (v : ι → ℂ) :
    (∑ i, ‖∑ j, maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j * v j‖ ^ 2) ≤
      4 * K ^ 2 * ∑ i, |center (site i)| ^ 2 * ‖v i‖ ^ 2 := by
  have hs := weighted_matrix_localized_square
    (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate)
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _)
    (fun i j => by rw [maskedIntegerEdgeMatrix_symmetric site Q u eligible g center L K extra h d gate hgate i j, norm_star])
    (maskedIntegerEdgeMatrix_level site Q u eligible g center L K extra h d gate hperiod)
    (maskedIntegerEdgeMatrix_weighted_row site hinj Q u eligible g center L K extra h d gate hL hK hu hg hperiod) v
  convert hs using 1
  ring

end MBoundsMaskedIntegerEdges

section MBoundsPrimeFamilyWeights

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]

noncomputable def familyCenter (value : (i : α) → P i → G)
    (offset : (i : α) → P i → G) (x : (i : α) → P i) (n : G) : ℝ :=
  ∏ i, ((if (value i (x i) : G) ∣ offset i (x i) + n then 1 else 0) - (gnorm (value i (x i)) : ℝ)⁻¹)

noncomputable def familyTuple (value : (i : α) → P i → G) (x : (i : α) → P i) : G :=
  ∏ i, value i (x i)

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyCenter_abs (value : (i : α) → P i → G)
    (offset : (i : α) → P i → G) (x : (i : α) → P i) (n : G) :
    |familyCenter value offset x n| =
      ∏ i, centerMagnitude (gnorm (value i (x i)) : ℝ)⁻¹ (decide ((value i (x i) : G) ∣ offset i (x i) + n)) := by
  simp [familyCenter, abs_prod, centerMagnitude]

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyCenter_abs_le_one (value : (i : α) → P i → G)
    (hprime : ∀ i p, IsPrimaryPrime (value i p))
    (offset : (i : α) → P i → G) (x : (i : α) → P i) (n : G) :
    |familyCenter value offset x n| ≤ 1 := by
  rw [familyCenter_abs]
  apply prod_le_one₀
  · intro i _
    exact centerMagnitude_nonneg _ _
  · intro i _
    have hp : (1 : ℝ) ≤ gnorm (value i (x i)) := by exact_mod_cast (hprime i (x i)).one_lt.le
    exact centerMagnitude_le_one _ _ (by positivity) ((inv_le_one₀ (by positivity)).mpr hp)

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyCenter_padding_periodic (value : (i : α) → P i → G)
    (offset : (i : α) → P i → G) (x : (i : α) → P i) (h q : G) (n : G) :
    familyCenter value offset x (n + (h * q * familyTuple value x : G)) =
      familyCenter value offset x n := by
  unfold familyCenter
  apply prod_congr rfl
  intro i _
  have hdiv : value i (x i) ∣ h * q * familyTuple value x :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => value i (x i)) (mem_univ i)) (h * q)
  have hdivInt : (value i (x i) : G) ∣ (h * q * familyTuple value x : G) := by exact_mod_cast hdiv
  simp only [← add_assoc, dvd_add_left hdivInt]

theorem familyCenter_square_sum_le (value : (i : α) → P i → G)
    (hprime : ∀ i p, IsPrimaryPrime (value i p))
    (offset : (i : α) → P i → G) (n : G) (W : ℝ)
    (hV : ∀ i, ∑ p, (gnorm (value i p) : ℝ)⁻¹ ≤ 2 * W)
    (hdegree : (∑ i, ∑ p : P i, if (value i p : G) ∣ offset i p + n then (1 : ℝ) else 0) ≤
      6 * W * Fintype.card α) :
    (∑ x : (i : α) → P i, |familyCenter value offset x n| ^ 2) ≤
      (8 * W) ^ Fintype.card α := by
  simp only [familyCenter_abs]
  apply squared_center_products_le (fun i p => (gnorm (value i p) : ℝ)⁻¹)
    (fun i p => decide ((value i p : G) ∣ offset i p + n)) W
  · intro i p
    positivity
  · intro i p
    have hp : (1 : ℝ) ≤ gnorm (value i p) := by exact_mod_cast (hprime i p).one_lt.le
    exact (inv_le_one₀ (by positivity)).mpr hp
  · exact hV
  · simpa using hdegree

omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma familyTuple_primeFactors (value : (i : α) → P i → G)
    (hprime : ∀ i p, IsPrimaryPrime (value i p)) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) :
    (familyTuple value x).primeFactors = univ.image (fun i => value i (x i)) := by
  classical
  have hprod : (∏ p ∈ univ.image (fun i => value i (x i)), p) = familyTuple value x := by
    rw [prod_image]
    · rfl
    · exact fun i _ j _ hij => hinj hij
  rw [← hprod]
  apply gPrimeFactors_prod_of_primaryPrimes
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hprime i (x i)

omit [DecidableEq α] [∀ i, Fintype (P i)] in

lemma familyCenter_zero_eq_centeredTuple (value : (i : α) → P i → G)
    (hprime : ∀ i p, IsPrimaryPrime (value i p)) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) (n : G) :
    familyCenter value (fun _ _ => 0) x n = centeredTuple (familyTuple value x).primeFactors n := by
  classical
  rw [familyTuple_primeFactors value hprime x hinj, centeredTuple, prod_image]
  · simp only [familyCenter, zero_add]
  · exact fun i _ j _ hij => hinj hij

end MBoundsPrimeFamilyWeights

section MBoundsPrimeFamilyGraph

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  {P : α → Type*} [∀ i, Fintype (P i)]

noncomputable def primeFamilyGraphOperator
    (value : (i : α) → P i → G) (offset : (i : α) → P i → G)
    (site : ι → G) (Q : Finset G) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (h : G)
    (gate : G → ι → ι → Prop) (x : (i : α) → P i) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  matrixOperator (maskedIntegerEdgeMatrix site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x)))

omit [DecidableEq α] [∀ i, Fintype (P i)] in
theorem primeFamilyGraphOperator_selfAdjoint
    (value : (i : α) → P i → G) (offset : (i : α) → P i → G)
    (site : ι → G) (Q : Finset G) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (h : G)
    (gate : G → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (x : (i : α) → P i) :
    IsSelfAdjoint (primeFamilyGraphOperator value offset site Q u eligible g L K extra h gate x) := by
  apply matrixOperator_selfAdjoint
  exact maskedIntegerEdgeMatrix_symmetric site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x)) (hgate _)

omit [DecidableEq α] [∀ i, Fintype (P i)] in

theorem primeFamilyGraphOperator_norm_le
    (value : (i : α) → P i → G) (hprime : ∀ i p, IsPrimaryPrime (value i p))
    (offset : (i : α) → P i → G) (site : ι → G) (hinj : Function.Injective site)
    (Q : Finset G) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (h : G)
    (gate : G → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (x : (i : α) → P i) :
    ‖primeFamilyGraphOperator value offset site Q u eligible g L K extra h gate x‖ ≤ 2 * K := by
  let d := familyTuple value x
  let center := familyCenter value offset x
  let A := maskedIntegerEdgeMatrix site Q u (eligible d) g center L K (extra d) h d (gate d)
  have hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : G)) = center n :=
    fun q _ n => familyCenter_padding_periodic value offset x h q n
  change ‖matrixOperator A‖ ≤ _
  apply weighted_operator_norm_le (matrixOperator A) A (matrixOperator_apply A)
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _) (fun i => familyCenter_abs_le_one value hprime offset x _)
  · intro i j
    dsimp [A]
    rw [maskedIntegerEdgeMatrix_symmetric site Q u (eligible d) g center L K (extra d) h d (gate d) (hgate d) i j, norm_star]
  · exact maskedIntegerEdgeMatrix_level site Q u (eligible d) g center L K (extra d) h d (gate d) hperiod
  · exact maskedIntegerEdgeMatrix_weighted_row site hinj Q u (eligible d) g center L K (extra d) h d (gate d) hL hK hu hg hperiod

theorem primeFamilyGraphOperator_square_sum
    (value : (i : α) → P i → G) (hprime : ∀ i p, IsPrimaryPrime (value i p))
    (offset : (i : α) → P i → G) (site : ι → G) (hinj : Function.Injective site)
    (Q : Finset G) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K W : ℝ) (extra : G → G → Prop) (h : G)
    (gate : G → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ i, ∑ p, (gnorm (value i p) : ℝ)⁻¹ ≤ 2 * W)
    (v : EuclideanSpace ℂ ι)
    (hdegree : ∀ k, v k ≠ 0 →
      (∑ i, ∑ p : P i, if (value i p : G) ∣ offset i p + site k then (1 : ℝ) else 0) ≤
        6 * W * Fintype.card α) :
    (∑ x, ‖primeFamilyGraphOperator value offset site Q u eligible g L K extra h gate x v‖ ^ 2) ≤
      4 * K ^ 2 * (8 * W) ^ Fintype.card α * ‖v‖ ^ 2 := by
  let A (x : (i : α) → P i) := maskedIntegerEdgeMatrix site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x))
  have hlocal (x : (i : α) → P i) :
      (∑ i, ‖∑ j, A x i j * v j‖ ^ 2) ≤
        (2 * K) ^ 2 * ∑ i, |familyCenter value offset x (site i)| ^ 2 * ‖v i‖ ^ 2 := by
    have hh := maskedIntegerEdgeMatrix_localized_square site hinj Q u (eligible (familyTuple value x))
      g (familyCenter value offset x) L K (extra (familyTuple value x)) h (familyTuple value x)
      (gate (familyTuple value x)) (hgate _) hL hK hu hg
      (fun q _ n => familyCenter_padding_periodic value offset x h q n) (fun i => v i)
    convert hh using 1
    ring
  have hs := localized_square_sum A (fun x i => |familyCenter value offset x (site i)|)
    (2 * K) ((8 * W) ^ Fintype.card α) (fun i => v i) hlocal
    (fun i hi => familyCenter_square_sum_le value hprime offset (site i) W hV (hdegree i hi))
  calc
    _ = ∑ x, ∑ i, ‖∑ j, A x i j * v j‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, primeFamilyGraphOperator, matrixOperator_apply, A]
    _ ≤ (2 * K) ^ 2 * (8 * W) ^ Fintype.card α * ∑ i, ‖v i‖ ^ 2 := hs
    _ = _ := by rw [EuclideanSpace.norm_sq_eq]; ring

end MBoundsPrimeFamilyGraph
