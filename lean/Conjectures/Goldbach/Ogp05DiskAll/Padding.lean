import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Factors
import Conjectures.Goldbach.Ogp00ElliottAll.Trace17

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

def paddingMass (Q : Finset G) (weight : ℕ → G → G → ℝ)
    (next : ℕ → G → G → G) : ℕ → ℕ → G → ℝ
  | 0, _, _ => 1
  | m + 1, i, n => ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q)

theorem paddingMass_le (Q : Finset G) (weight : ℕ → G → G → ℝ)
    (next : ℕ → G → G → G) (K : ℝ) (hK : 0 ≤ K)
    (hweight : ∀ i n q, q ∈ Q → 0 ≤ weight i n q)
    (hrow : ∀ i n, ∑ q ∈ Q, weight i n q ≤ K)
    (m i : ℕ) (n : G) : paddingMass Q weight next m i n ≤ K ^ m := by
  induction m generalizing i n with
  | zero => simp [paddingMass]
  | succ m ih =>
    calc
      paddingMass Q weight next (m + 1) i n =
          ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q) := rfl
      _ ≤ ∑ q ∈ Q, weight i n q * K ^ m := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (ih _ _) (hweight i n q hq)
      _ = (∑ q ∈ Q, weight i n q) * K ^ m := by rw [Finset.sum_mul]
      _ ≤ K * K ^ m := mul_le_mul_of_nonneg_right (hrow i n) (pow_nonneg hK _)
      _ = K ^ (m + 1) := by ring

noncomputable def centeredTuple (P : Finset G) (n : G) : ℝ :=
  ∏ p ∈ P, ((if (p : G) ∣ n then 1 else 0) - (gnorm p : ℝ)⁻¹)

lemma centeredTuple_add (P : Finset G) (n t : G)
    (ht : ∀ p ∈ P, (p : G) ∣ t) : centeredTuple P (n + t) = centeredTuple P n := by
  unfold centeredTuple
  apply prod_congr rfl
  intro p hp
  simp only [dvd_add_left (ht p hp)]

lemma centeredTuple_abs (P : Finset G) (n : G) :
    |centeredTuple P n| =
      ∏ p ∈ P, centerMagnitude (gnorm p : ℝ)⁻¹ (decide ((p : G) ∣ n)) := by
  simp [centeredTuple, abs_prod, centerMagnitude]

noncomputable def paddingDensity (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g : G → ℝ) (n : G) : ℝ := by
  classical
  exact (∑ q ∈ Q, if eligible q ∧ (q : G) ∣ n then u q else 0) / (g n) ^ 2

noncomputable def integerEdgeKeep (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g : G → ℝ) (L K : ℝ) (extra : G → Prop) (n : G) : Prop :=
  paddingDensity Q u eligible g n ≤ K / L ∧ extra n

noncomputable def retainedPaddingAtom (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (n : G) (q : G) : ℝ := by
  classical
  exact if eligible q ∧ (q : G) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
    then L * u q / (g n) ^ 2 else 0

lemma retainedPaddingAtom_nonneg (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (n : G) (q : G) (hL : 0 ≤ L) (hu : 0 ≤ u q) :
    0 ≤ retainedPaddingAtom Q u eligible g L K extra n q := by
  unfold retainedPaddingAtom
  split_ifs
  · exact div_nonneg (mul_nonneg hL hu) (sq_nonneg _)
  · exact le_rfl

lemma retainedPaddingAtom_sum_le (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (n : G) (hL : 0 < L) (hK : 0 ≤ K) :
    ∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra n q ≤ K := by
  classical
  by_cases hk : integerEdgeKeep Q u eligible g L K extra n
  · have heq : (∑ q ∈ Q, retainedPaddingAtom Q u eligible g L K extra n q) =
        L * paddingDensity Q u eligible g n := by
      simp only [retainedPaddingAtom, paddingDensity]
      rw [← mul_div_assoc, mul_sum, sum_div]
      apply sum_congr rfl
      intro q _
      by_cases hq : eligible q ∧ (q : G) ∣ n
      · simp [hq.1, hq.2, hk]
      · simp only [show ¬(eligible q ∧ (q : G) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n) from
          fun hh => hq ⟨hh.1, hh.2.1⟩, hq, ite_false, mul_zero, zero_div]
    rw [heq]
    calc
      _ ≤ L * (K / L) := mul_le_mul_of_nonneg_left hk.1 hL.le
      _ = K := by field_simp
  · simpa [retainedPaddingAtom, hk] using hK

section MBoundsPaddingWordSum

open Finset

noncomputable def paddingWordWeight (Q : Finset G) (weight : ℕ → G → G → ℝ)
    (next : ℕ → G → G → G) : {m : ℕ} → ℕ → G → (Fin m → Q) → ℝ
  | 0, _, _, _ => 1
  | _m + 1, i, n, q => weight i n (q 0).val *
      paddingWordWeight Q weight next (i + 1) (next i n (q 0).val) (Fin.tail q)

theorem paddingMass_eq_sum_words (Q : Finset G) (weight : ℕ → G → G → ℝ)
    (next : ℕ → G → G → G) (m i : ℕ) (n : G) :
    paddingMass Q weight next m i n = ∑ q : Fin m → Q, paddingWordWeight Q weight next i n q := by
  classical
  induction m generalizing i n with
  | zero => simp [paddingMass, paddingWordWeight]
  | succ m ih =>
      rw [paddingMass, sum_fin_cons, ← sum_coe_sort Q]
      apply sum_congr rfl
      intro q _
      rw [ih, mul_sum]
      apply sum_congr rfl
      intro tail _
      simp only [paddingWordWeight, Fin.cons_zero, Fin.tail_cons]

theorem retained_padding_word_sum_le (Q : Finset G) (u : G → ℝ)
    (eligible : ℕ → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : ℕ → G → Prop) (next : ℕ → G → G → G)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (m i : ℕ) (n : G) :
    (∑ q : Fin m → Q, paddingWordWeight Q
      (fun i n q => retainedPaddingAtom Q u (eligible i) g L K (extra i) n q)
      next i n q) ≤ K ^ m := by
  rw [← paddingMass_eq_sum_words]
  apply paddingMass_le Q _ next K hK
  · intro i n q hq
    exact retainedPaddingAtom_nonneg Q u (eligible i) g L K (extra i) n q hL.le (hu q hq)
  · intro i n
    exact retainedPaddingAtom_sum_le Q u (eligible i) g L K (extra i) n hL hK

end MBoundsPaddingWordSum
