import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Padding
import Conjectures.Goldbach.Ogp05DiskAll.Weight
import Conjectures.Goldbach.Ogp00ElliottAll.Trace22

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

section MWalksGoodWordWeightedSum

open Finset Filter
open scoped Classical

lemma weighted_pair_sum_le {I Q : Type*} [DecidableEq I] [Fintype Q]
    (F : Finset (I × Q)) (b : I → ℝ) (weight : I → Q → ℝ) (K : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i q, 0 ≤ weight i q)
    (hK : ∀ i, (∑ q, weight i q) ≤ K) :
    (∑ a ∈ F, b a.1 * weight a.1 a.2) ≤ K * ∑ i ∈ F.image Prod.fst, b i := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.fst ha)
    (fun a : I × Q => b a.1 * weight a.1 a.2), mul_sum]
  apply sum_le_sum
  intro i _
  let S := F.filter (fun a => a.1 = i)
  have hinj : Set.InjOn (Prod.snd : I × Q → Q) S := by
    intro a ha c hc he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) he
  calc
    _ = ∑ q ∈ S.image Prod.snd, b i * weight i q := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ ∑ q : Q, b i * weight i q := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro q _ _
      exact mul_nonneg (hb i) (hw i q)
    _ = b i * ∑ q, weight i q := (mul_sum _ _ _).symm
    _ ≤ b i * K := mul_le_mul_of_nonneg_left (hK i) (hb i)
    _ = K * b i := mul_comm _ _

theorem covered_column_padding_sum {J R M : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset G) (F : Finset (ColumnPrimeAssignment J R P × Q))
    (decode : Code → Fin J → Fin R → Fin R → Bool)
    (weight : ColumnPrimeAssignment J R P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hlabels : ∀ a ∈ F, (∑ j, (univ.image (a.1 j)).card) ≤ M)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ M := by
  let fiber (c : Code) := F.filter (fun a =>
    ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l))
  have hsum : (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      ∑ c, ∑ a ∈ fiber c, columnReciprocalWeight a.1 * weight a.1 a.2 := by
    calc
      _ ≤ ∑ a ∈ F, ∑ c, if ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)
          then columnReciprocalWeight a.1 * weight a.1 a.2 else 0 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨c, hc⟩ := hcover a ha
        have hs := single_le_sum (s := (univ : Finset Code))
          (f := fun d => if ∀ j i l, decode d j i l = decide (a.1 j i = a.1 j l)
            then columnReciprocalWeight a.1 * weight a.1 a.2 else 0)
          (fun d _ => ite_nonneg (mul_nonneg (columnReciprocalWeight_nonneg _) (hw _ _)) le_rfl)
          (mem_univ c)
        simpa only [ite_eq_left hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) :
      (∑ a ∈ fiber c, columnReciprocalWeight a.1 * weight a.1 a.2) ≤ K * A ^ M := by
    apply (weighted_pair_sum_le (fiber c) columnReciprocalWeight weight K
      columnReciprocalWeight_nonneg hw hpad).trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hm : ∀ w ∈ (fiber c).image Prod.fst, (∑ j, (univ.image (w j)).card) ≤ M := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact hlabels a (mem_filter.mp ha).1
    have hc : ∀ w ∈ (fiber c).image Prod.fst, ∃ _d : Unit,
        ∀ j i l, decode c j i l = decide (w j i = w j l) := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact ⟨(), (mem_filter.mp ha).2⟩
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using
      covered_column_patterns_reciprocal_sum P ((fiber c).image Prod.fst)
        (fun (_ : Unit) => decode c) A M hA hmass hm hc
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, K * A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp [mul_assoc])

theorem covered_good_column_padding_sum {J k S : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset G) (F : Finset (ColumnPrimeAssignment J (2 * k) P × Q))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (weight : ColumnPrimeAssignment J (2 * k) P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ (J * k + S) :=
  covered_column_padding_sum P F decode weight A K hA hK hmass hw hpad
    (fun a ha => good_column_observed_count a.1 (hsingle a ha)) hcover

end MWalksGoodWordWeightedSum

section MBoundsGoodRetainedWordSum

open Finset Filter
open scoped Classical

lemma paddingWordWeight_nonneg (Q : Finset G) (weight : ℕ → G → G → ℝ)
    (next : ℕ → G → G → G) (hweight : ∀ i n q, 0 ≤ weight i n q)
    {m : ℕ} (i : ℕ) (n : G) (q : Fin m → Q) :
    0 ≤ paddingWordWeight Q weight next i n q := by
  induction m generalizing i n with
  | zero => exact zero_le_one
  | succ m ih =>
      exact mul_nonneg (hweight _ _ _) (ih _ _ (Fin.tail q))

noncomputable def retainedColumnPaddingWeight {J k : ℕ} {P : Fin J → Finset G}
    (Q : Finset G) (u : G → ℝ)
    (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (g : G → ℝ) (L K : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → G → G → G)
    (n : G) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q) : ℝ :=
  paddingWordWeight Q
    (fun i n q => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) n q)
    (next w) 0 n q

theorem good_retained_word_sum {J k S : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset G) (Q : Finset G)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : G → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (g : G → ℝ) (L K A : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → G → G → G) (n : G)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      retainedColumnPaddingWeight Q u eligible g L K extra next n a.1 a.2) ≤
        (Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S) := by
  apply covered_good_column_padding_sum P F decode
    (retainedColumnPaddingWeight Q u eligible g L K extra next n) A (K ^ (2 * k))
    hA (pow_nonneg hK _) hmass ?_ ?_ hsingle hcover
  · intro w q
    apply paddingWordWeight_nonneg
    intro i n q
    exact retainedPaddingAtom_nonneg Q u (eligible w i) g L K (extra w i) n q hL.le (hu q)
  · intro w
    exact retained_padding_word_sum_le Q u (eligible w) g L K (extra w) (next w)
      hL hK (fun q _ => hu q) (2 * k) 0 n

end MBoundsGoodRetainedWordSum

section MBoundsGoodWeightedDifferenceSum

open Finset
open scoped Classical

theorem good_weighted_difference_sum {α : Type*} [Fintype α]
    {J k S : ℕ} {Code : Type*} [Fintype Code]
    (μ : FiniteLaw α) (P : Fin J → Finset G) (Q : Finset G)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : G → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (g : G → ℝ) (L K A T : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → G → G → G) (origin : α → G)
    (weight delta : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) → α → ℝ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hT : 0 ≤ T) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hpad : ∀ a ∈ F, ∀ x, weight a x ≤
      retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2)
    (hdelta : ∀ a ∈ F, ∀ x, |delta a x| ≤ T)
    (hcover : ∀ a ∈ F, ∀ x, weight a x ≠ 0 → delta a x ≠ 0 →
      ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      μ.average (fun x => weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
  have hpoint (x : α) :
      (∑ a ∈ F, columnReciprocalWeight a.1 * (weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
    let Fx := F.filter (fun a => weight a x ≠ 0 ∧ delta a x ≠ 0)
    have heq : (∑ a ∈ F, columnReciprocalWeight a.1 * (weight a x * |delta a x|)) =
        ∑ a ∈ Fx, columnReciprocalWeight a.1 * (weight a x * |delta a x|) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · rcases not_and_or.mp ha with hw | hd
        · simp only [not_not] at hw
          rw [hw, zero_mul, mul_zero]
        · simp only [not_not] at hd
          rw [hd, abs_zero, mul_zero, mul_zero]
    rw [heq]
    calc
      _ ≤ ∑ a ∈ Fx, T * (columnReciprocalWeight a.1 *
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) := by
        apply sum_le_sum
        intro a ha
        have haF := (mem_filter.mp ha).1
        have hb := mul_le_mul (hpad a haF x) (hdelta a haF x)
          (abs_nonneg _) (le_trans (hw a haF x) (hpad a haF x))
        calc
          _ ≤ columnReciprocalWeight a.1 *
              (retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2 * T) :=
            mul_le_mul_of_nonneg_left hb (columnReciprocalWeight_nonneg _)
          _ = _ := by ring
      _ = T * ∑ a ∈ Fx, columnReciprocalWeight a.1 *
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2 :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (good_retained_word_sum P Q Fx decode u eligible g L K A extra next (origin x)
          hL hK hA hu hmass (fun a ha => hsingle a (mem_filter.mp ha).1)
          (fun a ha => hcover a (mem_filter.mp ha).1 x
            (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2)) hT
  calc
    _ = μ.average (fun x => ∑ a ∈ F,
        columnReciprocalWeight a.1 * (weight a x * |delta a x|)) := by
      simp only [FiniteLaw.average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := (μ.average_mono hpoint).trans_eq (μ.average_const _)

end MBoundsGoodWeightedDifferenceSum
